import Lean

/-!
# Turning constants into a parameter

`AbstractOver.run` takes a parameter type `S`, replacements `c ↦ f` (where `c` is a constant and
`f : ∀ C : S, (type of c)`), and target declarations. It walks through every declaration that the targets
use and that depends on one of the `c`, and adds a copy in which `c` is replaced by `f C`, with `C : S`
as an extra first argument. Every copy goes through the ordinary kernel check (`addDecl`), so nothing
here has to be trusted: if some proof had used more about `c` than `f` offers, the kernel would reject
the copy.
-/
open Lean Meta Elab Command

namespace AbstractOver

def constsOf (ci : ConstantInfo) : Array Name := Id.run do
  let mut s := ci.type.getUsedConstants
  match ci with
  | .thmInfo v => s := s ++ v.value.getUsedConstants
  | .defnInfo v => s := s ++ v.value.getUsedConstants
  | .opaqueInfo v => s := s ++ v.value.getUsedConstants
  | .inductInfo v => s := s ++ v.ctors.toArray
  | .ctorInfo v => s := s.push v.induct
  | .recInfo v => s := s ++ v.all.toArray
  | _ => pure ()
  return s

structure St where
  seen : Std.HashMap Name Bool := {}
  order : Array Name := #[]

/-- Does `n` depend on one of the constants in `seeds`? Depth-first walk; `order` lists the dependents,
dependencies first. Only the current file and modules whose name starts with one of `roots` are searched
(the libraries below them cannot mention the seeds). -/
partial def visit (env : Environment) (roots : List Name) (seeds : NameSet) (n : Name) : StateM St Bool := do
  if seeds.contains n then return true
  if let some b := (← get).seen[n]? then return b
  let some ci := env.find? n | return false
  let inside := match env.getModuleIdxFor? n with
    | some i => roots.contains (env.header.moduleNames[i.toNat]!).getRoot
    | none => true
  if !inside then
    modify fun s => { s with seen := s.seen.insert n false }
    return false
  -- an inductive type, its constructors and its recursors are treated as one unit
  match ci with
  | .ctorInfo v => visit env roots seeds v.induct
  | .recInfo v => visit env roots seeds v.all.head!
  | .inductInfo v =>
    if v.all.head! != n then return ← visit env roots seeds v.all.head!
    let mut members : Array Name := #[]
    let mut deps : Array Name := #[]
    for t in v.all do
      members := members.push t |>.push (t ++ `rec)
      if let some (.inductInfo w) := env.find? t then
        deps := deps ++ w.type.getUsedConstants
        for c in w.ctors do
          members := members.push c
          if let some cc := env.find? c then deps := deps ++ cc.type.getUsedConstants
    modify fun s => { s with seen := members.foldl (fun m x => m.insert x false) s.seen }
    let mut b := false
    for d in deps do
      if !members.contains d then
        if ← visit env roots seeds d then b := true
    if b then
      modify fun s => { seen := members.foldl (fun m x => m.insert x true) s.seen, order := s.order.push n }
    return b
  | _ =>
    modify fun s => { s with seen := s.seen.insert n false }
    let mut b := false
    for d in constsOf ci do
      if ← visit env roots seeds d then b := true
    if b then modify fun s => { seen := s.seen.insert n true, order := s.order.push n }
    return b

/-- `(t, f, g)` in `pat` says: `(t args).choose` becomes `f C args` and `(t args).choose_spec` becomes
`g C args` (needed where a proof term mentions the unfolded definition). -/
abbrev Patterns := List (Name × Expr × Expr)

partial def subst (ov : NameMap Expr) (pat : Patterns) (ren : NameMap Name) (C : Expr) (e : Expr) : Expr :=
  e.replace fun e' => match e' with
    | .app _ h =>
      let isCh := e'.isAppOfArity ``Exists.choose 3
      let isSp := e'.isAppOfArity ``Exists.choose_spec 3
      if isCh || isSp then
        match pat.find? (fun p => h.getAppFn.isConstOf p.1) with
        | some (_, f, g) =>
          some (mkAppN (mkApp (if isCh then f else g) C) (h.getAppArgs.map (subst ov pat ren C)))
        | none => none
      else none
    | .const n us =>
      if let some f := ov.get? n then some (mkApp f C)
      else if let some n' := ren.get? n then some (mkApp (.const n' us) C) else none
    | .proj s i b =>
      if let some s' := ren.get? s then some (.proj s' i (subst ov pat ren C b)) else none
    | _ => none

def newName (pre strip : Name) (n : Name) : Name :=
  if isPrivateName n || n.hasMacroScopes then pre ++ Name.mkSimple s!"«{n}»"
  else pre ++ n.replacePrefix strip .anonymous

/-- Throw an error if one of `targets` still depends on one of `seeds`. -/
def assertIndependent (roots : List Name) (seeds targets : List Name) : CoreM Unit := do
  let env ← getEnv
  let seedSet := seeds.foldl (init := ({} : NameSet)) fun s n => s.insert n
  for t in targets do
    unless env.contains t do throwError "unknown constant {t}"
    if ((visit env roots seedSet t).run {}).1 then throwError "{t} depends on one of {seeds}"

/-- Add the copies of everything that `targets` use and that depends on a replaced constant. Returns the
new names and the number of copies. -/
def run (root pre strip : Name) (S : Expr) (ov : NameMap Expr) (pat : Patterns) (targets : Array Name)
    (verbose := false) (keepGoing := false) : CoreM (NameMap Name × Nat) := do
  let env0 ← getEnv
  let seeds := ov.foldl (init := ({} : NameSet)) fun s n _ => s.insert n
  let mut st : St := {}
  for t in targets do st := ((visit env0 [root] seeds t).run st).2
  let mut ren : NameMap Name := {}
  for n in st.order do
    match env0.find? n with
    | some (.inductInfo v) =>
      for t in v.all do
        let t' := newName pre strip t
        ren := ren.insert t t' |>.insert (t ++ `rec) (t' ++ `rec)
        if let some (.inductInfo w) := env0.find? t then
          for c in w.ctors do ren := ren.insert c (t' ++ c.replacePrefix t .anonymous)
    | _ => ren := ren.insert n (newName pre strip n)
  let mut cnt := 0
  let mut tick := 0
  let mut bad : Nat := 0
  for n in st.order do
    if (← getEnv).contains (ren.get! n) then continue
    let some ci := env0.find? n | throwError "missing {n}"
    -- auxiliary code for the compiler, which no theorem or safe definition can mention
    if ci.isUnsafe || ci.isPartial then continue
    let fv := mkFVar ⟨`_abstract_C⟩
    let close (e : Expr) (isType : Bool) : Expr :=
      let b := (subst ov pat ren fv e).abstract #[fv]
      if isType then .forallE `C S b .default else .lam `C S b .default
    let n' := ren.get! n
    try
      match ci with
      | .thmInfo v =>
        addDecl (.thmDecl { name := n', levelParams := v.levelParams, type := close v.type true, value := close v.value false })
      | .defnInfo v =>
        addDecl (.defnDecl { name := n', levelParams := v.levelParams, type := close v.type true, value := close v.value false, hints := v.hints, safety := v.safety })
      | .opaqueInfo v =>
        addDecl (.opaqueDecl { name := n', levelParams := v.levelParams, type := close v.type true, value := close v.value false, isUnsafe := v.isUnsafe })
      | .inductInfo v =>
        let mut tys : List InductiveType := []
        for t in v.all do
          let some (.inductInfo w) := env0.find? t | throwError "bad inductive {t}"
          let mut cs : List Constructor := []
          for c in w.ctors do
            let some cc := env0.find? c | throwError "bad ctor {c}"
            cs := cs ++ [{ name := ren.get! t ++ c.replacePrefix t .anonymous, type := close cc.type true }]
          tys := tys ++ [{ name := ren.get! t, type := close w.type true, ctors := cs }]
        addDecl (.inductDecl v.levelParams (v.numParams + 1) tys v.isUnsafe)
      | .ctorInfo v => throwError "constructor {n} reached before its type {v.induct}"
      | .recInfo _ => throwError "recursor {n} reached before its type"
      | .axiomInfo _ => throwError "axiom {n}"
      | .quotInfo _ => throwError "quot {n}"
    catch e =>
      if keepGoing then
        IO.eprintln s!"copy of {n} failed:\n{(← e.toMessageData.toString).take 1200}"; bad := bad + 1
        if bad > 12 then throwError "too many failures"
      else throwError "copy of {n} failed:\n{e.toMessageData}"
    cnt := cnt + 1
    tick := tick + 1
    if verbose && tick % 200 == 0 then IO.eprintln s!"{tick} / {st.order.size} {n}"
  return (ren, cnt)

end AbstractOver
