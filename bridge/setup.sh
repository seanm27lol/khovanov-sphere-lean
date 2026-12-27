#!/bin/bash
# Fetches the 3,636 Lean files of OpenAI's repository (Apache-2.0) that their exotic-sphere theorem uses,
# at the commit this project was checked against, and gives them a small lakefile.
set -e
cd "$(dirname "$0")"
commit=25d68c071b4859f800ddbe07a3d51f37830104d2
mathlib=d13f23b723b8a846827a245b89c10fc7d3f11612

if [ ! -d openai/OAI ]; then
  list=$PWD/openai-files.txt
  tmp=$(mktemp -d)
  git -C "$tmp" init -q
  git -C "$tmp" remote add origin https://github.com/openai/math
  git -C "$tmp" config remote.origin.promisor true
  git -C "$tmp" config remote.origin.partialclonefilter blob:none
  git -C "$tmp" fetch -q --depth 1 --filter=blob:none origin "$commit"
  # ask for the wanted files in one go; otherwise git would fetch them one at a time
  git -C "$tmp" ls-tree -r "$commit" lean/OAI |
    awk -F'\t' 'NR == FNR { want[$1]; next } $2 in want { split($1, a, " "); print a[3] }' "$list" - |
    git -C "$tmp" -c fetch.negotiationAlgorithm=noop fetch -q origin --no-tags --no-write-fetch-head \
      --filter=blob:none --stdin
  git -C "$tmp" --literal-pathspecs checkout -q "$commit" --pathspec-from-file="$list"
  git -C "$tmp" checkout -q "$commit" -- lean/LICENSE
  mkdir -p openai
  mv "$tmp/lean/OAI" openai/OAI
  cp "$tmp/lean/LICENSE" openai/LICENSE
  rm -rf "$tmp"
fi

cp lean-toolchain openai/lean-toolchain
cat > openai/lakefile.toml <<TOML
name = "OAI"

[leanOptions]
autoImplicit = false

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "$mathlib"

[[lean_lib]]
name = "OAI"
TOML
echo "Fetched OpenAI's Lean files into openai/."
