#!/usr/bin/env bash
# One-time setup inside WSL/Linux. Run from the project folder:  bash tools/setup_wsl.sh
# Installs the Lean version pinned in lean-toolchain and downloads prebuilt Mathlib, in the exact
# versions recorded in lake-manifest.json.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
# On a Windows drive, keep build files on the Linux disk (far faster) and link to them.
if [[ "$PWD" == /mnt/* && ! -e .lake ]]; then
  mkdir -p "$HOME/ifrs9_lake"
  ln -s "$HOME/ifrs9_lake" .lake
fi
lean --version
lake --version
lake exe cache get
echo "SETUP OK"
