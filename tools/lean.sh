#!/usr/bin/env bash
# Run a command in the project with Lean on the PATH, e.g.  bash tools/lean.sh lake build Specification
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.." && exec "$@"
