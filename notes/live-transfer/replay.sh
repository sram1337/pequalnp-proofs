#!/usr/bin/env bash
# Usage: bash notes/live-transfer/replay.sh [prebuilt lean project directory]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-$here/../../lean}" && pwd)
out="$here/.lake/generated"
mkdir -p "$out"
cd "$project"
# Replay only this manifest, even if another target was rendered here earlier.
python3 "$here/make.py" "$out" | while IFS= read -r file; do
  lake env lean -DwarningAsError=true "$file"
done
