#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "$here/../.." && pwd)

if [ -z "${LEAN_PATH:-}" ]; then
    printf '%s\n' 'Run this script with lake env from the pinned lean/environment directory.' >&2
    exit 2
fi
cmp "$here/Target.lean" "$repo/lean/targets/proposition/Target.lean"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here"/*.lean "$work/"
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
lean --version
for module in Target Bounds RecordAssembly PackedCoefficients \
    TauPentagonalBridge TauSparseInput TauData TauCoefficientCertificate \
    Separation ProductTable SeparatorRecords ConcreteSeparators CertifiedRecords \
    CollisionChecks LargeRealBlock ConcreteCollisionBlock
do
    lean --trust=0 -j 1 -DwarningAsError=true -o "$module.olean" "$module.lean"
    leanchecker "$module"
    printf 'Checked %s\n' "$module"
done
