#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "${MATHLIB_DIR:-$src}"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
unset LEAN_PATH
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$deps"
lean --version
modules=(
  RichardsonWeights PluckerAction Linearization OrbitGraph Transport
  Diagram Components Metric Exchanges Columns WordProjection Prefix
  Rounding Corners Separation Rigidity Reduction RowSpace PivotExchange
  Scaling Polynomials RegularMaps Contraction Commuting Atlas TorusActions
  Conjecture15 Rank Flags Classical ActionCharts
  FiniteAlignment AxisMatching ScalarRotation Rotations FiniteCover
  Coordinates LocallyFinite AffineLine Division TwoEnds PivotChange
  Deformation LineSupport MarkedEdges ComplexLimit TraceSpace TracePlane
  TracePatch TraceChart ComplexConjecture Audit
)
for m in "${modules[@]}"; do
  echo "Checking $m"
  lean -DwarningAsError=true --root="$src" -o "$build/$m.olean" "$src/$m.lean"
done
echo "Checked ${#modules[@]} modules."
