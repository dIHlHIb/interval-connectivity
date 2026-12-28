#!/bin/sh
set -eu
cd "$(dirname "$0")"
export CC=cc LC_ALL=C
python3 -B check.py
python3 -B diameter/coordinates.py
python3 -B diameter/check.py
python3 -B diameter/ordered.py
# A new, empty module search directory for every run.
work=.check.$$
mkdir "$work"
cleanup() {
    rm -f "$work"/*.lean "$work"/*.olean "$work"/*.log
    rmdir "$work"
}
trap cleanup 0
trap 'exit 1' HUP INT TERM
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx|notation|syntax|macro|elab)([^[:alnum:]_]|$)' lean/*.lean
then
    echo "Forbidden declaration, tactic or notation" >&2
    exit 1
fi
cp lean/*.lean "$work/"
(
cd "$work"
export LEAN_PATH=.
run() {
    lean -j 1 "$@"
}
run --version > version.log
grep -F 'version 4.19.0,' version.log
modules="Columns Geometry Batches Results Sums Cube Correlation Protocol Parity Example Connectivity Target Shuffle Switch Codes Expense Turns Coins Reduction Degree Nodes Interpolation Factors Grid Squares Endpoint Residual Halving Approximate Separation Unconditional Diameter DiameterLists Walsh TwoParty DiameterReader DiameterSpace"
: > audit.log
for file in $modules; do
    if ! run -o "$file.olean" "$file.lean" > "$file.log" 2>&1; then
        cat "$file.log"
        exit 1
    fi
    cat "$file.log"
    cat "$file.log" >> audit.log
    if grep -E 'warning:|error:' "$file.log"; then exit 1; fi
done
for name in StreamGraph.columnOK StreamGraph.onto StreamGraph.injective StreamGraph.endpoint StreamGraph.exactEdges StreamGraph.sameComponent StreamGraph.components StreamGraph.connectedIff StreamGraph.intervals StreamGraph.complete StreamGraph.listed StreamGraph.simulation StreamGraph.publicLast StreamGraph.reduction StreamGraph.alternatives StreamGraph.parity StreamGraph.cost StreamGraph.outcomes StreamGraph.disjointness StreamGraph.innerProduct StreamGraph.transfer Discrepancy.correlation Discrepancy.discrepancy Discrepancy.quarter StreamGraph.passPlan StreamGraph.parityBits StreamGraph.parityLower StreamGraph.solverExample StreamGraph.connectivitySpace StreamGraph.connectivityExample Encoding.test Encoding.wide Encoding.transferBound Differences.endpoint Differences.approximate Differences.separation StreamGraph.uniqueLower StreamGraph.connectivityLower Diameter.formula Diameter.decides Diameter.splitStream Diameter.completeLists Diameter.parseval Diameter.leaf Diameter.count Diameter.smallGain Diameter.simulation Diameter.memory Diameter.parityBits Diameter.exactBits Diameter.linear; do
    grep -F "'$name' " audit.log >/dev/null || exit 1
done
awk '
/depends on axioms:/ {
    sub(/^.*depends on axioms: \[/,"")
    sub(/\]$/,"")
    n=split($0,a,", ")
    for(i=1;i<=n;i++) if(a[i]!="propext" && a[i]!="Classical.choice" && a[i]!="Quot.sound") exit 1
    next
}
/does not depend on any axioms/ {next}
NF {exit 1}
' audit.log
mutate() {
    sed "$1" "$2.lean" > Negative.lean
    if cmp -s "$2.lean" Negative.lean; then exit 1; fi
    if run Negative.lean > failure.log 2>&1; then
        echo "Mutation survived $1" >&2
        exit 1
    fi
    grep -E '^Negative\.lean:[0-9]+:[0-9]+: error:' failure.log >/dev/null || { cat failure.log; exit 1; }
    echo "Rejected $1"
}
mutate 's/n - 3 \* triangles cs/n - 2 * triangles cs/' Results
mutate 's/corners = 48 :=/corners = 47 :=/' Cube
mutate 's/= 3\*p\*S+1 :=/= 3*p*S :=/' Results
cat > Negative.lean <<'EOF'
import DiameterSpace
open Diameter
example : HasDiameter 12 (flags 1 [true] [true]) 8 :=
  formula 1 0 [true] [true]
EOF
if run Negative.lean > failure.log 2>&1; then exit 1; fi
grep -E '^Negative\.lean:[0-9]+:[0-9]+: error: type mismatch' failure.log >/dev/null || {
    cat failure.log
    exit 1
}
echo "Rejected diameter 8 for one shared bit"
echo PASS
)
