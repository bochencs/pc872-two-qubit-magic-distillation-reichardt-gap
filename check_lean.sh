#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/lean"
if [ ! -d ".lake" ]; then
  lake exe cache get >/dev/null 2>&1 || true
fi
lake build PC872
lake env lean -DwarningAsError=true --stdin << 'EOF'
import PC872
#print axioms PC000872.isClifford_wirePermMatrix
#print axioms PC000872.isClifford_circuitMatrix
#print axioms PC000872.conjCircuit_spec
#print axioms PC000872.conjCircuitInv_spec
#print axioms PC000872.isClifford_U_CT
#print axioms PC000872.U_CT_stabilizer_and_logical_spec
#print axioms PC000872.isClifford_U_CH
#print axioms PC000872.U_CH_stabilizer_and_logical_spec
#print axioms PC000872.isClifford_U_Spair
#print axioms PC000872.U_Spair_stabilizer_and_logical_spec
#print axioms PC000872.isClifford_U_BK5
#print axioms PC000872.U_BK5_stabilizer_and_logical_spec
#print axioms PC000872.deltaA_sq
#print axioms PC000872.isFactorizedPSD_rhoA
#print axioms PC000872.rhoA_CH_planar_gt_one
#print axioms PC000872.rhoA_CT_exceeds_BK_at_19_20
#print axioms PC000872.cl5Sum_sq
#print axioms PC000872.spair_planar_gap
#print axioms PC000872.linearChainZ_closed_form
#print axioms PC000872.linearChainZ_fixed_at_third
#print axioms PC000872.tMagic_perp_idem
#print axioms PC000872.extractWire0_bounds_of_factorized
#print axioms PC000872.branchOutput_trace_bounds
#print axioms PC000872.exists_deterministic_assignment_of_avg
#print axioms PC000872.dualParityMap_crosses_three_fifths
#print axioms PC000872.bk5Map_factorizations
#print axioms PC000872.bk5Map_tendsto_inv_sqrt3
EOF
