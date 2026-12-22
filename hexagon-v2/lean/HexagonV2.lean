import HexagonV2.Gates.Optimal
import HexagonV2.Gates.Adaptive
import HexagonV2.Depth.Continuous
import HexagonV2.Overlap.Phase
import HexagonV2.Correction.Accuracy
import HexagonV2.Correction.Parameters
import HexagonV2.Checks.Seeds
import HexagonV2.Twice.Family
import HexagonV2.Erase.Family
import HexagonV2.Plug.Family
import HexagonV2.Schedule.Family
import HexagonV2.Network.Family
import HexagonV2.Physical.Rows
import HexagonV2.Physical.Uncompute
import HexagonV2.Physical.Tables
import HexagonV2.Physical.Selection
import HexagonV2.Arithmetic.Budget
import HexagonV2.Arithmetic.Test
import HexagonV2.Physical.Control
import HexagonV2.CheckCost.Budget
import HexagonV2.Boost.Normalize
import HexagonV2.PassCost.Family
import HexagonV2.Words.List
import HexagonV2.Arrange.Layer
import HexagonV2.Frame.Serial
import HexagonV2.Switch.List
import HexagonV2.Mean.Reduction
import HexagonV2.Arithmetic.Total
import HexagonV2.Marks.Probability
import HexagonV2.Factorial.Cut
import HexagonV2.Factorial.Cost
import HexagonV2.Factorial.Checker
import HexagonV2.Degrees.Sampler
import HexagonV2.Transport.Family
import HexagonV2.Transport.Batch
import HexagonV2.Parameters.Available
import HexagonV2.Pay.Cost
import HexagonV2.Atoms.Family
import HexagonV2.Ports.Banks
import HexagonV2.Ports.Ledger
import HexagonV2.Lookup.Batch
import HexagonV2.Banks.All
import HexagonV2.Routed.Cost
import HexagonV2.Ports.Remote
import HexagonV2.Ports.Read

/-!
# Hexagon v2

The public entry points are `HexagonV2.gate_count`,
`HexagonV2.serial_generator`, `HexagonV2.expected_T`,
`HexagonV2.continuous_lower`, `HexagonV2.ordinary_depth`
and `HexagonV2.controlled_depth`.
-/
