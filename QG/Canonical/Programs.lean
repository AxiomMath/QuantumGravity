import QG.Canonical.Propagation
import QG.Canonical.SlotProgress

/-! Volume III · Index the clock sectors by whole presets. The choices of direct and
earlier offer on one preset are made after the clock and the stock have been chosen. -/

namespace QG.Canonical.Timing
open ScalarModel.Lab

inductive CheckPort where
  | paired
  | standby
  | record (second : Bool)
  | memory (second : Bool)
  deriving DecidableEq

/-- The first operation has the programme's writer bit. The second
operation can be disabled independently on the occupied first output. -/
structure Check where
  site : Program
  port : CheckPort
  second : Bool
  deriving DecidableEq

abbrev Preset := Program ⊕ Check

end QG.Canonical.Timing
