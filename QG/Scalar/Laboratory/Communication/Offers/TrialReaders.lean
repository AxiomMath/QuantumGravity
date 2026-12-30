import QG.Scalar.Laboratory.Communication.Offers.Equipment
import QG.Scalar.Laboratory.Communication.Offers.TrialAccessibility

/-! Installed readers in the `portTest` read ball for each `extraTests` port. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.Equipment

open ScalarModel ScalarModel.Lab Recognition Canonical.Timing

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  (E : Equipment w (physicalS j) n) (install : Program → State x.H)

local notation "T" => E.apparatus install
local notation "S" => physicalS j

theorem standbyReader_exists (z : Check) (hz : z.port = .standby) :
    ∃ B : Channel x.H (Register Report), Terminal (T).modes ((T).station 1) ((T).write z.site) true B ∧
      Accessible (supportedLabels x
        (Metric.ball (c.length • z.centre S n true) (c.length * cell S n))) B.pull := by
  have hT := E.addressed install
  apply locatedTerminal_exists (T).modes ((T).station 1) ((T).write z.site) hT.1
  simpa [Check.centre, hz, smul_smul, mul_comm] using hT.2.1 1 E.positive

theorem pairedReader_exists (z : Check) (hz : z.port = .paired) (k : Use) :
    ∃ B : Channel x.H (Register Report),
      (if z.site.coherent ∨ k = .entry then Terminal (T).modes ((T).rails z.site k) ((T).write z.site) true B
        else records (T).modes ((T).write z.site) B) ∧
      Accessible (supportedLabels x
        (Metric.ball (c.length • z.centre S n true) (c.length * cell S n))) B.pull := by
  have hT := E.addressed install
  by_cases h : z.site.coherent ∨ k = .entry
  · simpa [h, Check.centre, hz] using
      locatedTerminal_exists (T).modes ((T).rails z.site k) ((T).write z.site)
        hT.1 ((hT.2.2 z.site).2.2.2.1 k)
  · simpa [h, Check.centre, hz] using QG.Scalar.Laboratory.labInstalledRecords_exists T z.site hT

theorem memoryReader_exists (z : Check) (last : Bool) (hz : z.port = .memory last) (k : Use) :
    ∃ B : Channel x.H (Register Report), Terminal (T).modes ((T).rails z.site k) ((T).write z.site) true B ∧
      Accessible (supportedLabels x
        (Metric.ball (c.length • z.centre S n true) (c.length * cell S n))) B.pull := by
  have hT := E.addressed install
  simpa [Check.centre, hz] using locatedTerminal_exists (T).modes ((T).rails z.site k) ((T).write z.site)
    hT.1 ((hT.2.2 z.site).2.2.2.1 k)

theorem recordReader_exists (z : Check) (last : Bool) (hz : z.port = .record last) :
    ∃ B : Channel x.H (Register Report), records (T).modes ((T).write z.site) B ∧
      Accessible (supportedLabels x
        (Metric.ball (c.length • z.centre S n true) (c.length * cell S n))) B.pull := by
  simpa [Check.centre, hz] using QG.Scalar.Laboratory.labInstalledRecords_exists T z.site (E.addressed install)

end QG.Scalar.Measurements.Laboratory.Equipment
