import QG.Scalar.Measurements.Laboratory.PatchAddresses
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalInsert

/-! Physical insertion of a laboratory source into its labelled upper cell. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges

namespace QG.Scalar.Measurements.Laboratory.Patches

open Canonical.RadialDelay (UpperMesh)
open QG.Scalar.Binding (vacancyFramePatch vacancyRegion)
open QG.Scalar.Binding.BindingPhysicalInsert (PlansAtRadius)
open QG.Scalar.Binding.BindingPhysicalSource (SourceAtRadius)
open private slotAt strip_bounded from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFrameBankInsert

set_option autoImplicit false

private def bin (M : UpperMesh) (a : ℕ × ℕ) : Set ℝ :=
  Ico (M.edge a.2) (min (M.edge (a.2 + 1)) ((strip M a : ℝ) + 1))

private theorem bin_in_strip (M : UpperMesh) (a : ℕ × ℕ) (ha : 0 ≤ M.edge a.2) :
    bin M a ⊆ stripWindow (strip M a) :=
  fun _ hd => ⟨(Nat.floor_le ha).trans hd.1, hd.2.trans_le (min_le_right _ _)⟩

/-- The two parity plans use the part of the upper cell below the next
integer, with one label for each basis slot. -/
def plans (M : UpperMesh) (a : ℕ × ℕ) (ha : 20 ≤ M.edge a.2) : PlansAtRadius 2 where
  plan even :=
    { strip := strip M a
      label := slotAt label a QG.Scalar.Binding.BindingSourceBasis.slot
      even := even
      radius := 2
      bin := bin M a
      in_strip := bin_in_strip M a (by linarith only [ha])
      measured := measurableSet_Ico
      bounded := (strip_bounded _).subset (bin_in_strip M a (by linarith only [ha]))
      positive := by
        rw [bin, Real.volume_Ico, ENNReal.ofReal_pos]
        exact sub_pos.mpr (lt_min (M.ordered (Nat.lt_succ_self _)) (Nat.lt_floor_add_one _))
      recoil := by
        rintro ⟨d, q⟩ ⟨hd, hq⟩
        have hq' : ‖q‖ < 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hq
        have hd' : M.edge a.2 ≤ d := hd.1
        exact ⟨bin_in_strip M a (by linarith only [ha]) hd, by
          change ‖q‖ < d / 10
          linarith only [ha, hd', hq']⟩ }
  parity _ := rfl
  radius _ := rfl
  window := rfl
  labels := rfl

variable {c : Constants} {x : Realized c}
  (M : UpperMesh) (a : ℕ × ℕ) (ha : 20 ≤ M.edge a.2) (Q : SourceAtRadius (x := x) 2)

theorem reads (v : Q.space) :
    (patch x M a).reads (QG.Scalar.Binding.BindingPhysicalInsert.embedding (plans M a ha) Q v) := by
  obtain ⟨f, hSum, hReads⟩ := QG.Scalar.Binding.BindingPhysicalInsert.patch_hasSum_indexed
    (plans M a ha) Q QG.Scalar.Binding.BindingSourceBasis.slot
    (fun k => vacancyFramePatch x (stripWindow (strip M a)) (label (a, k)))
    (fun _ => rfl) v
  exact QG.Scalar.Binding.VacancyPatchBanks.bank_reads_hasSum x (strip M) label a hSum hReads

theorem energy (v : Q.space) :
    x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' M.cell a.2)
        (QG.Scalar.Binding.BindingPhysicalInsert.embedding (plans M a ha) Q v) =
      QG.Scalar.Binding.BindingPhysicalInsert.embedding (plans M a ha) Q v :=
  QG.Scalar.Binding.BindingPhysicalInsert.energy (plans M a ha) Q measurableSet_Ico
    (fun _ _ hd => ⟨hd.1, hd.2.trans_le (min_le_left _ _)⟩) v

end QG.Scalar.Measurements.Laboratory.Patches
