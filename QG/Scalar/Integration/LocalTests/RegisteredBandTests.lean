import QG.Scalar.Integration.LocalTests.RegisteredBandSpectators
import QG.Scalar.Integration.LocalTests.RegisteredBandMotion
import QG.Scalar.Integration.LocalTests.RegisteredBandPrice
import QG.Scalar.Integration.LocalTests.RegisteredHiddenComparison

/-! The sixteen-leg test and the hidden rows act on their specified bands. Tensoring with
the identity supplies every meeting comparison in `sp:I:qu:outer`, on the completed field.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open Canonical.CellFrame (decaysOnFree)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {first visible : ℕ}

/-- The sixteen-leg nearby test has a lower as well as an upper frequency cut. -/
def nearBand (c : Constants) (j : ℕ) : Set Space3 :=
  {p | frequency c p ∈ Icc ((r j ^ 3)⁻¹) ((Real.sqrt (r j))⁻¹)}

theorem nearBand_measurable (c : Constants) (j : ℕ) : MeasurableSet (nearBand c j) :=
  measurableSet_Icc.preimage (show Measurable (frequency c) from
    measurable_const.mul continuous_norm.measurable)

/-- The literal lift of the compression at each distance. -/
def nearLift (c : Constants) (A : ∀ j, Op (bandSpace c (nearBand c j)))
    (j : ℕ) : Op completedHilbert := bandLift c (nearBand_measurable c j) (A j)

/-- A hidden row at fixed input count uses the same band for any
number of visible spectators. -/
def hiddenLift (c : Constants)
    (K : ℕ → ∀ i : ℕ, Op (bandSpace c {p | frequency c p < (r i ^ 4)⁻¹}))
    (n i : ℕ) : Op completedHilbert := bandLift c (outerHiddenBand_measurable c i) (K n i)

theorem hiddenLift_action (c : Constants)
    (K : ℕ → ∀ i : ℕ, Op (bandSpace c {p | frequency c p < (r i ^ 4)⁻¹}))
    (n i : ℕ) :
    ActsOnHidden c (outerHiddenBand_measurable c i) n (hiddenLift c K n i) :=
  fun _ _ _ _ hv hw _ _ => bandLift_join (outerHiddenBand_measurable c i) (K n i) hv hw

variable (A : ∀ j, Op (bandSpace c (nearBand c j)))

theorem nearLift_tensor (i j : ℕ) : NearTensor c i j (nearLift c A j) := by
  intro hd v w hv hw
  let hV := outerHiddenBand_measurable c i
  have eq := bandLift_disjoint (nearBand_measurable c j) (A j) hV hd hv hw
  exact (congrArg norm eq).trans_le (join_norm hV _ hw).le

/-- Position on the whole space follows from count and motion tests
restricted to the physical band of the position compression. -/
theorem nearLift_position (hA : ∀ j ≥ first, IsSelfAdjoint (A j) ∧ ‖A j‖ ≤ 1)
    (hCount : ∀ j ≥ first, ∀ (n : ℕ) (w : completedHilbert.E), InRegion (base c) (nearBand c j) w →
      nearLift c A j ((base c).F.number.P (Iic (n:ℝ)) w) =
        (base c).F.number.P (Iic (n:ℝ)) (nearLift c A j w))
    (hMotion : ∀ j ≥ first, ∀ (M : RadialMotion) w, InRegion (base c) (nearBand c j) w →
      nearLift c A j (M.act (base c) w) = M.act (base c) (nearLift c A j w)) :
    Position c first (nearLift c A) := by
  refine ⟨fun j hj => bandLift_selfAdjoint (nearBand_measurable c j) (hA j hj).1, ?_, ?_, ?_⟩
  · exact fun j hj => band_count (nearBand_measurable c j) (nearLift c A j)
      (fun _ _ => bandLift_join _ (A j)) (hCount j hj)
  · intro j hj v
    have hnorm := (bandLift_norm_le (nearBand_measurable c j) (A j)).trans (hA j hj).2
    exact ((nearLift c A j).le_opNorm v).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hnorm))
  · intro j hj M
    exact band_motion (D := Icc ((r j ^ 3)⁻¹) ((Real.sqrt (r j))⁻¹))
      (nearBand_measurable c j) _ (fun _ _ => bandLift_join _ (A j)) M (hMotion j hj M)

/-- The free comparison needs only the one-band decay on the
nearby test. No previous-word or meeting-dyad input is required. -/
theorem hiddenTest_of_bands (s : Schedule) (stage : ℕ → ℕ) {B : ℝ} (hB : 0 < B)
    (hLarge : ∀ j ≥ first, (128:ℝ)^4 ≤ r j)
    (K : Bool → ℕ → ∀ i : ℕ, Op (bandSpace c {p | frequency c p < (r i ^ 4)⁻¹}))
    (hFree : ∀ j ≥ first, ∀ out w, InRegion (base c) (nearBand c j) w →
      Tendsto (fun t => nearLift c A j ((base c).F.free t w)) (times out) (𝓝 0))
    (out : Bool) :
    HiddenTest c s visible first stage (fun b => hiddenLift c (K b)) (nearLift c A) B out :=
  hiddenTest_of_tensor s stage hB hLarge (fun i _ b n => hiddenLift_action c (K b) n i)
    (fun j hj => band_free (nearBand_measurable c j) (nearLift c A j)
      (fun _ _ => bandLift_join _ (A j)) (hFree j hj))
    (fun j _ i _ _ _ => nearLift_tensor A i j) out

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
