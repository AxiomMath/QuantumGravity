import QG.Scalar.Integration.LocalTests.RegisteredVisiblePhysical
import QG.Scalar.Integration.LocalTests.RegisteredVisibleHidden
import QG.Scalar.Integration.LocalTests.RegisteredVisibleNear
import QG.Scalar.Integration.LocalTests.RegisteredHiddenTest

/-! Hidden comparison for the two original free ends, `sp:I:qu:outer-ends`. Only the
bounded-count tensor identity and the position test on a single joined vector are required
of the local operators. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open Canonical.CellFrame (decaysOnFree)
open RegisteredConversionWindow (narrow narrow_borel wide wide_borel)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {visible first i : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert} {B : ℝ} {near : ℕ → Op completedHilbert}

/-- Apply the hidden tensor identity only on the count cut to its right.
That cut commutes with the intervening carrier. -/
theorem hiddenLetter_visible (hi : visible ≤ i) (stage : ℕ → ℕ) (b : Bool) (n : ℕ)
    (hK : ActsOnHidden c (outerHiddenBand_measurable c i) n (K b n i)) (out : Bool) :
    let P := visibleFamilies c (outerHiddenBand_measurable c i)
    FieldAction out P P (hiddenLetter c visible stage (K b) i n) := by
  intro P
  let N : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  let D := outerVisibleCarrierProjection completedSectors c visible i stage
  have hD := visible_physical_carrier c visible i stage hi out
  have hN := visible_number_fieldAction c (outerHiddenBand_measurable c i) out n
  have hKN := actsOnHidden_fieldAction out hK
  have hDN : D * N = N * D := (visible_number_cut c visible i stage n).eq
  have hEq : hiddenLetter c visible stage (K b) i n = N * (D * (K b n i * N) * D) := by
    change N * (D * K b n i * D) * N = _
    simp only [mul_assoc, hDN]
  rw [hEq]
  exact hN.mul ((hD.mul hKN).mul hD)

/-- All finite strings at a fixed dyad admit finite tensor approximants
at the chosen free end. The two colours can alternate arbitrarily. -/
theorem HiddenWord.visible_close {u : ℝ → completedHilbert.E}
    (hu : HiddenWord c visible stage K B i u) (hB : 0 < B) (hi : visible ≤ i)
    (hK : ∀ b n, ActsOnHidden c (outerHiddenBand_measurable c i) n (K b n i)) (out : Bool) :
    u ∈ fieldClose out (visibleFamilies c (outerHiddenBand_measurable c i)) := by
  obtain ⟨hc, ho⟩ := visible_physical_energy c i out
  induction hu with
  | free v _ => exact visible_free c _ out v
  | cut _ hA ih => exact (visible_energy_piece_fieldAction hc ho hB hA).close ih
  | count _ n ih => exact (visible_number_fieldAction c _ out n).close ih
  | act _ b n ih => exact (hiddenLetter_visible (K := K) hi stage b n (hK b n) out).close ih

/-- The sixteen-leg test is localized to its prescribed band. This
pointwise norm comparison on products suffices at every meeting cut. -/
def NearTensor (c : Constants) (i j : ℕ) (T : Op completedHilbert) : Prop :=
  let V := {p | frequency c p < (r i ^ 4)⁻¹}
  {p | (r j ^ 3)⁻¹ ≤ frequency c p ∧ frequency c p ≤ (Real.sqrt (r j))⁻¹} ⊆ Vᶜ →
  ∀ (v w : (base c).H.E) (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w),
    ‖T (join (outerHiddenBand_measurable c i) hv hw)‖ ≤ ‖T v‖ * ‖w‖

/-- The same two local tensor tests work for any schedule. The wide
and narrow multipliers, the mixed guard and all prior letters have
been included before the position test. -/
theorem hiddenTest_of_tensor (s : Schedule) (stage : ℕ → ℕ) (hB : 0 < B)
    (hLarge : ∀ j ≥ first, (128:ℝ)^4 ≤ r j)
    (hK : ∀ i ≥ visible, ∀ b n, ActsOnHidden c (outerHiddenBand_measurable c i) n (K b n i))
    (hFree : ∀ j ≥ first, decaysOnFree (base c) (near j))
    (hNear : ∀ j ≥ first, ∀ i ≥ visible, r j / 128 ≤ r i → r i ≤ 16 * r j →
      NearTensor c i j (near j)) (out : Bool) :
    HiddenTest c s visible first stage K near B out := by
  refine ⟨hFree, ?_⟩
  intro j hj i hi hMeet u hu hFix E P
  let V := outerHiddenBand_measurable c i
  let price := (stage j : ℝ)^(-(3 / 4) : ℝ)
  have hv := hu.visible_close hB hi (hK i hi) out
  have hTest := hNear j hj i hi hMeet.1 hMeet.2
    (near_band_subset_visible c i j (hLarge j hj) hMeet.1)
  have hSq := visible_square_above c i (r j) price out
  have hBound : ∀ v ∈ visibleFamilies c V, ∃ C : ℝ, ∀ t, ‖v t‖ ≤ C :=
    visible_bounded (c := c)
  have hApply {f : ℝ → ℂ} (hf : IsBoundedBorel f)
      (hf' : FieldAction out (visibleFamilies c V) (visibleFamilies c V) (E.bounded f)) :
      Tendsto (fun t => near j (P (E.bounded f (u t)))) (times out) (𝓝 0) := by
    have hLimit := visible_near_decay c V (near j) (hFree j hj) hTest
      (hSq.close (hf'.close hv))
    exact hLimit.congr fun t => congrArg (near j)
      (visible_guard_square c visible i stage j hMeet price hf (u t) (hFix t)).symm
  obtain ⟨hw, hn⟩ := visible_energy_profile_fieldActions hBound (visible_physical_energy c i out).1 s j
  exact ⟨hApply (wide_borel c j) hw, hApply (bbMul (narrow_borel c s j) (narrow_borel c s j)) hn⟩

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
