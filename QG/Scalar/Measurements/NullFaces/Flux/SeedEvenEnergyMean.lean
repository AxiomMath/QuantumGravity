import QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead
import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMargins

/-! Closed-radius estimates for the smooth means used in the literal even read. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param)
open QG.Canonical.Null (Diamond φr φu)
open scoped ContDiff Topology Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private flatFaceRayScale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiRadial
open private seedTraceRadiusMean_local from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarPrimitive

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The physical radial coefficients are smooth on signed germs at the tip and rim. -/
theorem SeedDiamondRawInputs.evenEnergy_coefficients (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ ∞ (φr D) r ∧ ContDiffAt ℝ ∞ (φu D) r ∧
      ContDiffAt ℝ ∞ (fun s => D.k (0,s)) r ∧ ContDiffAt ℝ ∞ (fun s => D.V (0,s)) r := by
  intro D r hr
  have hNear := (P.open_u.prod P.open_s).mem_nhds
    (show (0,r) ∈ P.U ×ˢ P.S from ⟨P.zero_u,P.arc hr⟩)
  have hLine : ContDiffAt ℝ ∞ (fun s : ℝ => ((0 : ℝ),s)) r := contDiffAt_const.prodMk contDiffAt_id
  obtain ⟨hU,hR⟩ := seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
  exact ⟨(hR.contDiffAt hNear).comp r hLine,(hU.contDiffAt hNear).comp r hLine,
    (P.fields.smooth.1.contDiffAt hNear).comp r hLine,
    (P.fields.smooth.2.1.contDiffAt hNear).comp r hLine⟩

/-- The normalized weighted mean costs at most the supremum of its integrand. -/
theorem seedEvenEnergy_mean_bound {R r L : ℝ} {p : ℕ} {f : ℝ → ℝ}
    (hr : r ∈ Icc 0 R) (h : ∀ s ∈ Icc 0 R, ‖f s‖ ≤ L) :
    ‖seedTraceRadiusMean p f r‖ ≤ L := by
  unfold seedTraceRadiusMean flatFaceRayMean
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L) ?_).trans_eq (by norm_num)
  rw [uIoc_of_le zero_le_one]
  intro t ht
  have htr : t*r ∈ Icc 0 R := ⟨mul_nonneg ht.1.le hr.1,
    (mul_le_of_le_one_left hr.1 ht.2).trans hr.2⟩
  change ‖t^p * f (t*r)‖ ≤ L
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
  exact (mul_le_mul (pow_le_one₀ ht.1.le ht.2) (h _ htr) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul L)

/-- The weighted primitive and its differentiated identity use the same mean. -/
theorem seedEvenEnergy_mean_jet {R r : ℝ} {m p : ℕ} {f : ℝ → ℝ}
    (hr : r ∈ Icc 0 R) (hf : ∀ s ∈ Icc 0 R, ContDiffAt ℝ m f s) :
    ContDiffAt ℝ m (seedTraceRadiusMean p f) r ∧
    HasDerivAt (fun s => s^(p+1) * seedTraceRadiusMean p f s) (r^p * f r) r :=
  seedTraceRadiusMean_local hr.1 (fun s hs => hf s ⟨hs.1,hs.2.trans hr.2⟩)

/-- Uniform bounds on coefficient functions and partial derivatives come from the actual compact cut. -/
theorem seedEvenEnergy_compact_bound {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {A : Set X} {f : X → E} (hA : IsCompact A) (hf : ContinuousOn f A) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ s ∈ A, ‖f s‖ ≤ L := by
  obtain ⟨L,hL⟩ := hA.exists_bound_of_continuousOn hf
  exact ⟨max 1 L,le_max_left _ _,fun s hs => (hL s hs).trans (le_max_right _ _)⟩

end QG.Scalar.Laboratory
