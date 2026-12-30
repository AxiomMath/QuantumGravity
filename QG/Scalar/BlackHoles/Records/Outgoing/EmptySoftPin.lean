import QG.Scalar.BlackHoles.Records.Outgoing.HousingSoftSector
import QG.Scalar.BlackHoles.Records.Outgoing.CalibratedPin
import QG.Scalar.BlackHoles.Records.Outgoing.InstalledPinControl

/-! The empty-space estimate for the physical housing pin. Cutoff
localization enters through a single unitary error on the whole soft
subspace. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {R : ℝ}

/-- A pin whose defect range has a high-frequency leg vanishes on the
whole empty cut. The statement keeps the physical field identification
in the defect support and in the empty column. -/
theorem calibratedPin_zero_on_soft_of_high {K : Hilbert} (V : Iso K x.H)
    (T : Between K x.H) (ζ : ℝ)
    (hT : ∀ u n, ∀ᵐ k : Shell n ∂volume,
      (∀ i, frequency c (k i) ≤ 3 * bandwidth R) →
        x.F.wave n (x.J.symm (T u)) k = 0)
    (v : x.H.E) (hv : soft x R ζ v) :
    calibratedPin V T (x.J v) = 0 := by
  have hadj : T.adjoint (x.J v) = 0 := by
    apply ext_inner_left ℂ
    intro u
    rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right]
    have h := housingSoft_inner_eq_zero_of_high x R ζ (x.J.symm (T u)) v (hT u) hv
    have hJ := x.J.inner_map_map (x.J.symm (T u)) v
    rw [LinearIsometryEquiv.apply_symm_apply, h] at hJ
    exact hJ
  unfold calibratedPin
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hadj, map_zero, map_zero]

/-- Conjugating a pin that annihilates the complete soft space costs
at most the pin norm times the uniform localization error. The result
uses the orthogonal projector of the same empty isometry as the bank. -/
theorem pullOp_pin_emptySoft_norm {K₀ H₀ : Hilbert} (A : Iso K₀ H₀)
    (U : Unitary H₀ H₀) (K : Op H₀) (hK : ∀ w, K (A w) = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hU : ∀ w, ‖U (A w) - A w‖ ≤ ε * ‖w‖) :
    ‖pullOp U K * projector A‖ ≤ ‖K‖ * ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hε)
  intro v
  let w := A.toContinuousLinearMap.adjoint v
  have hw : ‖w‖ ≤ ‖v‖ := by
    have hA : ‖A.toContinuousLinearMap.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact A.norm_toContinuousLinearMap_le
    exact (A.toContinuousLinearMap.adjoint.le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans_eq (one_mul _))
  change ‖U.symm (K (U (A w)))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  have he : K (U (A w) - A w) = K (U (A w)) := by rw [map_sub, hK, sub_zero]
  rw [← he]
  exact (K.le_opNorm _).trans <|
    (mul_le_mul_of_nonneg_left (hU w) (norm_nonneg _)).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hw (mul_nonneg (norm_nonneg _) hε)

/-- The bank uses precisely the full soft factor, so the compact
correction bound follows for any housing model with the displayed
localization error and ideal high-defect support. -/
theorem calibratedPin_compact_emptySoft_norm
    {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {d : Mesh} {s₀ : ℕ} {C δ : ℝ} {G : Housing M d R s₀ C δ}
    (H : HousingTensor G) {K : Hilbert} (V : Iso K x.H) (T : Between K x.H)
    (U : Unitary x.H x.H)
    (hT : ∀ u n, ∀ᵐ k : Shell n ∂volume,
      (∀ i, frequency c (k i) ≤ 3 * bandwidth R) →
        x.F.wave n (x.J.symm (T u)) k = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ∀ v, ‖U (emptySoftIso H v) - emptySoftIso H v‖ ≤ ε * ‖v‖) :
    ‖pullOp U (calibratedPin V T) * projector (emptySoftIso H)‖ ≤
        ‖calibratedPin V T‖ * ε := by
  apply pullOp_pin_emptySoft_norm _ _ _ _ hε hU
  intro w
  have hw : soft x R d.ζ (H.softIso w) := by
    change H.softIso w ∈ {v | soft x R d.ζ v}
    rw [← H.softSpace]
    exact ⟨w, rfl⟩
  exact calibratedPin_zero_on_soft_of_high V T d.ζ hT (H.softIso w) hw

/-- The number-graph localization estimate gives the empty-soft
operator error with the actual canonical number cut and its 3/2 weight. -/
theorem calibratedPin_compact_emptySoft_weighted
    {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {d : Mesh} {s₀ : ℕ} {C δ : ℝ} {G : Housing M d R s₀ C δ}
    (H : HousingTensor G) {K : Hilbert} (V : Iso K x.H) (T : Between K x.H)
    (U : Unitary x.H x.H)
    (hT : ∀ u n, ∀ᵐ k : Shell n ∂volume,
      (∀ i, frequency c (k i) ≤ 3 * bandwidth R) →
        x.F.wave n (x.J.symm (T u)) k = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ∀ v w, soft x R d.ζ v →
      Graph (x.F.number.mult fun n => ((1 + n) ^ (3 / 2 : ℝ) : ℝ)) v w →
      ‖U (x.J v) - x.J v‖ ≤ ε * ‖w‖) :
    ‖pullOp U (calibratedPin V T) * projector (emptySoftIso H)‖ ≤
      ‖calibratedPin V T‖ * (ε * (1 + (↑(2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) := by
  apply calibratedPin_compact_emptySoft_norm H V T U hT (mul_nonneg hε (by positivity))
  intro v
  have hv : soft x R d.ζ (H.softIso v) := by
    change H.softIso v ∈ {v | soft x R d.ζ v}
    rw [← H.softSpace]
    exact ⟨v, rfl⟩
  obtain ⟨w, hw, hb⟩ := housingSoft_localizationWeight x R d.ζ _ hv
  change ‖U (x.J (H.softIso v)) - x.J (H.softIso v)‖ ≤ _
  refine (hU _ w hv hw).trans ?_
  rw [mul_assoc, ← H.softIso.norm_map v]
  exact mul_le_mul_of_nonneg_left hb hε

end QG.Scalar.Records
