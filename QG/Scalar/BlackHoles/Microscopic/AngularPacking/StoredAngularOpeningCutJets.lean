import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformOpening

/-! Joint momentum and energy cutoff derivatives at the original opening width. -/

noncomputable section

open QG.ScalarModel QG.Canonical QG.ScalarModel.BH
open scoped ContDiff

namespace QG.Scalar.Microscopic.StoredAngularOpeningCutJets

open StoredAngularFixedSelectors
open StoredAngularUniformOpening (width width_and_degree_rate)
open StoredPartnerColumns (count)
open private cutCoefficient leg angularGate from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformCut
open private bump_eq_scalarCut momentumReference from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFixedSelectors
open private bump_bound from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs

private def referenceProfile (z : Space3 × ℝ) : ℝ :=
  momentumReference z.1 * reference z.2

/-- This is the joint cutoff used in the stored partner coefficient. -/
def labelCut (e : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : Space3 × ℝ) : ℝ :=
  momentumCut hδ z.1 * energyCut e hδ z.2

theorem cutCoefficient_eq (e : ℝ) (odd : Bool) {δ : ℝ} (hδ : 0 < δ)
    (z : Space3 × ℝ) (y : Shell (count odd)) :
    cutCoefficient e odd hδ z.1 z.2 y =
      (↑(labelCut e hδ z * ∏ j, leg odd (y j)) : ℂ) * angularGate odd y := by
  rfl

private theorem referenceProfile_smooth : ContDiff ℝ ∞ referenceProfile :=
  (reference.contDiff.comp ((contDiff_norm_sq ℝ).comp contDiff_fst)).mul
    (reference.contDiff.comp contDiff_snd)

private theorem referenceProfile_compact : HasCompactSupport referenceProfile := by
  apply HasCompactSupport.intro ((isCompact_closedBall (0 : Space3) 1).prod
    (isCompact_closedBall (0 : ℝ) 1))
  intro z hz
  by_contra! hn
  have hp := bump_bound (a := 0) (r := 1) (left_ne_zero_of_mul hn)
  have he := bump_bound (a := 0) (r := 1) (right_ne_zero_of_mul hn)
  rw [sub_zero, abs_of_nonneg (sq_nonneg (‖z.1‖))] at hp
  rw [sub_zero] at he
  apply hz
  exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg z.1],
    by simpa [Metric.mem_closedBall, Real.dist_eq] using he.le⟩

private theorem labelCut_eq (e : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    labelCut e hδ = fun z => referenceProfile (δ⁻¹ • (z - (0, e))) := by
  funext z
  have hp : momentumCut hδ z.1 = momentumReference (δ⁻¹ • z.1) := by
    rw [momentumCut, bump_eq_scalarCut, scalarCut, sub_zero, momentumReference, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), smul_eq_mul, mul_pow, inv_pow]
  rw [labelCut, hp, energyCut, bump_eq_scalarCut]
  simp [referenceProfile, scalarCut]

/-- A derivative of total order `q`, including mixed energy-momentum
directions, costs only `q` inverse widths in the product-space operator norm. -/
theorem labelCut_derivative_bound (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ (e δ : ℝ) (hδ : 0 < δ) z,
      ‖iteratedFDeriv ℝ q (labelCut e hδ) z‖ ≤ K * (δ⁻¹)^q := by
  obtain ⟨K, hK, hb⟩ :=
    referenceProfile_compact.exists_bound_iteratedFDeriv referenceProfile_smooth q
  refine ⟨K, hK, fun e δ hδ z => ?_⟩
  rw [labelCut_eq, iteratedFDeriv_comp_sub (f := fun u => referenceProfile (δ⁻¹ • u)),
    congrFun (iteratedFDeriv_comp_const_smul δ⁻¹
      (referenceProfile_smooth.of_le (by simp) : ContDiff ℝ q referenceProfile)) _,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_pos.mpr hδ).le _), mul_comm K]
  exact mul_le_mul_of_nonneg_left (hb q le_rfl _) (pow_nonneg (inv_pos.mpr hδ).le _)

/-- The literal width chosen by the Fock installation gives one factor
of `m^(1-τ)` per derivative of the joint label cut, at fixed design `C`. -/
theorem opening_labelCut_derivative_bound (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
      {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
      {m τ C : ℝ} (P : QG.Canonical.BH.IdleLaw.Opening B s),
      7 * P.ports.C < C → IdleLaw.threshold s ≤ m → τ ≤ 7/36 →
      ∀ (odd : Bool) (hδ : 0 < width odd P.d.partner m τ C) z,
        ‖iteratedFDeriv ℝ q (labelCut P.d.partner hδ) z‖ ≤
          K * ((450*C+4/C)*m^(1-τ))^q := by
  obtain ⟨K, hK, hb⟩ := labelCut_derivative_bound q
  refine ⟨K, hK, ?_⟩
  intro c x w f J F B s m τ C P hports hm hτ odd hδ z
  refine (hb _ _ hδ z).trans ?_
  have hdeg : 0 ≤ (IdleLaw.Jp s : ℝ)/P.d.partner :=
    div_nonneg (Nat.cast_nonneg _) P.d.allowed.2.2.2.2.2.2.2.2.1.le
  have hwidth := (le_add_of_nonneg_right hdeg).trans (width_and_degree_rate P hports hm hτ odd)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr hδ).le hwidth q) hK

/-- With the shape held fixed, the literal unnormalized coefficient
has the same joint label rate, multiplied by its fixed shape factor. -/
theorem cutCoefficient_label_derivative_bound (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ (e δ : ℝ) (hδ : 0 < δ) (odd : Bool)
      (y : Shell (count odd)) z,
        ‖iteratedFDeriv ℝ q (fun a : Space3 × ℝ => cutCoefficient e odd hδ a.1 a.2 y) z‖ ≤
          ‖(↑(∏ j, leg odd (y j)) : ℂ) * angularGate odd y‖ * (K * (δ⁻¹)^q) := by
  obtain ⟨K, hK, hb⟩ := labelCut_derivative_bound q
  refine ⟨K, hK, fun e δ hδ odd y z => ?_⟩
  let w : ℂ := (↑(∏ j, leg odd (y j)) : ℂ) * angularGate odd y
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have heq : (fun a : Space3 × ℝ => cutCoefficient e odd hδ a.1 a.2 y) =
      L ∘ labelCut e hδ := by
    funext a
    rw [cutCoefficient_eq, Complex.ofReal_mul]
    simp [L, w, Complex.real_smul, mul_assoc]
  have hs : ContDiff ℝ ∞ (labelCut e hδ) := by
    rw [labelCut_eq]
    exact referenceProfile_smooth.comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)
  rw [heq]
  refine (L.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp)).trans ?_
  have hL : ‖L‖ ≤ ‖w‖ := by
    rw [show ‖L‖ = ‖(ContinuousLinearMap.id ℝ ℝ)‖ * ‖w‖ by
      exact ContinuousLinearMap.norm_smulRight_apply _ _, ContinuousLinearMap.norm_id, one_mul]
  exact mul_le_mul hL (hb _ _ hδ z) (norm_nonneg _) (norm_nonneg _)

end QG.Scalar.Microscopic.StoredAngularOpeningCutJets
