import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPolygonCoordinates
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The Cartesian half-density is smooth on its positive branch,
and compact profiles supported inside that branch extend smoothly. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BindingRanges
open QG.Canonical.BodyPlacement
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Microscopic.StoredPartnerRegularity

open StoredPolygonCoordinates

variable {n : ℕ} {c : Constants}

theorem contDiff_momentum (c : Constants) : ContDiff ℝ ∞ (Body.momentum c : Shell n → Space3) := by
  unfold Body.momentum
  fun_prop

theorem contDiff_centred : ContDiff ℝ ∞ (centred : Shell n → Shell n) := by
  unfold centred
  fun_prop

theorem continuous_radius (c : Constants) : Continuous (radius c : Shell n → ℝ) := by
  unfold radius
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp contDiff_centred.continuous).norm)

theorem energy_contDiffAt {k : Shell n} (hk : ∀ j, k j ≠ 0) :
    ContDiffAt ℝ ∞ (Body.energy c) k := by
  unfold Body.energy frequency
  exact ContDiffAt.sum fun j _ => contDiffAt_const.mul
    ((contDiffAt_norm ℝ (hk j)).comp k (contDiff_apply ℝ Space3 j).contDiffAt)

theorem radius_contDiffAt {k : Shell n} (hk : ∀ j, centred k j ≠ 0) :
    ContDiffAt ℝ ∞ (radius c) k := by
  unfold radius
  apply contDiffAt_const.mul
  exact ContDiffAt.sum fun j _ => (contDiffAt_norm ℝ (hk j)).comp k
    (((contDiff_apply ℝ Space3 j).comp contDiff_centred).contDiffAt)

theorem shape_contDiffAt {k : Shell n} (hk : ∀ j, centred k j ≠ 0) (hr : radius c k ≠ 0) :
    ContDiffAt ℝ ∞ shape k := by
  have hsum : (∑ j, ‖centred k j‖) ≠ 0 := fun he => hr (by simp [radius, he])
  have hnorm : ContDiffAt ℝ ∞ (fun k : Shell n => ∑ j, ‖centred k j‖) k :=
    ContDiffAt.sum fun j _ => (contDiffAt_norm ℝ (hk j)).comp k
      (((contDiff_apply ℝ Space3 j).comp contDiff_centred).contDiffAt)
  change ContDiffAt ℝ ∞ (fun k : Shell n => (∑ j, ‖centred k j‖)⁻¹ • centred k) k
  exact (hnorm.inv hsum).smul contDiff_centred.contDiffAt

theorem restore (hn : 0 < n) {k : Shell n} (hr : radius c k ≠ 0) :
    partnerPolygon c (Body.momentum c k) (radius c k) 1 (shape k) = k := by
  have hnon : (∑ j, ‖centred k j‖) ≠ 0 := fun he => hr (by simp [radius, he])
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hG (y : Shell n) (j : Fin n) : spun 1 y j = y j := by
    ext i
    change (1 : Mat3).mulVec (y j) i = y j i
    rw [Matrix.one_mulVec]
  rw [polygon_eq]
  funext j
  simp only [hG, Body.momentum, radius, shape, smul_smul]
  have h₁ : ((n : ℝ) * c.length)⁻¹ * c.length = (n : ℝ)⁻¹ := by
    field_simp [hn', (length_pos c).ne']
  have h₂ : (c.length * (∑ j, ‖centred k j‖) / c.length) * (∑ j, ‖centred k j‖)⁻¹ = 1 := by
    field_simp [(length_pos c).ne', hnon]
  rw [h₁, h₂, one_smul, centred]
  abel

theorem derivative (hn : 0 < n) {k : Shell n} (hr : radius c k ≠ 0) (hk : ∀ j, k j ≠ 0) :
    deriv (fun a => Body.energy c (partnerPolygon c (Body.momentum c k) a 1 (shape k)))
        (radius c k) = ∑ j, ⟪k j, shape k j⟫_ℝ / ‖k j‖ := by
  let p := Body.momentum c k
  let y := shape k
  let q (a : ℝ) := partnerPolygon c p a 1 y
  have hq : q (radius c k) = k := restore hn hr
  have hG (j : Fin n) : spun 1 y j = y j := by
    ext i
    change (1 : Mat3).mulVec (y j) i = y j i
    rw [Matrix.one_mulVec]
  have hq' (a : ℝ) (j : Fin n) :
      q a j = ((n : ℝ) * c.length)⁻¹ • p + a • (c.length⁻¹ • y j) := by
    simp [q, polygon_eq, hG, div_eq_mul_inv, smul_smul]
  have hEach (j : Fin n) :
      HasDerivAt (fun a => ‖q a j‖)
        (⟪k j, c.length⁻¹ • y j⟫_ℝ / ‖k j‖) (radius c k) := by
    have hlin : HasDerivAt (fun a : ℝ => q a j) (c.length⁻¹ • y j) (radius c k) := by
      simp_rw [hq']
      exact ((hasDerivAt_id (radius c k)).smul_const _).const_add _ |>.congr_deriv (one_smul ℝ _)
    have hs := hlin.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr (show q (radius c k) j ≠ 0 by rw [hq]; exact hk j)))
    simp only [Real.sqrt_sq (norm_nonneg _), hq] at hs
    exact hs.congr_deriv (by ring)
  have htotal := (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) => hEach j).const_mul c.length
  have hEnergy : (fun a => Body.energy c (q a)) = fun a => c.length * ∑ j, ‖q a j‖ := by
    funext a
    simp only [Body.energy, frequency, Finset.mul_sum]
  change deriv (fun a => Body.energy c (q a)) (radius c k) = _
  rw [hEnergy]
  simp only [Finset.sum_apply] at htotal
  rw [htotal.deriv]
  simp only [real_inner_smul_right, mul_div_assoc, ← Finset.mul_sum, ← mul_assoc,
    mul_inv_cancel₀ (length_pos c).ne', one_mul, y]

def slope (k : Shell n) : ℝ := ∑ j, ⟪k j, shape k j⟫_ℝ / ‖k j‖

theorem contDiffAt_slope {k : Shell n} (hC : ∀ j, centred k j ≠ 0) (hK : ∀ j, k j ≠ 0)
    (hR : radius c k ≠ 0) : ContDiffAt ℝ ∞ slope k := by
  unfold slope
  refine ContDiffAt.sum fun j _ => ?_
  have h₁ := (contDiff_apply ℝ Space3 (n := ∞) j).contDiffAt (x := k)
  have h₂ := ((contDiff_apply ℝ Space3 (n := ∞) j).contDiffAt (x := shape k)).comp k (shape_contDiffAt hC hR)
  exact (h₁.inner ℝ h₂).div ((contDiffAt_norm ℝ (hK j)).comp k h₁) (norm_ne_zero_iff.mpr (hK j))

def Regular (c : Constants) (k : Shell n) : Prop :=
  (∀ j, k j ≠ 0) ∧ (∀ j, centred k j ≠ 0) ∧ 0 < radius c k ∧ 0 < slope k

private theorem regular_nhds {k : Shell n} (hk : Regular c k) :
    ∀ᶠ q in 𝓝 k, Regular c q := by
  have h₁ (j : Fin n) : ∀ᶠ q : Shell n in 𝓝 k, q j ≠ 0 :=
    ((continuous_apply j).continuousAt).eventually_ne (hk.1 j)
  have h₂ (j : Fin n) : ∀ᶠ q : Shell n in 𝓝 k, centred q j ≠ 0 :=
    ((continuous_apply j).comp contDiff_centred.continuous).continuousAt.eventually_ne (hk.2.1 j)
  have h₃ := (continuous_radius c).continuousAt.eventually (eventually_gt_nhds hk.2.2.1)
  have h₄ := (contDiffAt_slope hk.2.1 hk.1 hk.2.2.1.ne').continuousAt.eventually
    (eventually_gt_nhds hk.2.2.2)
  filter_upwards [eventually_all.mpr h₁, eventually_all.mpr h₂, h₃, h₄] with q hq₁ hq₂ hq₃ hq₄
  exact ⟨hq₁, hq₂, hq₃, hq₄⟩

theorem halfDensity_eq (hn : 0 < n) {k : Shell n} (hk : Regular c k) :
    EmissionProfile.halfDensity c k = Real.sqrt ((radius c k)^(3*n-4) / slope k) := by
  change Real.sqrt (polygonDensity c _ (radius c k) 1 _) = _
  rw [polygonDensity, derivative hn hk.2.2.1.ne' hk.1]
  rfl

theorem halfDensity_contDiffAt (hn : 0 < n) {k : Shell n} (hk : Regular c k) :
    ContDiffAt ℝ ∞ (EmissionProfile.halfDensity c) k := by
  have hs := contDiffAt_slope hk.2.1 hk.1 hk.2.2.1.ne'
  have hR := radius_contDiffAt (c := c) hk.2.1
  have hpos := div_pos (pow_pos hk.2.2.1 (3*n-4)) hk.2.2.2
  apply ((hR.pow _).div hs hk.2.2.2.ne').sqrt hpos.ne' |>.congr_of_eventuallyEq
  exact (regular_nhds hk).mono fun _ hq => halfDensity_eq hn hq

theorem halfDensity_pos (hn : 0 < n) {k : Shell n} (hk : Regular c k) :
    0 < EmissionProfile.halfDensity c k := by
  rw [halfDensity_eq hn hk]
  exact Real.sqrt_pos.mpr (div_pos (pow_pos hk.2.2.1 _) hk.2.2.2)

/-- A compact numerator vanishing near the singular set can be divided
by the actual Cartesian half-density without losing smoothness. -/
theorem smooth_div_halfDensity (hn : 0 < n) {g : Shell n → ℂ}
    (hg : ∀ k ∈ tsupport g, ContDiffAt ℝ ∞ g k)
    (hreg : tsupport g ⊆ {k | Regular c k}) :
    ContDiff ℝ ∞ (fun k => g k / (EmissionProfile.halfDensity c k : ℂ)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k ∈ tsupport g
  · have hinv := (halfDensity_contDiffAt hn (hreg hk)).inv (halfDensity_pos hn (hreg hk)).ne'
    have hC : ContDiffAt ℝ ∞ (fun q => ↑((EmissionProfile.halfDensity c q)⁻¹) : Shell n → ℂ) k :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp k hinv
    simpa only [Complex.ofReal_inv, div_eq_mul_inv] using (hg k hk).mul hC
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have hzero : g =ᶠ[𝓝 k] 0 := notMem_tsupport_iff_eventuallyEq.mp hk
    filter_upwards [hzero] with q hq
    simp [hq]

end QG.Scalar.Microscopic.StoredPartnerRegularity
