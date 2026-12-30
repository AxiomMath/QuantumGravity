import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJetIntegration
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJetMoment
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierTameProduct
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierCylinderParseval

/-! The adjacent derivative recurrence on the physical carrier cylinder.
Spatial directions are arbitrary, so the same proof uses ε-scaled
directions without any dependence of the constant on ε. -/

noncomputable section
open MeasureTheory QG.ScalarModel
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private local instance carrierJetPeriod : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

private abbrev jetMeasure : Measure (CarrierPhase × Space3) :=
  carrierPhaseProbability.prod volume

private theorem jetExponent_finite {m j : ℕ} (hm : 0 < m) (hj : 0 < j) :
    carrierJetExponent m j = ENNReal.ofReal (2 * (m : ℝ) / j) := by
  rw [carrierJetExponent, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]

theorem jetExponent_two_le {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    2 ≤ carrierJetExponent m j := by
  by_cases hz : j = 0
  · simp [hz]
  · have hj' : 0 < j := Nat.pos_of_ne_zero hz
    rw [jetExponent_finite hm hj', ← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < j)).mpr
    gcongr

private theorem holder_jet_neighbors {m j : ℕ} (hm : 0 < m) (hj : 0 < j) :
    ENNReal.HolderTriple (carrierJetExponent m (j-1)) (carrierJetExponent m (j+1))
      (ENNReal.ofReal ((2 * (m : ℝ) / j) / 2)) := by
  refine ⟨?_⟩
  have ha : 0 < (2 * (m : ℝ) / j) / 2 := by positivity
  simp only [carrierJetExponent, inv_inv]
  rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have hj' : 1 ≤ j := hj
  rw [← add_div, Nat.cast_sub hj', Nat.cast_add, Nat.cast_one]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hj'' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  field_simp
  ring

private theorem adjacent_jet_abs_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v w : X → ℝ} {p : ℝ} (hp : 2 < p)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w μ)
    (habs : Integrable (fun x => ‖u x‖ * ‖w x‖ * ‖v x‖ ^ (p-2)) μ) :
    Integrable (fun x => u x * ((p-1) * |v x| ^ (p-2) * w x)) μ ∧
      ((∫ x, |v x| ^ p ∂μ) = -(∫ x, u x * ((p-1) * |v x| ^ (p-2) * w x) ∂μ) →
        (∫ x, ‖v x‖ ^ p ∂μ) ≤ (p-1) * (∫ x, ‖u x‖ * ‖w x‖ * ‖v x‖ ^ (p-2) ∂μ)) := by
  have hp₁ : 0 ≤ p-1 := by linarith
  let D (x : X) := u x * ((p-1) * |v x| ^ (p-2) * w x)
  let A (x : X) := ‖u x‖ * ‖w x‖ * ‖v x‖ ^ (p-2)
  have hnorm (x : X) : ‖D x‖ = (p-1) * A x := by
    simp only [D, A, norm_mul, Real.norm_eq_abs, abs_of_nonneg hp₁,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (v x)) _)]
    ring
  have hm : AEStronglyMeasurable D μ := by
    have ha : AEStronglyMeasurable (fun x => |v x| ^ (p-2)) μ :=
      (Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable (continuous_abs.comp_aestronglyMeasurable hv)
    exact hu.mul ((aestronglyMeasurable_const.mul ha).mul hw)
  have hD : Integrable D μ := (habs.const_mul (p-1)).mono' hm
      (Filter.Eventually.of_forall fun x => (hnorm x).le)
  refine ⟨hD, fun h => ?_⟩
  change (∫ x, |v x| ^ p ∂μ) = -(∫ x, D x ∂μ) at h
  simp only [Real.norm_eq_abs] at ⊢
  rw [← integral_const_mul, show (fun x => (p-1) * (|u x| * |w x| * |v x| ^ (p-2))) =
      (fun x => ‖D x‖) from funext fun x => (hnorm x).symm, h]
  exact (show -(∫ x, D x ∂μ) ≤ ‖∫ x, D x ∂μ‖ by
    simpa only [abs_neg, Real.norm_eq_abs] using le_abs_self (-(∫ x, D x ∂μ))).trans
      (norm_integral_le_integral_norm D)


/-- In the spatial case, the consecutive jets use one fixed real
direction, including a rescaled direction. In the angular case they are
derivatives along the lifted periodic coordinate. -/
def CarrierAdjacentJets (u v w : CarrierPhase × Space3 → ℝ) : Prop :=
  (∃ e : Space3, (∀ θ x, HasLineDerivAt ℝ (fun y => u (θ,y)) (v (θ,x)) x e) ∧
    (∀ θ x, HasLineDerivAt ℝ (fun y => v (θ,y)) (w (θ,x)) x e)) ∨
  ((∀ x (t : ℝ), HasDerivAt (fun s : ℝ => u (s,x)) (v (t,x)) t) ∧
    (∀ x (t : ℝ), HasDerivAt (fun s : ℝ => v (s,x)) (w (t,x)) t) ∧
    (∀ x, Continuous (fun θ => w (θ,x))))

/-- Quantitative adjacent Sobolev interpolation on the actual physical
cylinder. Its constant is independent of the carrier, derivative
directions, spatial envelope scaling, and support radii. -/
theorem lpNorm_carrierAdjacentJets_sq_le {m j : ℕ} (hj : 0 < j) (hjm : j < m)
    {u v w : CarrierPhase × Space3 → ℝ} (h : CarrierAdjacentJets u v w)
    (hu : MemLp u 2 jetMeasure) (hv : MemLp v 2 jetMeasure) (hw : MemLp w 2 jetMeasure)
    {U V W : ℝ} (hU : ∀ᵐ x ∂jetMeasure, ‖u x‖ ≤ U)
    (hV : ∀ᵐ x ∂jetMeasure, ‖v x‖ ≤ V) (hW : ∀ᵐ x ∂jetMeasure, ‖w x‖ ≤ W) :
    lpNorm v (carrierJetExponent m j) jetMeasure ^ 2 ≤
      (2 * (m : ℝ)) * lpNorm u (carrierJetExponent m (j-1)) jetMeasure *
        lpNorm w (carrierJetExponent m (j+1)) jetMeasure := by
  have hm : 0 < m := hj.trans hjm
  let p : ℝ := 2 * (m : ℝ) / j
  have hpj : 2 < p := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < j)).mpr
    gcongr
  have hp : 0 < p := zero_lt_two.trans hpj
  have hp₂ : 0 < p-2 := sub_pos.mpr hpj
  have hpconst : p-1 ≤ 2 * (m : ℝ) := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hh : p ≤ 2 * (m : ℝ) := by
      exact div_le_self (by positivity) hj'
    linarith
  have hu' := carrier_memLp_of_bounded_two (jetExponent_two_le hm (by omega : j-1 ≤ m)) hu hU
  have hv' := carrier_memLp_of_bounded_two (jetExponent_two_le hm hjm.le) hv hV
  have hw' := carrier_memLp_of_bounded_two (jetExponent_two_le hm (by omega : j+1 ≤ m)) hw hW
  rw [jetExponent_finite hm hj] at hv' ⊢
  have h₁ : Integrable (fun x => ‖v x‖ ^ p) jetMeasure := by
    change MemLp v (ENNReal.ofReal p) jetMeasure at hv'
    have hf := hv'.integrable_norm_rpow (by simpa using hp) ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp.le] using hf
  have hab := holder_jet_neighbors hm hj
  have h₃ := integrable_adjacent_jet_rhs hpj hab hu' hv' hw'
  obtain ⟨h₂, hcost⟩ := adjacent_jet_abs_bound hpj hu.aestronglyMeasurable
    hv.aestronglyMeasurable hw.aestronglyMeasurable h₃
  have h₀ : Integrable (fun x => u x * (|v x| ^ (p-2) * v x)) jetMeasure := by
    let _ : ENNReal.HolderTriple 2 2 1 := by
      have hr : Real.HolderTriple 2 2 1 := by rw [Real.holderTriple_iff]; norm_num
      simpa using hr.ennrealOfReal
    have hi : Integrable (fun x => ‖u x‖ * ‖v x‖) jetMeasure :=
      memLp_one_iff_integrable.mp (hu.norm.smul (r := 1) hv.norm)
    have ha : AEStronglyMeasurable (fun x => |v x| ^ (p-2)) jetMeasure :=
      (Real.continuous_rpow_const hp₂.le).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    apply (hi.const_mul (V ^ (p-2))).mono'
      (hu.aestronglyMeasurable.mul (ha.mul hv.aestronglyMeasurable))
    filter_upwards [hV] with x hx
    change ‖u x * (|v x| ^ (p-2) * v x)‖ ≤ V ^ (p-2) * (‖u x‖ * ‖v x‖)
    rw [← mul_assoc, norm_mul, norm_mul, mul_left_comm (V ^ (p-2)), ← mul_assoc]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg (v x)) _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hx hp₂.le) (norm_nonneg _))
      (norm_nonneg _)
  have he : (∫ x, |v x| ^ p ∂jetMeasure) =
      -(∫ x, u x * ((p-1) * |v x| ^ (p-2) * w x) ∂jetMeasure) := by
    rcases h with ⟨e, h₄, h₅⟩ | ⟨h₄, h₅, h₆⟩
    · exact integral_adjacent_jet_eq_prod_spatial hpj h₄ h₅ h₀ h₁ h₂
    · exact integral_adjacent_jet_eq_prod_circle hpj h₄ h₅ h₆ h₁ h₂
  refine (lpNorm_adjacent_jet_sq_le hpj hab hu' hv' hw' h₁ h₃ (hcost he)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpconst lpNorm_nonneg) lpNorm_nonneg

end QG.Scalar.Geometry.AuxiliaryPrice
