import QG.Scalar.BlackHoles.Barriers.Apertures.AngularTailPointwise
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes
import Mathlib.Analysis.SpecificLimits.Normed

/-! Strict power and entropy estimates for the small-frequency, high-degree region. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped ENNReal

namespace QG.Scalar.Barriers

private theorem angularTailMajorant_nonneg (z : ℝ) (hz : 0 ≤ z) :
    (∀ n, 0 ≤ angularTailMoment n z) ∧ (∀ n, 0 ≤ angularTailPlanckMajorant n z) := by
  constructor
  · intro n
    unfold angularTailMoment
    positivity
  · intro n
    unfold angularTailPlanckMajorant angularTailMoment
    positivity

private theorem angularTailTransmissionBound_nonneg (l : ℕ) :
    0 ≤ angularTailTransmissionBound l := by
  have := angularTailRatio_bounds.1.le
  unfold angularTailTransmissionBound
  positivity

private theorem angularTailPowerIntegral (l : ℕ) :
    (∫ z in Ioi 0, angularTailPowerMajorant l z) =
      (angularTailTransmissionBound l/(157/25))*(8/25^4) := by
  unfold angularTailPowerMajorant
  rw [integral_const_mul, angularTailPlanckMajorant_integral]
  norm_num [Nat.factorial]

private theorem angularTailEntropyIntegral (l : ℕ) :
    (∫ z in Ioi 0, angularTailEntropyMajorant l z) =
      (angularTailTransmissionBound l/(157/25))*
        ((8/5*(l : ℝ))*(3/25^3) + 8/25^3) +
        ((101/100)*angularTailRatio^l/(157/25))*(1/25) := by
  have h₂ := (angularTailPlanckMajorant_integrable 2).const_mul (8/5*(l : ℝ))
  have h₃ := (angularTailPlanckMajorant_integrable 3).const_mul 25
  have h₀ := (angularTailMoment_integrable 0).const_mul ((101/100)*angularTailRatio^l/(157/25))
  have h₂₃ := (h₂.add h₃).const_mul (angularTailTransmissionBound l/(157/25))
  change IntegrableOn (fun z : ℝ => (angularTailTransmissionBound l/(157/25)) *
    ((8/5*(l : ℝ))*angularTailPlanckMajorant 2 z + 25*angularTailPlanckMajorant 3 z))
    (Ioi 0) at h₂₃
  unfold angularTailEntropyMajorant
  rw [integral_add h₂₃ h₀, integral_const_mul, integral_add h₂ h₃,
    integral_const_mul, integral_const_mul, integral_const_mul,
    angularTailPlanckMajorant_integral, angularTailPlanckMajorant_integral,
    angularTailMoment_integral]
  norm_num [Nat.factorial]

private theorem lintegral_angularTail_majorized {h M : ℝ → ℝ} {w : ℝ}
    (hM : IntegrableOn M (Ioi 0)) (hM₀ : ∀ z > 0, 0 ≤ M z)
    (hle : ∀ z > 0, z ≤ w → h z/(2*Real.pi) ≤ M z) :
    (∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal ((if z ≤ w then h z else 0)/(2*Real.pi))) ≤
      ENNReal.ofReal (∫ z : ℝ in Ioi 0, M z) := by
  have hposit : 0 ≤ᵐ[volume.restrict (Ioi 0)] M :=
    (ae_restrict_mem measurableSet_Ioi).mono hM₀
  rw [ofReal_integral_eq_lintegral_ofReal hM hposit]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with z hz
  by_cases hw : z ≤ w
  · exact ENNReal.ofReal_le_ofReal (by simpa only [ite_eq_left hw] using hle z hz hw)
  · simp only [ite_eq_right hw, zero_div, ENNReal.ofReal_zero, zero_le]

private theorem angularTail_power_mode (F : Barrier) (i : ModeIndex) (hi : 18 ≤ i.degree) :
    (∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal
      ((if z ≤ (i.degree : ℝ)/12 then z * occupation F i z else 0)/(2*Real.pi))) ≤
      ENNReal.ofReal ((angularTailTransmissionBound i.degree/(157/25))*(8/25^4)) := by
  rw [← angularTailPowerIntegral]
  refine lintegral_angularTail_majorized
    ((angularTailPlanckMajorant_integrable 3).const_mul _) ?_
    (fun _ hz hw => power_angularTail_integrand_le F i hi hz hw)
  intro z hz
  have hM := angularTailTransmissionBound_nonneg i.degree
  exact mul_nonneg (by positivity) ((angularTailMajorant_nonneg z hz.le).2 3)

private theorem angularTail_entropy_mode (F : Barrier) (i : ModeIndex) (hi : 18 ≤ i.degree) :
    (∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal
      ((if z ≤ (i.degree : ℝ)/12 then boson (occupation F i z) else 0)/(2*Real.pi))) ≤
      ENNReal.ofReal ((angularTailTransmissionBound i.degree/(157/25))*
        ((8/5*(i.degree : ℝ))*(3/25^3) + 8/25^3) +
        ((101/100)*angularTailRatio^i.degree/(157/25))*(1/25)) := by
  rw [← angularTailEntropyIntegral]
  have h₂ := (angularTailPlanckMajorant_integrable 2).const_mul (8/5*(i.degree : ℝ))
  have h₃ := (angularTailPlanckMajorant_integrable 3).const_mul 25
  have h₀ := (angularTailMoment_integrable 0).const_mul ((101/100)*angularTailRatio^i.degree/(157/25))
  have h₂₃ := (h₂.add h₃).const_mul (angularTailTransmissionBound i.degree/(157/25))
  refine lintegral_angularTail_majorized (h₂₃.add h₀) ?_
    (fun _ hz hw => entropy_angularTail_integrand_le F i hi hz hw)
  intro z hz
  obtain ⟨hM, hP⟩ := angularTailMajorant_nonneg z hz.le
  have h₂_nonneg := hP 2
  have h₃_nonneg := hP 3
  have h₀_nonneg := hM 0
  have hG := angularTailTransmissionBound_nonneg i.degree
  have hρ := angularTailRatio_bounds.1.le
  unfold angularTailEntropyMajorant
  positivity

/-- Exact weighted geometric sum for the degrees from 18 onward. -/
theorem angularTail_degree_sum {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∑' l : ℕ, if 18 ≤ l then ENNReal.ofReal ((A+B*l)*angularTailRatio^l) else 0) =
      ENNReal.ofReal (angularTailRatio^18 *
        ((A+18*B)/(1-angularTailRatio)+B*angularTailRatio/(1-angularTailRatio)^2)) := by
  let S : Set ℕ := Ici 18
  let e : ℕ ≃ S :=
    { toFun := fun n => ⟨n+18, Nat.le_add_left 18 n⟩
      invFun := fun n => n.val-18
      left_inv := fun _ => Nat.add_sub_cancel _ _
      right_inv := fun n => Subtype.ext (Nat.sub_add_cancel n.property) }
  let g : ℕ → ℝ := fun n => (A+B*((n+18 : ℕ) : ℝ))*angularTailRatio^(n+18)
  have hR := angularTailRatio_bounds.1.le
  have hr : ‖angularTailRatio‖ < 1 := by
    simpa only [Real.norm_of_nonneg hR] using angularTailRatio_bounds.2
  have hg₁ := (hasSum_geometric_of_norm_lt_one hr).mul_left (A+18*B)
  have hg₂ := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left B
  have hg : HasSum g (angularTailRatio^18 *
      ((A+18*B)/(1-angularTailRatio)+B*angularTailRatio/(1-angularTailRatio)^2)) := by
    convert (hg₁.add hg₂).mul_left (angularTailRatio^18) using 1
    · ext n
      simp only [g, Nat.cast_add, Nat.cast_ofNat, pow_add]
      ring
    · simp only [div_eq_mul_inv]
      ring
  have hgn (n : ℕ) : 0 ≤ g n := by dsimp only [g]; positivity
  calc
    _ = ∑' l : S, ENNReal.ofReal ((A+B*(l.val : ℕ))*angularTailRatio^l.val) := by
      rw [tsum_subtype S (fun l : ℕ => ENNReal.ofReal ((A+B*(l : ℝ))*angularTailRatio^l))]
      apply tsum_congr
      intro l
      by_cases hl : 18 ≤ l <;> simp [S, hl]
    _ = ∑' n, ENNReal.ofReal (g n) := (e.tsum_eq _).symm
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg hgn hg.summable, hg.tsum_eq]

private theorem integrated_angularTail_le {h : ModeIndex → ℝ → ℝ} {m : ℕ → ℝ}
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hi : ∀ i : ModeIndex, 18 ≤ i.degree →
      (∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal
        ((if z ≤ (i.degree : ℝ)/12 then h i z else 0)/(2*Real.pi))) ≤ ENNReal.ofReal (m i.degree))
    (hm : ∀ l : ℕ, 18 ≤ l →
      (2*(l : ℝ)+1)*m l ≤ (A+B*(l : ℝ))*angularTailRatio^l) :
    integrated (fun i z => if 18 ≤ i.degree ∧ z ≤ (i.degree : ℝ)/12 then h i z else 0) ≤
      ENNReal.ofReal (3 * (angularTailRatio^18 *
        ((A+18*B)/(1-angularTailRatio)+B*angularTailRatio/(1-angularTailRatio)^2))) := by
  let M : ℕ → ℝ≥0∞ := fun l =>
    if 18 ≤ l then ENNReal.ofReal ((A+B*(l : ℝ))*angularTailRatio^l) else 0
  have hmode : integrated (fun i z => if 18 ≤ i.degree ∧ z ≤ (i.degree : ℝ)/12 then h i z else 0) ≤
      ∑' i : ModeIndex, if 18 ≤ i.degree then ENNReal.ofReal (m i.degree) else 0 := by
    unfold integrated
    refine ENNReal.tsum_le_tsum fun i => ?_
    by_cases hd : 18 ≤ i.degree
    · simpa only [hd, true_and, ite_true] using hi i hd
    · simp only [hd, false_and, ite_false, zero_div, ENNReal.ofReal_zero, lintegral_zero, zero_le]
  have hsingle (s : Species) :
      (∑' n : ℕ, (↑(2*(n+start s)+1) : ℝ≥0∞) *
        (if 18 ≤ n+start s then ENNReal.ofReal (m (n+start s)) else 0)) ≤ ∑' l, M l := by
    have hinj : (fun n : ℕ => n+start s).Injective := fun _ _ hh => Nat.add_right_cancel hh
    refine (ENNReal.tsum_le_tsum fun n => ?_).trans
      (ENNReal.tsum_comp_le_tsum_of_injective hinj M)
    let l := n+start s
    change (↑(2*l+1) : ℝ≥0∞)*(if 18 ≤ l then ENNReal.ofReal (m l) else 0) ≤ M l
    by_cases hl : 18 ≤ l
    · rw [ite_eq_left hl, show M l = _ from ite_eq_left hl, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      push_cast
      exact ENNReal.ofReal_le_ofReal (hm l hl)
    · simp [M, hl]
  have hM : (∑' l, M l) = ENNReal.ofReal (angularTailRatio^18 *
      ((A+18*B)/(1-angularTailRatio)+B*angularTailRatio/(1-angularTailRatio)^2)) :=
    angularTail_degree_sum hA hB
  refine hmode.trans ?_
  rw [tsum_multiplicities (fun _ l => if 18 ≤ l then ENNReal.ofReal (m l) else 0), tsum_species]
  calc
    _ ≤ (∑' l, M l) + (∑' l, M l) + (∑' l, M l) :=
      add_le_add (add_le_add (hsingle .scalar) (hsingle .odd)) (hsingle .polar)
    _ = _ := by rw [hM, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_cast; ring

private def angularTailPowerConstant : ℝ := 3*3210/(157/25)*(8/25^4)/18

private def angularTailEntropyConstant : ℝ :=
  (37/18)*3210/(157/25)*((8/5)*(3/25^3)+(8/25^3)/18)

private def angularTailEntropyLinear : ℝ := (37/18)*(101/100)/(157/25)*(1/25)

/-- Normalized power summed over all three species for `18 ≤ l` and `0 < z ≤ l/12`. -/
theorem integrated_angular_tail_power_lt (F : Barrier) :
    integrated (fun i z => if 18 ≤ i.degree ∧ z ≤ (i.degree : ℝ)/12
      then z * occupation F i z else 0) < ENNReal.ofReal (72 / 10^16) := by
  refine (integrated_angularTail_le (A := angularTailPowerConstant) (B := 0)
    (m := fun l => (angularTailTransmissionBound l/(157/25))*(8/25^4))
    (by norm_num [angularTailPowerConstant]) le_rfl (angularTail_power_mode F) ?_).trans_lt ?_
  · intro l hl
    have hL : 18 ≤ (l : ℝ) := by exact_mod_cast hl
    have hL₀ : 0 < (l : ℝ) := by linarith
    have hM := angularTailTransmissionBound_nonneg l
    have hρ := angularTailRatio_bounds.1.le
    calc
      _ ≤ (3*(l : ℝ))*((angularTailTransmissionBound l/(157/25))*(8/25^4)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (3*3210/(157/25)*(8/25^4))*((1/(l : ℝ))*angularTailRatio^l) := by
        unfold angularTailTransmissionBound
        field_simp
      _ ≤ (3*3210/(157/25)*(8/25^4))*((1/18)*angularTailRatio^l) := by
        gcongr
      _ = _ := by unfold angularTailPowerConstant; ring
  · apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    norm_num [angularTailPowerConstant, angularTailRatio]

/-- Normalized entropy summed over all three species for `18 ≤ l` and `0 < z ≤ l/12`. -/
theorem integrated_angular_tail_entropy_lt (F : Barrier) :
    integrated (fun i z => if 18 ≤ i.degree ∧ z ≤ (i.degree : ℝ)/12
      then boson (occupation F i z) else 0) < ENNReal.ofReal (35 / 10^13) := by
  refine (integrated_angularTail_le (A := angularTailEntropyConstant)
    (m := fun l => (angularTailTransmissionBound l/(157/25))*
      ((8/5*(l : ℝ))*(3/25^3) + 8/25^3) +
      ((101/100)*angularTailRatio^l/(157/25))*(1/25))
    (B := angularTailEntropyLinear) (by norm_num [angularTailEntropyConstant])
    (by norm_num [angularTailEntropyLinear]) (angularTail_entropy_mode F) ?_).trans_lt ?_
  · intro l hl
    have hL : 18 ≤ (l : ℝ) := by exact_mod_cast hl
    have hL₀ : 0 < (l : ℝ) := by linarith
    have hM := angularTailTransmissionBound_nonneg l
    have hρ := angularTailRatio_bounds.1.le
    calc
      _ ≤ ((37/18)*(l : ℝ))*((angularTailTransmissionBound l/(157/25))*
          ((8/5*(l : ℝ))*(3/25^3) + 8/25^3) +
          ((101/100)*angularTailRatio^l/(157/25))*(1/25)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((37/18)*3210/(157/25)*((8/5)*(3/25^3)+(8/25^3)/(l : ℝ)) +
          angularTailEntropyLinear*(l : ℝ))*angularTailRatio^l := by
        unfold angularTailTransmissionBound angularTailEntropyLinear
        field_simp
      _ ≤ ((37/18)*3210/(157/25)*((8/5)*(3/25^3)+(8/25^3)/18) +
          angularTailEntropyLinear*(l : ℝ))*angularTailRatio^l := by
        gcongr
      _ = _ := rfl
  · apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    norm_num [angularTailEntropyConstant, angularTailEntropyLinear, angularTailRatio]

end QG.Scalar.Barriers
