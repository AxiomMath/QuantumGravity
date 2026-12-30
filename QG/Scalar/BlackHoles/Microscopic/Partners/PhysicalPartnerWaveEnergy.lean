import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerOpticalJets
import QG.Scalar.BlackHoles.Barriers.Apertures.EvanescentEnergy
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Volterra

/-! The energy bound of the exact untapered scalar wave on the full
tortoise line, uniform in the physical high-frequency window. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Scalar.Barriers
open scoped ContDiff Topology

namespace QG.Scalar.Microscopic

/-- A lower bound on the optical speed and a Lebesgue L¹ bound on its
derivative control the exact left-incident wave uniformly over the line. -/
theorem wave_norm_le_exp_of_optical {V a : ℝ → ℝ} {χ : Wave} {z K : ℝ}
    (hz : 0 < z) (hχ : ContDiff ℝ 2 χ) (hV : Differentiable ℝ V)
    (hEq : ∀ u, -iteratedDeriv 2 χ u + V u * χ u = (z : ℂ)^2 * χ u)
    (hin : asymptote χ z atBot 1 0) (ha : ContDiff ℝ ∞ a)
    (ha₀ : ∀ u, 1 / 2 ≤ a u) (hVeq : ∀ u, z ^ 2 - V u = z ^ 2 * a u ^ 2)
    (hleft : Tendsto a atBot (𝓝 1)) (hi : Integrable (deriv a))
    (hK : (∫ u, ‖deriv a u‖) ≤ K) :
    ∀ u, ‖χ u‖ ≤ 2 * Real.sqrt (2 * Real.exp (4 * K)) := by
  let E := tailEnergy V χ z
  let m (u : ℝ) := 4 * ‖deriv a u‖
  let P (u : ℝ) := ∫ t in Iic u, m t
  have hmi : Integrable m := hi.norm.const_mul _
  have hmc : Continuous m := (ha.continuous_deriv (by simp)).norm.const_mul _
  have hm₀ (u : ℝ) : 0 ≤ m u := mul_nonneg (by norm_num) (norm_nonneg _)
  have hP' (u : ℝ) : HasDerivAt P (m u) u := primitive_deriv hmi hmc u
  have hbound (u : ℝ) : P u ≤ 4 * K := calc
    P u ≤ ∫ t, m t := setIntegral_le_integral hmi (.of_forall hm₀)
    _ = 4 * ∫ t, ‖deriv a t‖ := integral_const_mul _ _
    _ ≤ 4 * K := mul_le_mul_of_nonneg_left hK (by norm_num)
  have henergy (u : ℝ) : z ^ 2 * a u ^ 2 * ‖χ u‖ ^ 2 ≤ E u := by
    dsimp [E, tailEnergy]
    rw [hVeq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hd (u : ℝ) : HasDerivAt E (2 * deriv a u * (z ^ 2 * a u * ‖χ u‖ ^ 2)) u := by
    have hv := ((hasDerivAt_const u (c := z ^ 2)).sub (hV u).hasDerivAt).deriv
    have he := (((ha.differentiable (by simp) u).hasDerivAt.pow 2).const_mul (z ^ 2)).deriv
    have hr : -(deriv V u) = z ^ 2 * (2 * a u * deriv a u) := by
      change deriv (fun t => z ^ 2 - V t) u = 0 - deriv V u at hv
      change deriv (fun t => z ^ 2 * a t ^ 2) u = _ at he
      rw [funext hVeq, he] at hv
      norm_num at hv
      exact hv.symm
    convert hasDerivAt_tailEnergy hχ hV hEq u using 1
    rw [← neg_mul, hr]
    ring
  have hdupper (u : ℝ) : 2 * deriv a u * (z ^ 2 * a u * ‖χ u‖ ^ 2) ≤ m u * E u := by
    have hau : 0 ≤ a u := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha₀ u)
    have hmult : 0 ≤ z ^ 2 * a u * ‖χ u‖ ^ 2 := by positivity
    calc
      _ ≤ (2 * ‖deriv a u‖) * (z ^ 2 * a u * ‖χ u‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using le_abs_self (deriv a u))
            (by norm_num)) hmult
      _ ≤ (m u * a u) * (z ^ 2 * a u * ‖χ u‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hmult
        change 2 * ‖deriv a u‖ ≤ 4 * ‖deriv a u‖ * a u
        nlinarith only [mul_nonneg (norm_nonneg (deriv a u)) (sub_nonneg.mpr (ha₀ u))]
      _ = m u * (z ^ 2 * a u ^ 2 * ‖χ u‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (henergy u) (hm₀ u)
  let G (u : ℝ) := Real.exp (-P u) * E u
  have hG (u : ℝ) : HasDerivAt G
      (Real.exp (-P u) *
        (2 * deriv a u * (z ^ 2 * a u * ‖χ u‖ ^ 2) - m u * E u)) u := by
    have hexp : HasDerivAt (fun t => Real.exp (-P t)) (Real.exp (-P u) * -m u) u := by
      simpa only [Pi.neg_apply] using (hP' u).neg.exp
    convert hexp.mul (hd u) using 1
    ring
  have hmono : Antitone G := antitone_of_deriv_nonpos
    (fun u => (hG u).differentiableAt) (fun u => by
      rw [(hG u).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hdupper u)))
  have heV (u : ℝ) : V u = z ^ 2 - z ^ 2 * a u ^ 2 := by linarith only [hVeq u]
  have hVleft : Tendsto V atBot (𝓝 0) := by
    rw [funext heV]
    convert ((hleft.pow 2).const_mul (z ^ 2)).const_sub (z ^ 2) using 1
    simp
  have hEleft : Tendsto E atBot (𝓝 (2 * z ^ 2)) := by
    simpa [E] using tendsto_tailEnergy (hχ.differentiable (by decide)) hVleft hin
  have hPleft : Tendsto P atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id
  have hGleft : Tendsto G atBot (𝓝 (2 * z ^ 2)) := by
    have hPexp := (Real.continuous_exp.tendsto (-(0 : ℝ))).comp hPleft.neg
    simpa only [G, Function.comp_def, neg_zero, Real.exp_zero, one_mul] using hPexp.mul hEleft
  intro u
  have hGle : G u ≤ 2 * z ^ 2 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hGleft ((eventually_le_atBot u).mono fun t ht => hmono ht)
  have hEnorm : E u ≤ (2 * z ^ 2) * Real.exp (4 * K) := calc
    E u = G u * Real.exp (P u) := by
      dsimp [G]
      rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ (2 * z ^ 2) * Real.exp (P u) := mul_le_mul_of_nonneg_right hGle (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hbound u)) (by positivity)
  have hdiv := (mul_le_mul_iff_of_pos_left (by positivity : 0 < z ^ 2)).mp
    (by convert (henergy u).trans hEnorm using 1 <;> ring :
      z ^ 2 * (a u ^ 2 * ‖χ u‖ ^ 2) ≤ z ^ 2 * (2 * Real.exp (4 * K)))
  have ha2 : (1 / 2 : ℝ) ^ 2 ≤ a u ^ 2 := pow_le_pow_left₀ (by norm_num) (ha₀ u) _
  have hs : ‖χ u‖ ^ 2 ≤ (2 * Real.sqrt (2 * Real.exp (4 * K))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [hdiv, mul_le_mul_of_nonneg_right ha2 (sq_nonneg ‖χ u‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs

/-- The original scalar Jost equation is the exact potential equation in
the full tortoise coordinate. -/
theorem scalarJost_optical_equation {l : ℕ} {z : ℝ} (f : Jost .scalar l z) (u : ℝ) :
    -iteratedDeriv 2 f.χ u + radialPotential (centrifugal l) 2 u * f.χ u = (z : ℂ) ^ 2 * f.χ u := by
  simpa only [← radialPotential_eq (s := .scalar) (by decide) l, radialCorrection, ↓reduceIte,
    tortoise_radius] using f.equation.2 (radius u) (radius_gt u)

/-- The exact normalized scalar Jost wave is uniformly bounded over the
full tortoise line on the growing angular and frequency window. -/
theorem physicalPartnerJost_uniform :
    ∃ M > (0 : ℝ), ∀ C > (1 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ l ≤ 4 * ⌈r j ^ (9 / 8 : ℝ)⌉₊,
        ∀ z ∈ Ioc (r j ^ (13 / 10 : ℝ) / C) ((10 / 9 : ℝ) * C * r j ^ (13 / 10 : ℝ)),
          ∀ (f : Jost .scalar l z) (u : ℝ), ‖f.χ u‖ ≤ M := by
  obtain ⟨K, _, hK⟩ := physicalPartnerOpticalJets
  refine ⟨2 * Real.sqrt (2 * Real.exp (4 * K 1)), by positivity, fun C hC => ?_⟩
  filter_upwards [hK C hC] with j hj l hl z hz f u
  have hpos : 0 < z := lt_trans (by have := zero_lt_one.trans hC; unfold r; positivity) hz.1
  obtain ⟨ha₀, ha, _, hopt⟩ := hj l hl z hz
  have hs (t : ℝ) : (physicalPartnerOpticalSpeed l z t) ^ 2 =
      1 - radialPotential (centrifugal l) 2 t / z ^ 2 := by
    unfold physicalPartnerOpticalSpeed at *
    exact Real.sq_sqrt (Real.sqrt_pos.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha₀ t))).le
  have he (t : ℝ) : z ^ 2 - radialPotential (centrifugal l) 2 t =
      z ^ 2 * physicalPartnerOpticalSpeed l z t ^ 2 := by
    rw [hs]
    field_simp
  have hleft : Tendsto (physicalPartnerOpticalSpeed l z) atBot (𝓝 1) := by
    simpa only [iteratedDeriv_zero, ite_true] using ((hopt 0).1.limits).1
  have hd : physicalPartnerOpticalJet 1 (physicalPartnerOpticalSpeed l z) =
      deriv (physicalPartnerOpticalSpeed l z) := by
    funext t
    simp [physicalPartnerOpticalJet]
  have hi : Integrable (deriv (physicalPartnerOpticalSpeed l z)) := hd ▸ (hopt 1).1.integrable
  have hbound : ∫ u, ‖deriv (physicalPartnerOpticalSpeed l z) u‖ ≤ K 1 := hd ▸ (hopt 1).1.integral_norm
  exact wave_norm_le_exp_of_optical hpos f.equation.1
    ((physicalPartnerPotential_smooth l).differentiable (by simp)) (scalarJost_optical_equation f)
    f.inWave ha ha₀ he hleft hi hbound u

end QG.Scalar.Microscopic
