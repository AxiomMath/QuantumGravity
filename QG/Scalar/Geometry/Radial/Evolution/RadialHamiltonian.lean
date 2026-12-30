import QG.Scalar.Geometry.Radial.Evolution.RadialBase
import QG.Canonical.LapseTest

/-! The conformal Hamiltonian constraint derived from the canonical lapse test. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace Matrix
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

private theorem conformal_inv (u : Function3) (x : Space3) (hp : 0 < u x) :
    (Energy.conformalMetric u x)⁻¹ = ((u x)^4)⁻¹ • (1 : Mat3) := by
  apply Matrix.inv_eq_left_inv
  rw [Energy.conformalMetric, smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero 4 hp.ne'),
    mul_one, one_smul]

private theorem conformal_sqrt_det (u : Function3) (x : Space3) (hp : 0 < u x) :
    Real.sqrt (Energy.conformalMetric u x).det = u x ^ 6 := by
  have hd : (Energy.conformalMetric u x).det = ((u x)^6)^2 := by
    rw [Energy.conformalMetric, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    ring
  rw [hd, Real.sqrt_sq (pow_nonneg hp.le 6)]

private theorem conformal_densInv (u : Function3) (x : Space3) (hp : 0 < u x) :
    densInv (Energy.conformalMetric u) x = u x ^ 2 • (1 : Mat3) := by
  rw [densInv, conformal_inv u x hp, conformal_sqrt_det u x hp, smul_smul]
  congr 1
  field_simp [hp.ne']

private theorem conformal_entry {u : Function3} {x : Space3}
    (h : DifferentiableAt ℝ u x) (i a b : Axis) :
    entryD (Energy.conformalMetric u) i a b x = 4 * (u x)^3 * partialD u i x * kr a b := by
  have he : (fun y => Energy.conformalMetric u y a b) = fun y => kr a b * (u y)^4 := by
    funext y
    rw [Energy.conformalMetric, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ← kr, mul_comm]
  have hp : partialD (fun y => (u y)^4) i x = 4 * (u x)^3 * partialD u i x := by
    rw [partialD, (h.hasFDerivAt.pow 4).fderiv]
    norm_num [partialD, smul_eq_mul, nsmul_eq_mul]
  rw [entryD, he, partialD_scale]
  change kr a b * partialD (fun y => (u y)^4) i x = _
  rw [hp]
  ring

private theorem conformal_conn {u : Function3} {x : Space3}
    (hp : 0 < u x) (h : DifferentiableAt ℝ u x) (a i j : Axis) :
    gamma3 (Energy.conformalMetric u) x a i j = (2 / u x) *
      (partialD u i x * kr a j + partialD u j x * kr a i - partialD u a x * kr i j) := by
  unfold gamma3
  change (∑ l, (Energy.conformalMetric u x)⁻¹ a l *
    (entryD (Energy.conformalMetric u) i l j x + entryD (Energy.conformalMetric u) j l i x -
      entryD (Energy.conformalMetric u) l i j x)) / 2 = _
  simp_rw [conformal_inv u x hp, conformal_entry h, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a)]
  field_simp [hp.ne']
  ring

private theorem connBulk_identity (α β : ℝ) (v : Axis → ℝ) :
    connBulk (α • (1 : Mat3))
      (fun a i j => β * (v i * kr a j + v j * kr a i - v a * kr i j)) =
      2 * α * β ^ 2 * ∑ k, v k ^ 2 := by
  norm_num [connBulk, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_three, kr]
  ring

private theorem conformal_connBulk {u : Function3} {x : Space3}
    (hp : 0 < u x) (h : DifferentiableAt ℝ u x) :
    connBulk (densInv (Energy.conformalMetric u) x) (gamma3 (Energy.conformalMetric u) x) =
      8 * ∑ i, partialD u i x ^ 2 := by
  have he := funext fun a => funext fun i => funext fun j => conformal_conn hp h a i j
  rw [he, conformal_densInv u x hp, connBulk_identity]
  field_simp [hp.ne']
  ring

private theorem divergence_conformal_exact {u : Function3}
    (hp : ∀ x, 0 < u x) (h : ContDiff ℝ 2 u) (x : Space3) :
    divergence (Energy.flux (Energy.conformalMetric u)) x =
      -8 * (u x * grad2 u x + ∑ j, partialD u j x ^ 2) := by
  have he (j : Axis) : Energy.flux (Energy.conformalMetric u) j =
      fun z => (-8 : ℝ) * (u z * partialD u j z) := by
    funext z
    rw [Energy.flux_conformal hp h]
    ring
  have hd := h.differentiable (by decide) x
  have hj (j : Axis) := (partialD_smooth (m := 1) h j).differentiable one_ne_zero x
  simp only [divergence, he, partialD_scale, partialD_mul hd (hj _), grad2, pow_two,
    Finset.mul_sum, ← Finset.sum_add_distrib]

private theorem conformal_kinetic {y : Amp} {a : Aux} {u : Function3} (x : Space3)
    (hm : spatialMetric units y a = Energy.conformalMetric u)
    (hp : 0 < u x) (ht : (spatialMomentum units y a x).trace = 0) :
    (Energy.data y).kinetic units (Energy.potentials a) x =
      units.gamma * u x ^ 2 * dot3 (spatialMomentum units y a x) (spatialMomentum units y a x) +
      (velocity y sc x)^2 / (2 * u x ^ 6) +
      u x ^ 2 / 2 * ∑ i, partialD (position y sc) i x ^ 2 := by
  let P := spatialMomentum units y a x
  have hd : dot3 (Energy.conformalMetric u x) P = 0 := by
    rw [dot3_trace, Energy.conformalMetric, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, one_mul, Matrix.trace_smul, ht, smul_zero]
  have hdot : dot3 P (Energy.conformalMetric u x * P * Energy.conformalMetric u x) =
      u x ^ 8 * dot3 P P := by
    rw [Energy.conformalMetric, Matrix.smul_mul, one_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, ← pow_add]
    norm_num
    rw [dot3_trace, Matrix.mul_smul, Matrix.trace_smul, ← dot3_trace]
    rfl
  have hinvSum : (∑ i, ∑ j, (Energy.conformalMetric u x)⁻¹ i j *
      partialD (position y sc) i x * partialD (position y sc) j x) =
      (u x ^ 4)⁻¹ * ∑ i, partialD (position y sc) i x ^ 2 := by
    simp [conformal_inv u x hp, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, ite_mul, Finset.mul_sum, pow_two, mul_assoc]
  unfold Fields.kinetic
  simp only [Energy.metric_data, Energy.momentum_data, hm]
  rw [hd, hdot, conformal_sqrt_det u x hp]
  change units.gamma / u x ^ 6 * (u x ^ 8 * dot3 P P - (0 : ℝ)^2 / 2) +
    (velocity y sc x)^2 / (2 * u x ^ 6) + u x ^ 6 / 2 * (∑ i, ∑ j,
      (Energy.conformalMetric u x)⁻¹ i j * partialD (position y sc) i x *
        partialD (position y sc) j x) = _
  rw [hinvSum]
  field_simp [hp.ne']
  ring

/-- The actual stationary lapse constraint in conformal unit-end coordinates. -/
theorem conformal_lapse_equation {y : Amp} {a : Aux} {u : Function3}
    (h : Energy.Stationary units y 0 a) (hs : SmoothEnergy y) (hy : ScalarOnly y)
    (hu : ∀ x, a.1.1 x = u x ^ 4 - 1) (hn : ∀ x, 0 ≤ u x) (x : Space3) :
    -grad2 u x = Real.pi * (∑ i, partialD (position y sc) i x ^ 2) * u x +
      (Real.pi * velocity y sc x ^ 2 + 32 * Real.pi ^ 2 *
        dot3 (u x ^ 4 • spatialMomentum units y a x) (u x ^ 4 • spatialMomentum units y a x)) *
        u x ^ (-7 : ℤ) := by
  obtain ⟨hm, hp, hsm, he⟩ := conformal_stationary_geometry h hy hu hn
  obtain ⟨_, _, _, _, ⟨hF, _⟩, _⟩ := Energy.radial_fields h hy hu hn he
  have hdiv := Energy.divergence_flux_ae_eq h hF
  have hkin (z : Space3) := conformal_kinetic z hm (hp z) (scalar_momentum_trace units hy a z)
  have hcP (i j : Axis) : Continuous (fun z => spatialMomentum units y a z i j) := by
    have hY (i : Axis) : a.1.2 i ∈ auxFields a := by
      simp only [auxFields, List.mem_append, List.mem_ofFn]
      exact Or.inl (Or.inr ⟨i, rfl⟩)
    have hder (i j : Axis) := partialD_continuous ((h.regular _ (hY i)).1 1) j
    rw [scalar_momentum_longitudinal units hy]
    exact ((hder i j).add (hder j i)).sub (continuous_const.mul
      (continuous_finsetSum _ fun k _ => hder k k))
  have hDφ (i : Axis) := partialD_continuous ((Energy.position_smooth hs sc).of_le (by decide)) i
  have hπ := (Energy.velocity_smooth hs sc).continuous
  have hd : Continuous (fun z => dot3 (spatialMomentum units y a z) (spatialMomentum units y a z)) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hcP i j).mul (hcP i j)
  have hf : Continuous (fun z => (Energy.data y).kinetic units (Energy.potentials a) z) := by
    simp_rw [hkin]
    have hc := (hsm 2).continuous
    exact (((continuous_const.mul (hc.pow 2)).mul hd).add
      ((hπ.pow 2).div (continuous_const.mul (hc.pow 6)) (fun z => mul_ne_zero (by norm_num) (pow_ne_zero _ (hp z).ne')))).add
      (((hc.pow 2).div_const 2).mul
        (continuous_finsetSum _ fun i _ => (hDφ i).pow 2))
  have hb : Continuous (fun z => units.gamma * Energy.bulk units (Energy.data y) (Energy.potentials a) z) := by
    have hb' (z : Space3) : units.gamma * Energy.bulk units (Energy.data y) (Energy.potentials a) z =
        units.gamma * (Energy.data y).kinetic units (Energy.potentials a) z -
          8 * ∑ i, partialD u i z ^ 2 := by
      simp only [Energy.bulk, Energy.metric_data, hm]
      rw [conformal_connBulk (hp z) ((hsm 1).differentiable one_ne_zero z),
        mul_sub, mul_div_cancel₀ _ (gamma_pos units).ne']
    simp_rw [hb']
    exact (continuous_const.mul hf).sub (continuous_const.mul
      (continuous_finsetSum _ fun i _ => (partialD_continuous (hsm 1) i).pow 2))
  have hD : Continuous (divergence (Energy.flux (spatialMetric units y a))) :=
    continuous_finsetSum _ fun i _ => partialD_continuous (hF i) i
  have hx := congrFun (Measure.eq_of_ae_eq hdiv hD hb) x
  rw [hm, divergence_conformal_exact hp (hsm 2)] at hx
  simp only [Energy.bulk, Energy.metric_data, hm] at hx
  rw [conformal_connBulk (hp x) ((hsm 1).differentiable one_ne_zero x),
    mul_sub, mul_div_cancel₀ _ (gamma_pos units).ne', hkin] at hx
  have hγ : units.gamma = 16 * Real.pi := by simp [Constants.gamma, units]
  rw [hγ] at hx
  have hh : dot3 (u x ^ 4 • spatialMomentum units y a x) (u x ^ 4 • spatialMomentum units y a x) =
      u x ^ 8 * dot3 (spatialMomentum units y a x) (spatialMomentum units y a x) := by
    rw [dot3_trace, Matrix.transpose_smul, smul_mul_smul_comm, Matrix.trace_smul, ← dot3_trace]
    rw [← pow_add]
    rfl
  rw [hh, zpow_neg]
  field_simp [((hp x).ne')]
  field_simp [((hp x).ne')] at hx
  linear_combination (1 / 16 : ℝ) * hx

/-- The canonical bulk integrability and Dirichlet bound give an integrable
ordinary Laplacian of the positive conformal factor. -/
theorem conformal_laplacian_integrable {y : Amp} {a : Aux} {u : Function3}
    (h : Energy.Stationary units y 0 a) (hy : ScalarOnly y)
    (hu : ∀ x, a.1.1 x = u x ^ 4 - 1) (hn : ∀ x, 0 ≤ u x) :
    Integrable (grad2 u) := by
  obtain ⟨hm, hp, hsm, he⟩ := conformal_stationary_geometry h hy hu hn
  obtain ⟨_, _, _, hg, ⟨hF, _⟩, _⟩ := Energy.radial_fields h hy hu hn he
  have hf := (h.defined.1.const_mul units.gamma).congr (Energy.divergence_flux_ae_eq h hF).symm
  have hrel (x : Space3) : divergence (Energy.flux (spatialMetric units y a)) x =
      -8 * (u x * grad2 u x + ∑ j, partialD u j x ^ 2) := by
    rw [hm, divergence_conformal_exact hp (hsm 2)]
  have hgrad : Integrable (fun x => ∑ j, partialD u j x ^ 2) :=
    integrable_finsetSum _ fun j _ => (memLp_two_iff_integrable_sq (hg j).aestronglyMeasurable).mp (hg j)
  have hprod : Integrable (fun x => u x * grad2 u x) := by
    refine ((hf.const_mul (-1 / 8)).sub hgrad).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, hrel]
    ring
  have h₀ : ∀ᶠ x in Bornology.cobounded Space3, 1 / 2 < u x :=
    he.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨R, _, hR⟩ := (atTop_basis_Ioi.cobounded_of_norm.eventually_iff).1 h₀
  have hcompact := isCompact_closedBall (0 : Space3) (max R 0)
  have hnonempty : (Metric.closedBall (0 : Space3) (max R 0)).Nonempty :=
    Metric.nonempty_closedBall.mpr (le_max_right R 0)
  obtain ⟨x₀, _, hx₀⟩ := hcompact.exists_isMinOn hnonempty (hsm 0).continuous.continuousOn
  let l := min (u x₀) (1 / 2)
  have hl : 0 < l := lt_min (hp x₀) (by norm_num)
  have hlow (x : Space3) : l ≤ u x := by
    by_cases hx : ‖x‖ ≤ max R 0
    · exact (min_le_left _ _).trans (hx₀ (by simpa only [Metric.mem_closedBall, dist_zero_right]))
    · exact (min_le_right _ _).trans (hR ((le_max_left R 0).trans_lt (lt_of_not_ge hx))).le
  have hinv : MemLp (fun x => (u x)⁻¹) ⊤ volume := by
    have hc := (hsm 0).continuous.inv₀ fun x => (hp x).ne'
    refine memLp_top_of_bound hc.aestronglyMeasurable l⁻¹ (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hp x).le)]
    exact (inv_le_inv₀ (hp x) hl).2 (hlow x)
  exact (hprod.mul_of_top_left hinv).congr (Eventually.of_forall fun x => by
    change (u x * grad2 u x) * (u x)⁻¹ = grad2 u x
    rw [mul_comm (u x * grad2 u x), ← mul_assoc, inv_mul_cancel₀ (hp x).ne', one_mul])

end QG.Scalar.Geometry
