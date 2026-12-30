import QG.Scalar.Geometry.Radial.Evolution.RadialLongitudinalGradient
import QG.Scalar.Geometry.Radial.Mesh.RadialMomentum
import QG.Scalar.Geometry.Radial.Evolution.RadialHamiltonian

/-! Rigidity of the vacuum constraints in conformal Dirichlet coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical
open QG.ScalarModel.BH (units)

private theorem eq_limit_of_partialD_eq_zero {f : Function3} (hf : ContDiff ℝ 1 f)
    (h : ∀ i, partialD f i = 0) {b : ℝ} (hl : Tendsto f (Bornology.cobounded Space3) (𝓝 b)) :
    f = fun _ => b := by
  have hf' (x : Space3) : fderiv ℝ f x = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun Axis ℝ).toBasis.ext
    intro i
    have he : EuclideanSpace.basisFun Axis ℝ i = axis i := by
      ext j
      simp [axis, EuclideanSpace.basisFun_apply]
    change (fderiv ℝ f x) (EuclideanSpace.basisFun Axis ℝ i) = 0
    rw [he]
    exact congrFun (h i) x
  have he : f = fun _ => f 0 := funext fun x =>
    is_const_of_fderiv_eq_zero (hf.differentiable one_ne_zero) hf' x 0
  have hlim : Tendsto f (Bornology.cobounded Space3) (𝓝 (f 0)) := he ▸ tendsto_const_nhds
  exact funext fun x => (congrFun he x).trans (tendsto_nhds_unique hlim hl)

/-- A harmonic conformal factor with homogeneous Dirichlet data and
unit end equals one. The gradient is tested in spatial Lebesgue L². -/
theorem conformal_factor_eq_one_of_grad2_zero {u : Function3}
    (hs : ContDiff ℝ 2 u) (he : Tendsto u (Bornology.cobounded Space3) (𝓝 1))
    (hu : MemLp (u - 1) 6 volume) (hD : ∀ i, MemLp (partialD u i) 2 volume)
    (hΔ : grad2 u = 0) : u = 1 := by
  let J : Vector3 := fun i x => (u x - 1) * partialD u i x
  let F : Function3 := fun x => ∑ i, partialD u i x ^ 2
  have h₁ := hs.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have hJ : Current J := fun i => (h₁.sub contDiff_const).mul (partialD_smooth hs i)
  have hdiv : divergence J = F := by
    funext x
    have hd (i : Axis) : partialD (J i) i x =
        partialD u i x * partialD u i x + (u x - 1) * partialD (partialD u i) i x := by
      have hg := (partialD_smooth (m := 1) hs i).differentiable one_ne_zero x
      have hb := h₁.differentiable one_ne_zero x
      have hz : partialD (fun z => u z - 1) i x = partialD u i x := by rw [partialD, partialD, fderiv_sub_const]
      rw [show J i = (fun z => (u z - 1) * partialD u i z) from rfl,
        partialD_mul (hb.sub_const 1) hg, hz]
      ring
    simp only [divergence, hd, F, Finset.sum_add_distrib, ← Finset.mul_sum, pow_two]
    rw [show (∑ i, partialD (partialD u i) i x) = grad2 u x from rfl, hΔ, Pi.zero_apply,
      mul_zero, add_zero]
  have hF : Integrable F := integrable_finsetSum _ fun i _ =>
    (memLp_two_iff_integrable_sq (hD i).aestronglyMeasurable).1 (hD i)
  have hz := Energy.divergence_zero_mul_memLp hu hD hJ (hdiv.symm ▸ hF)
  change (∫ x, divergence J x) = 0 at hz
  rw [hdiv] at hz
  have hn (x : Space3) : 0 ≤ F x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc : Continuous F := continuous_finsetSum _ fun i _ => (partialD_continuous h₁ i).pow 2
  have hz' : F = 0 := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg hn hF).1 hz) hc continuous_const
  apply eq_limit_of_partialD_eq_zero h₁ _ he
  intro i
  funext x
  have hle := Finset.single_le_sum (f := fun j : Axis => partialD u j x ^ 2)
    (fun j _ => sq_nonneg (partialD u j x)) (Finset.mem_univ i)
  change partialD u i x ^ 2 ≤ F x at hle
  rw [hz', Pi.zero_apply] at hle
  change partialD u i x = 0
  nlinarith only [hle]

/-- If a decaying homogeneous Dirichlet vector potential has zero
trace-free longitudinal tensor, the potential vanishes. -/
theorem physical_longitudinal_potential_eq_zero {V : Vector3}
    (hs : ∀ i (n : ℕ), ContDiff ℝ n (V i)) (he : ∀ i, Tendsto (V i) (Bornology.cobounded Space3) (𝓝 0))
    (h₆ : ∀ i, MemLp (V i) 6 volume) (h₂ : ∀ i j, MemLp (partialD (V i) j) 2 volume)
    (hV : ∀ x, radialLongitudinal V x = 0) : V = 0 := by
  have hgrad := physical_longitudinal_gradient_sq_le V hs h₆ h₂
  have hzero : (fun (_ : Space3) => (0 : ℝ)) = 0 := rfl
  simp only [hV, Matrix.zero_apply, hzero, lpNorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero] at hgrad
  rw [Finset.sum_comm] at hgrad
  funext i
  apply eq_limit_of_partialD_eq_zero (hs i 1) _ (he i)
  intro j
  let F (k l : Axis) := lpNorm (partialD (V k) l) 2 volume ^ 2
  have hle₁ := Finset.single_le_sum (f := fun k : Axis => ∑ l : Axis, F k l)
    (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i)
  have hle₂ := Finset.single_le_sum (f := F i) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  have hle : lpNorm (partialD (V i) j) 2 volume ^ 2 ≤ 0 := hle₂.trans (hle₁.trans hgrad)
  have hz : lpNorm (partialD (V i) j) 2 volume = 0 := by nlinarith only [hle]
  have hLp := h₂ i j
  rw [← toReal_eLpNorm, ENNReal.toReal_eq_zero_iff] at hz
  exact Measure.eq_of_ae_eq ((eLpNorm_eq_zero_iff (by norm_num : (2 : ENNReal) ≠ 0)).1
    (hz.resolve_right hLp.eLpNorm_ne_top)) (partialD_continuous (hs i 1) j) continuous_const

/-- No smooth stationary vacuum slice has a nonflat conformal field
or a nonzero longitudinal potential. This holds without a smallness
condition or a rotational symmetry hypothesis. -/
theorem stationary_vacuum_primal_eq_zero {a : Aux} (h : Energy.Stationary units 0 0 a) :
    a.1 = 0 := by
  have hsc : ScalarOnly (0 : Amp) := .of_forall fun _ _ _ => rfl
  have hy : SmoothEnergy (0 : Amp) := x_zero
  have hp₀ (x : Space3) : 0 < 1 + a.1.1 x := by
    have ht := (h.margins x).1.2 (x := Finsupp.single (0 : Axis) (1 : ℝ)) (by simp)
    simpa [spatialMetric, position, inverseReal, realMate, kr] using ht
  let u : Function3 := fun x => (1 + a.1.1 x) ^ ((4 : ℝ)⁻¹)
  have hnon (x : Space3) : 0 ≤ u x := Real.rpow_nonneg (hp₀ x).le _
  have hu (x : Space3) : a.1.1 x = u x ^ 4 - 1 := by
    have hn : u x ^ 4 = 1 + a.1.1 x := by
      rw [← Real.rpow_natCast, show (↑(4 : ℕ) : ℝ) = 4 by norm_num]
      simp only [u, ← Real.rpow_mul (hp₀ x).le, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0),
        Real.rpow_one]
    linarith
  obtain ⟨_, hp, _, he⟩ := conformal_stationary_geometry h hsc hu hnon
  obtain ⟨hm, _, hs, hD, _, hA⟩ := Energy.radial_fields h hsc hu hnon he
  have hφ : position (0 : Amp) sc = 0 := by
    funext x
    simp [position, inverseReal, realMate]
  have hπ : velocity (0 : Amp) sc = 0 := by
    funext x
    simp [velocity, inverseReal, realMate]
  let P (x : Space3) := u x ^ 4 • radialLongitudinal a.1.2 x
  have hP (i j : Axis) : momentumVector (spatialMetric units 0 a)
      (spatialMomentum units 0 a) i j = fun x => P x i j := by
    rw [hm, scalar_momentum_longitudinal units hsc]
    funext x
    change (((u x)^4 • (1 : Mat3)) * radialLongitudinal a.1.2 x) i j = _
    rw [Matrix.smul_mul, Matrix.one_mul]
  have hYP (i : Axis) : a.1.2 i ∈ auxFields a := auxiliarySlot_mem a (false, some i)
  have hr (i : Axis) := h.regular _ (hYP i)
  have hY₆ (i : Axis) := h.dirichlet _ (hYP i)
  have hPₛ (i j : Axis) : ContDiff ℝ 1 (fun x => P x i j) := by
    rw [← hP i j, ← Energy.metric_data, ← Energy.momentum_data]
    exact (hA i).1 j
  have hP₂ (i j : Axis) : MemLp (fun x => P x i j) 2 volume := by
    rw [← hP i j, ← Energy.metric_data, ← Energy.momentum_data]
    exact (hA i).2 j
  have hdiv (i : Axis) (x : Space3) :
      (∑ j, partialD (fun z => P z i j) j x) = 0 := by
    have ht := conformal_shift_equation h hy hsc hu hnon i x
    rw [scalar_momentum_longitudinal units hsc, hπ] at ht
    simpa [P] using ht
  have hz := longitudinal_zero_of_divergence_zero hp (fun i => (hr i).1 2) hY₆
    (fun i => (hr i).2.2) hPₛ hP₂ hdiv
  have hY := physical_longitudinal_potential_eq_zero (fun i => (hr i).1) (fun i => (hr i).2.1)
    hY₆ (fun i => (hr i).2.2) hz
  have hU : MemLp (u - 1) 6 volume := by
    apply (h.dirichlet _ (auxiliarySlot_mem a (false, none))).norm.mono'
      ((hs.continuous.sub continuous_const).aestronglyMeasurable)
    filter_upwards with x
    change ‖u x - 1‖ ≤ ‖a.1.1 x‖
    rw [hu x, Real.norm_eq_abs, Real.norm_eq_abs, ← show (u x - 1) *
      (u x ^ 3 + u x ^ 2 + u x + 1) = u x ^ 4 - 1 by ring, abs_mul]
    have hb : 1 ≤ |u x ^ 3 + u x ^ 2 + u x + 1| :=
      (le_add_of_nonneg_left (add_nonneg (add_nonneg (pow_nonneg (hnon x) _) (sq_nonneg _))
        (hnon x))).trans (le_abs_self _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (abs_nonneg (u x - 1))
  have hΔ : grad2 u = 0 := by
    funext x
    have hh := conformal_lapse_equation h hy hsc hu hnon x
    rw [hπ, hφ, scalar_momentum_longitudinal units hsc, hz x] at hh
    have hh' : -grad2 u x = 0 := by simpa [dot3, partialD_zero] using hh
    exact neg_eq_zero.mp hh'
  have hval := conformal_factor_eq_one_of_grad2_zero hs he hU hD hΔ
  exact Prod.ext (funext fun x => by simp [hu x, hval]) hY

end QG.Scalar.Geometry
