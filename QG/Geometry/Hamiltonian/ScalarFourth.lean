import QG.Geometry.Hamiltonian.Vertices

/-! Pure scalar configurations and scalar momentum densities have
different quartic signs. Both use the Lebesgue Newton kernel. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

variable {c : Constants}

private theorem scalar_fourth (C : Chart c) {z : Label}
    (hq : z.1.1 = 0) (hp : z.2.1 = 0) (hv : ∀ i x, z.2.2 x * partialD z.1.2 i x = 0)
    {a : Function3} {r : ℝ} (hs : quadraticSource z = fun x => (1/8) * a x)
    (ht : vertexT z = fun x => (r/8) * a x) :
    rayCoeff 4 (fun t : ℝ => C.energy (t • z)) =
      (r * c.kappa^2 / 64) * ∫ x, a x * newton a x := by
  have hY : (rayPot C z 2).Y = 0 := by
    apply longitudinal_kernel (rayPot_end C z 2).vector
    intro i x
    simp only [vector_vertex, quadraticVector, hv, hp, Submodule.coe_zero, Pi.zero_apply,
      FunLike.coe_zero, mul_zero, Finset.sum_const_zero, zero_div, sub_zero]
  have hw (x : Space3) : vertexW C z x = 0 := by
    ext i j
    simp [vertexW, longitudinalAt, longitudinal, hY, divergence, partialD_zero]
  have hq' (x : Space3) : tensorAt z.1.1 x = 0 := by rw [hq]; rfl
  have he (x : Space3) : quarticDensity C z x = r / 64 * (a x * newton a x) := by
    rw [quarticDensity, exchangeDensity, contactDensity]
    simp only [hq', hw, (newton_vertex C z x).2, hs, ht, newton_scale, zero_mul, mul_zero,
      Matrix.trace_zero, zero_pow (by decide : 2 ≠ 0), gradPair, Matrix.zero_apply,
      Finset.sum_const_zero]
    rw [hq, curvCoeff_zero]
    simp only [Pi.zero_apply]
    ring
  rw [(quartic_vertex C z).2, funext he, integral_const_mul]
  ring

theorem momentum_fourth (C : Chart c) (πs : Test) :
    let a := fun x => πs x ^ 2
    let z : Label := ((0, 0), (0, πs))
    rayCoeff 4 (fun t : ℝ => C.energy (t • z)) =
      (-7 * c.kappa^2 / 64) * ∫ x, a x * newton a x := by
  intro a z
  have hs : quadraticSource z = fun x => (1/8) * a x := by
    funext x
    simp [quadraticSource, z, tensorSquare, gradientSquare, curvCoeff_zero, partialD_zero, a]
    ring
  apply scalar_fourth C rfl rfl _ hs
  · funext x
    rw [vertexT, hs]
    simp [z, lapPair, a]
    ring
  · simp [z, partialD_zero]

theorem configuration_fourth (C : Chart c) (f : Test) :
    let a := gradientSquare f
    let z : Label := ((0, f), (0, 0))
    rayCoeff 4 (fun t : ℝ => C.energy (t • z)) =
      (c.kappa^2 / 64) * ∫ x, a x * newton a x := by
  intro a z
  have hs : quadraticSource z = fun x => (1/8) * a x := by
    funext x
    simp [quadraticSource, z, tensorSquare, curvCoeff_zero, a]
    ring
  rw [← one_mul (c.kappa^2)]
  apply scalar_fourth C rfl rfl _ hs
  · funext x
    rw [vertexT, hs]
    simp [z, lapPair]
  · simp [z]

theorem newton_pair_positive (C : Chart c) {z : Label} (h : quadraticSource z ≠ 0) :
    0 < ∫ x, vertexU C z x * quadraticSource z x := by
  let u := (rayPot C z 2).u
  have hu : EndField u := (rayPot_end C z 2).scalar
  obtain ⟨hi, _, he⟩ := scalar_vertex_dirichlet C z
  have hn : 0 ≤ gradientSquare u := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : Continuous (gradientSquare u) :=
    continuous_finsetSum _ fun i _ => (hu.deriv i).continuous.pow 2
  have hp : 0 < ∫ x, gradientSquare u x := by
    refine (integral_nonneg hn).lt_of_ne fun hz => ?_
    have hg : gradientSquare u = 0 := Measure.eq_of_ae_eq
      ((integral_eq_zero_iff_of_nonneg hn hi).mp hz.symm) hc continuous_zero
    have hzero := hu.zero_of_gradient (fun x => congrFun hg x)
    have hu' : vertexU C z = 0 := by
      funext x
      change u x / c.kappa^2 = 0
      rw [hzero, Pi.zero_apply, zero_div]
    apply h
    funext x
    rw [← scalar_vertex C z, hu']
    simp [grad2, partialD_zero]
  rw [he] at hp
  exact pos_of_mul_pos_right hp (by positivity)

private theorem pure_pair_positive (C : Chart c) {z : Label} {a : Function3} (hz : z ≠ 0)
    (hq : z.1.1 = 0) (hs : quadraticSource z = fun x => (1/8) * a x) :
    0 < ∫ x, a x * newton a x := by
  have hh : quadraticSource z ≠ 0 := by
    intro h
    apply hz
    rw [← freeEnergy_eq_zero_iff]
    have hd : freeDensity z = 0 := by
      funext x
      have he := congrFun h x
      simp only [quadraticSource, hq, curvCoeff_zero, Pi.zero_apply] at he
      simp only [freeDensity, hq, tensorGradient, Submodule.coe_zero, Pi.zero_apply,
        FunLike.coe_zero, gradientSquare, partialD_zero, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero, zero_add]
      unfold gradientSquare at he
      linarith
    simp [freeEnergy, hd]
  have hp := newton_pair_positive C hh
  have he : (fun x => vertexU C z x * quadraticSource z x) =
      fun x => (1 / 64) * (a x * newton a x) := by
    funext x
    rw [(newton_vertex C z x).2, hs, newton_scale]
    ring
  rw [he, integral_const_mul] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

/-- Strict signs whenever the scalar test is nonzero. -/
theorem scalar_fourth_signs (C : Chart c) {f : Test} (hf : f ≠ 0) :
    rayCoeff 4 (fun t : ℝ => C.energy (t • ((0, 0), (0, f)))) < 0 ∧
    0 < rayCoeff 4 (fun t : ℝ => C.energy (t • ((0, f), (0, 0)))) := by
  have hk := kappa_pos c
  constructor
  · rw [momentum_fourth C f]
    have hb : -7 * c.kappa^2 / 64 < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hk)) (by norm_num)
    apply mul_neg_of_neg_of_pos hb
    apply pure_pair_positive C (z := ((0, 0), (0, f))) (by simpa using hf) rfl
    funext x
    simp [quadraticSource, tensorSquare, gradientSquare, curvCoeff_zero, partialD_zero]
    ring
  · rw [configuration_fourth C f]
    apply mul_pos (by positivity)
    apply pure_pair_positive C (z := ((0, f), (0, 0))) (by simpa using hf) rfl
    funext x
    simp [quadraticSource, tensorSquare, curvCoeff_zero]
    ring

end QG.Geometry
