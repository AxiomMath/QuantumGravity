import QG.ScalarModel.Entanglement
import QG.Geometry.Constraints.Parity
import QG.Geometry.Hamiltonian.ScalarFourth
import QG.Geometry.Constraints.Weights

/-! The signed quartic energy contrast of the four certified paths. -/

noncomputable section

open Filter MeasureTheory
open scoped Asymptotics BoundedContinuousFunction Topology

namespace QG.Scalar.Laboratory
open ScalarModel
open QG.Geometry (rayCoeff rayLabel plane_bounds freeEnergy)

variable {c : Constants}

/-- The quadratic and quartic energy terms on a scalar-momentum ray,
with a sixth-order remainder on a two-sided neighborhood of zero. -/
theorem momentum_ray_remainder (C : Chart c) (p : Test) :
    let z := momentumPulse p
    let E := fun r : ℝ => C.energy (r • z)
    (fun r => E r - (r^2 * freeEnergy z + r^4 * rayCoeff 4 E)) =O[𝓝 0] (fun r => r^6) := by
  intro z E
  have hE : AnalyticAt ℝ E 0 := (plane_bounds C (rayLabel z)).energy
  have heven : (fun r => E (r * (-1))) =ᶠ[𝓝 0] E := by
    have hload := QG.Geometry.smallData_plane (rayLabel z) C.radii.1
    filter_upwards [hload] with r hr
    have hrev : QG.Geometry.Parity.reversal.act (r • z) = (r * (-1)) • z := by
      simp [QG.Geometry.Parity.act, z, momentumPulse]
    change C.energy ((r * (-1)) • z) = C.energy (r • z)
    rw [← hrev]
    exact QG.Geometry.Parity.reversal.energy C hr
  have hodd (n : ℕ) (hn : Odd n) : rayCoeff n E = 0 := by
    have h := QG.Geometry.rayCoeff_congr n heven
    rw [QG.Geometry.rayCoeff_reparam n (-1) hE, hn.neg_one_pow, neg_one_mul] at h
    linarith
  have hzero : rayCoeff 0 E = 0 := QG.Geometry.energy_ray_coeff C z (by decide)
  have htwo : rayCoeff 2 E = freeEnergy z := QG.Geometry.energy_ray_coeff C z (by decide)
  have ht (r : ℝ) :
      (FormalMultilinearSeries.ofScalars ℝ (fun n => rayCoeff n E)).partialSum 6 r =
        r^2 * freeEnergy z + r^4 * rayCoeff 4 E := by
    simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
    norm_num [Finset.sum_range_succ, hzero, htwo, hodd 1 (by decide),
      hodd 3 (by decide), hodd 5 (by decide)]
    ring
  have h := hE.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 6
  change (fun r => E (0 + r) -
    (FormalMultilinearSeries.ofScalars ℝ (fun n => rayCoeff n E)).partialSum 6 r)
      =O[𝓝 0] (fun r => ‖r‖^6) at h
  simpa only [zero_add, ht, ← norm_pow, Asymptotics.isBigO_norm_right] using h

private theorem support_add_sq {p q : Test} (h : Disjoint (tsupport p) (tsupport q))
    (y : Space3) : (p + q) y ^ 2 = p y ^ 2 + q y ^ 2 := by
  by_cases hp : p y = 0
  · simp [hp]
  · have hq : q y = 0 := by
      by_contra hn
      exact Set.disjoint_left.mp h (subset_tsupport _ hp) (subset_tsupport _ hn)
    simp [hq]

private theorem integrable_test_sq (p : Test) : Integrable (fun y => p y^2) := by
  rw [← memLp_two_iff_integrable_sq p.continuous.aestronglyMeasurable]
  exact p.memLp 2 volume

private theorem momentum_newton (C : Chart c) (p : Test) :
    (∀ x : Space3, Integrable (fun y => p y^2 / (4 * Real.pi * ‖x - y‖))) ∧
      QG.Geometry.Falls 3 (newton p) := by
  let z := momentumPulse p
  have hs : QG.Geometry.quadraticSource z = fun y => (1 / 8) * p y^2 := by
    funext y
    simp [QG.Geometry.quadraticSource, z, momentumPulse, QG.Geometry.tensorSquare,
      QG.Geometry.gradientSquare, QG.Geometry.curvCoeff_zero, QG.Geometry.partialD_zero]
    ring
  have hs' (x : Space3) :
      (fun y => (8 : ℝ) * (QG.Geometry.quadraticSource z y / (4 * Real.pi * ‖x - y‖))) =
        fun y => p y^2 / (4 * Real.pi * ‖x - y‖) := by
    rw [hs]
    funext y
    ring
  have hn : newton p = fun x => 8 * QG.Geometry.vertexU C z x := by
    funext x
    rw [(QG.Geometry.newton_vertex C z x).2, QG.Geometry.newton, ← integral_const_mul, hs']
    rfl
  refine ⟨fun x => ?_, ?_⟩
  · rw [← hs']
    exact ((QG.Geometry.newton_vertex C z x).1).const_mul _
  · rw [hn]
    exact ((QG.Geometry.rayPot_end C z 2).scalar.field.div_const (c.kappa^2)).scale 8

private theorem integrable_link (C : Chart c) (p q : Test) :
    Integrable (fun y => p y^2 * newton q y) := by
  obtain ⟨F, hF⟩ := (momentum_newton C q).2.rep
  simp_rw [hF]
  have h := QG.Geometry.integrable_bounded (integrable_test_sq p) (QG.Geometry.weightBCF 3 * F)
  simpa only [BoundedContinuousFunction.mul_apply, QG.Geometry.weightBCF,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup] using h

private theorem link_swap (C : Chart c) (p q : Test) : linkEnergy p q = linkEnergy q p := by
  let F (x y : Space3) := p x^2 * (q y^2 / (4 * Real.pi * ‖x - y‖))
  have hmeas : Measurable (Function.uncurry F) := by
    change Measurable (fun z : Space3 × Space3 => p z.1^2 * (q z.2^2 / (4 * Real.pi * ‖z.1 - z.2‖)))
    fun_prop
  have hrow (x : Space3) : (∫ y, F x y) = p x^2 * newton q x := by
    exact integral_const_mul _ _
  have hcol (y : Space3) : (∫ x, F x y) = q y^2 * newton p y := by
    rw [newton, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [F]
    rw [norm_sub_rev x y]
    ring
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Eventually.of_forall fun x => ?_
      change Integrable (fun y => F x y)
      exact ((momentum_newton C q).1 x).const_mul (p x^2)
    · change Integrable (fun x => ∫ y, ‖F x y‖)
      have hnonneg (x y) : 0 ≤ F x y := by dsimp only [F]; positivity
      simp_rw [fun x y => Real.norm_of_nonneg (hnonneg x y), hrow]
      exact integrable_link C p q
  simpa only [hrow, hcol, linkEnergy] using integral_integral_swap hF

private theorem pure_free (p : Test) : freeEnergy (momentumPulse p) = (∫ y, p y^2) / 2 := by
  simp [freeEnergy, QG.Geometry.freeDensity, momentumPulse, QG.Geometry.tensorGradient,
    QG.Geometry.tensorSquare, QG.Geometry.gradientSquare, QG.Geometry.partialD_zero, integral_div]

private theorem free_add (p q : Test) (h : Disjoint (tsupport p) (tsupport q)) :
    freeEnergy (momentumPulse (p + q)) =
      freeEnergy (momentumPulse p) + freeEnergy (momentumPulse q) := by
  simp only [pure_free, support_add_sq h]
  rw [integral_add (integrable_test_sq p) (integrable_test_sq q)]
  ring

private theorem link_add_self (C : Chart c) (p q : Test)
    (h : Disjoint (tsupport p) (tsupport q)) :
    linkEnergy (p + q) (p + q) =
      linkEnergy p p + linkEnergy q q + 2 * linkEnergy p q := by
  have hn (x : Space3) : newton (p + q) x = newton p x + newton q x := by
    simp only [newton, support_add_sq h, add_div]
    exact integral_add ((momentum_newton C p).1 x) ((momentum_newton C q).1 x)
  have he (x : Space3) :
      (p + q) x ^ 2 * newton (p + q) x =
        (p x^2 * newton p x + q x^2 * newton q x) +
          (p x^2 * newton q x + q x^2 * newton p x) := by
    rw [support_add_sq h, hn]
    ring
  change (∫ x, (p + q) x ^ 2 * newton (p + q) x) = _
  simp_rw [he]
  have hpq : Integrable (fun x => p x ^ 2 * newton p x + q x ^ 2 * newton q x) :=
    (integrable_link C p p).fun_add (integrable_link C q q)
  have hqp : Integrable (fun x => p x ^ 2 * newton q x + q x ^ 2 * newton p x) :=
    (integrable_link C p q).fun_add (integrable_link C q p)
  rw [integral_add hpq hqp,
    integral_add (integrable_link C p p) (integrable_link C q q),
    integral_add (integrable_link C p q) (integrable_link C q p)]
  change linkEnergy p p + linkEnergy q q + (linkEnergy p q + linkEnergy q p) = _
  rw [link_swap C q p, ← two_mul]

private def pathPolynomial (c : Constants) (l : Paths.Layout) (i j : Fin 2) (r : ℝ) : ℝ :=
  let p := l.f (false, i)
  let q := l.f (true, j)
  r^2 * (freeEnergy (momentumPulse p) + freeEnergy (momentumPulse q)) -
    (7 * Real.pi * c.G / 2) * r^4 * (linkEnergy p p + linkEnergy q q + 2 * linkEnergy p q)

private theorem path_remainder (x : Realized c) (l : Paths.Layout) (i j : Fin 2) :
    (fun r => Paths.energy x l r (i,j) - pathPolynomial c l i j r) =O[𝓝 0] (fun r => r^6) := by
  let C := x.Q.cutoff.chart
  let p := l.f (false, i)
  let q := l.f (true, j)
  have hsep : Disjoint (tsupport p) (tsupport q) := by
    apply l.separate
    intro h
    cases congrArg Prod.fst h
  have h4 : rayCoeff 4 (fun r : ℝ => C.energy (r • momentumPulse (p + q))) =
      (-7 * c.kappa^2 / 64) * linkEnergy (p + q) (p + q) :=
    QG.Geometry.momentum_fourth C (p + q)
  have h := momentum_ray_remainder C (p + q)
  dsimp only at h
  rw [show (fun r : ℝ => C.energy (r • momentumPulse (p + q)) -
        (r^2 * freeEnergy (momentumPulse (p + q)) +
          r^4 * rayCoeff 4 (fun t : ℝ => C.energy (t • momentumPulse (p + q))))) =
      (fun r => Paths.energy x l r (i,j) - pathPolynomial c l i j r) from ?_] at h
  · exact h
  · funext r
    rw [h4, free_add p q hsep, link_add_self C p q hsep, QG.Geometry.kappa_sq, Constants.gamma]
    change C.energy (r • momentumPulse (p + q)) - _ =
      C.energy (r • momentumPulse (p + q)) - _
    simp only [pathPolynomial, p, q]
    ring

/-- The self-energies cancel in the four-path contrast, leaving the signed Newton
interaction and an order-six remainder for each fixed layout. -/
theorem path_delta_quartic_expansion (x : Realized c) (l : Paths.Layout) :
    big (𝓝[>] 0) (fun r => Paths.delta x l r + 7 * Real.pi * c.G * r^4 * Paths.cross l)
      (fun r => r^6) := by
  have h := (((path_remainder x l 0 0).add (path_remainder x l 1 1)).sub
    (path_remainder x l 0 1)).sub (path_remainder x l 1 0)
  have he :
      (fun r => Paths.delta x l r + 7 * Real.pi * c.G * r^4 * Paths.cross l) =
      (fun r => (Paths.energy x l r (0,0) - pathPolynomial c l 0 0 r) +
          (Paths.energy x l r (1,1) - pathPolynomial c l 1 1 r) -
          (Paths.energy x l r (0,1) - pathPolynomial c l 0 1 r) -
          (Paths.energy x l r (1,0) - pathPolynomial c l 1 0 r)) := by
    funext r
    simp only [Paths.delta, Paths.cross, pathPolynomial]
    ring
  rw [he]
  obtain ⟨B, hB, hb⟩ := Asymptotics.isBigO_iff'.mp (h.mono nhdsWithin_le_nhds)
  exact ⟨B, hB, by simpa only [Real.norm_eq_abs] using hb⟩

end QG.Scalar.Laboratory
