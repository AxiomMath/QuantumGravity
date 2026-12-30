import QG.Scalar.Laboratory.NewtonInitialRead
import QG.Geometry.Hamiltonian.RayVariation
import QG.Geometry.Hamiltonian.ScalarFourth
import QG.Geometry.Constraints.Parity
import QG.Geometry.Constraints.Weights

/-! Signed chart energy slope on the disjoint scalar momentum plane. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics BoundedContinuousFunction Topology

namespace QG.Scalar.Laboratory
open ScalarModel
open QG.Geometry (rayCoeff rayLabel plane_bounds freeEnergy)

variable {c : Constants}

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


private theorem momentum_square (p q : Test) (hsep : Disjoint (tsupport p) (tsupport q))
    (r s : ℝ) (y : Space3) : (r • p + s • q) y ^ 2 = r^2 * p y^2 + s^2 * q y^2 := by
  have hpq : p y * q y = 0 := by
    rw [mul_eq_zero]
    by_contra! h
    exact Set.disjoint_left.mp hsep (subset_tsupport _ h.1) (subset_tsupport _ h.2)
  simp only [add_apply, smul_apply, smul_eq_mul]
  linear_combination 2 * r * s * hpq

private theorem link_momentum_plane (C : Chart c) (p q : Test)
    (hsep : Disjoint (tsupport p) (tsupport q)) (r s : ℝ) :
    linkEnergy (r • p + s • q) (r • p + s • q) =
      r^4 * linkEnergy p p + s^4 * linkEnergy q q + 2 * r^2 * s^2 * linkEnergy q p := by
  have hN (y : Space3) : newton (r • p + s • q) y = r^2 * newton p y + s^2 * newton q y := by
    simp only [newton, momentum_square p q hsep, add_div, mul_div_assoc]
    rw [integral_add (((momentum_newton C p).1 y).const_mul _) (((momentum_newton C q).1 y).const_mul _),
      integral_const_mul, integral_const_mul]
  let A (a b : Test) (x : Space3) := a x^2 * newton b x
  have he (y : Space3) : (r • p + s • q) y ^ 2 * newton (r • p + s • q) y =
      (r^4 * A p p y + s^4 * A q q y) + (r^2 * s^2 * A p q y + r^2 * s^2 * A q p y) := by
    rw [momentum_square p q hsep, hN]
    dsimp only [A]
    ring
  have hi (a b : Test) (d : ℝ) : Integrable (fun y => d * A a b y) :=
    (integrable_link C a b).const_mul d
  unfold linkEnergy
  simp_rw [he]
  rw [integral_add ((hi p p _).fun_add (hi q q _)) ((hi p q _).fun_add (hi q p _)),
    integral_add (hi p p _) (hi q q _), integral_add (hi p q _) (hi q p _)]
  simp only [integral_const_mul]
  change r^4 * linkEnergy p p + s^4 * linkEnergy q q +
    (r^2 * s^2 * linkEnergy p q + r^2 * s^2 * linkEnergy q p) =
      r^4 * linkEnergy p p + s^4 * linkEnergy q q + 2 * r^2 * s^2 * linkEnergy q p
  rw [link_swap C p q]
  ring

private theorem free_momentum_plane (p q : Test) (hsep : Disjoint (tsupport p) (tsupport q))
    (r s : ℝ) : freeEnergy (momentumPulse (r • p + s • q)) =
      r^2 * freeEnergy (momentumPulse p) + s^2 * freeEnergy (momentumPulse q) := by
  simp only [pure_free, momentum_square p q hsep]
  rw [integral_add ((integrable_test_sq p).const_mul _) ((integrable_test_sq q).const_mul _),
    integral_const_mul, integral_const_mul]
  ring

private def momentumPlane (p q : Test) : ℝ × ℝ →ₗ[ℝ] Label where
  toFun s := momentumPulse (s.1 • p + s.2 • q)
  map_add' a b := by simp [momentumPulse, add_smul]; abel
  map_smul' a b := by simp [momentumPulse, mul_smul, smul_add]

private def exteriorLine : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def chartContrast (C : Chart c) (p q : Test) (y : ℝ × ℝ) : ℝ :=
  C.energy (momentumPlane p q y) - C.energy (momentumPlane p q (exteriorLine y))

private theorem chartContrast_analytic (C : Chart c) (p q : Test) :
    AnalyticAt ℝ (chartContrast C p q) 0 := by
  have h := (plane_bounds C (momentumPlane p q)).energy
  exact h.sub (h.comp_of_eq (exteriorLine.analyticAt _) (map_zero _))

private theorem momentum_odd_rayCoeff (C : Chart c) (p : Test) (n : ℕ) (hn : Odd n) :
    rayCoeff n (fun a : ℝ => C.energy (a • momentumPulse p)) = 0 := by
  let z := momentumPulse p
  let E := fun a : ℝ => C.energy (a • z)
  have hE : AnalyticAt ℝ E 0 := (plane_bounds C (rayLabel z)).energy
  have heven : (fun a => E (a * (-1))) =ᶠ[𝓝 0] E := by
    filter_upwards [QG.Geometry.smallData_plane (rayLabel z) C.radii.1] with a ha
    have he : QG.Geometry.Parity.reversal.act (a • z) = (a * (-1)) • z := by
      simp [QG.Geometry.Parity.act, z, momentumPulse]
    change C.energy ((a * (-1)) • z) = C.energy (a • z)
    rw [← he]
    exact QG.Geometry.Parity.reversal.energy C ha
  have h := QG.Geometry.rayCoeff_congr n heven
  rw [QG.Geometry.rayCoeff_reparam n (-1) hE, hn.neg_one_pow, neg_one_mul] at h
  exact neg_eq_self.mp h

private theorem chartContrast_rayCoeff (C : Chart c) (p q : Test)
    (hsep : Disjoint (tsupport p) (tsupport q)) (u : ℝ × ℝ) (n : ℕ) (hn : n ≤ 5) :
    rayCoeff n (fun a : ℝ => chartContrast C p q (a • u)) =
      if n = 2 then u.1^2 * freeEnergy (momentumPulse p)
      else if n = 4 then
        (-7 * c.kappa^2 / 64) * (u.1^4 * linkEnergy p p + 2 * u.1^2 * u.2^2 * linkEnergy q p)
      else 0 := by
  let v : Test := u.1 • p + u.2 • q
  let w : Test := u.2 • q
  have hE (a : ℝ) : chartContrast C p q (a • u) =
      C.energy (a • momentumPulse v) - C.energy (a • momentumPulse w) := by
    simp only [chartContrast, map_smul]
    simp [v, w, momentumPlane, exteriorLine]
  simp only [hE]
  have ha (z : Label) : AnalyticAt ℝ (fun a : ℝ => C.energy (a • z)) 0 :=
    (plane_bounds C (rayLabel z)).energy
  rw [QG.Geometry.rayCoeff_sub n (ha (momentumPulse v)) (ha (momentumPulse w))]
  have hf : freeEnergy (momentumPulse w) = u.2^2 * freeEnergy (momentumPulse q) := by
    simpa [w] using free_momentum_plane p q hsep 0 u.2
  have hq : linkEnergy w w = u.2^4 * linkEnergy q q := by
    simpa [w] using link_momentum_plane C p q hsep 0 u.2
  interval_cases n
  · simp [QG.Geometry.energy_ray_coeff C _ (by decide : 0 < 3)]
  · simp [momentum_odd_rayCoeff C _ 1 (by decide)]
  · rw [QG.Geometry.energy_ray_coeff C _ (by decide : 2 < 3),
      QG.Geometry.energy_ray_coeff C _ (by decide : 2 < 3), hf, free_momentum_plane p q hsep]
    simp
  · simp [momentum_odd_rayCoeff C _ 3 (by decide)]
  · rw [show rayCoeff 4 (fun a : ℝ => C.energy (a • momentumPulse v)) =
        (-7 * c.kappa^2 / 64) * linkEnergy v v from QG.Geometry.momentum_fourth C v,
      show rayCoeff 4 (fun a : ℝ => C.energy (a • momentumPulse w)) =
        (-7 * c.kappa^2 / 64) * linkEnergy w w from QG.Geometry.momentum_fourth C w,
      hq, link_momentum_plane C p q hsep]
    norm_num
    ring
  · simp [momentum_odd_rayCoeff C _ 5 (by decide)]

private theorem contrast_force_coeff (C : Chart c) (p q : Test)
    (hsep : Disjoint (tsupport p) (tsupport q)) (v : ℝ × ℝ) (n : ℕ) (hn : n < 5) :
    rayCoeff n (QG.Geometry.forceRay (chartContrast C p q) (0,1) v) =
      if n = 3 then 14 * Real.pi * c.G * linkEnergy q p * v.1^2 * v.2 else 0 := by
  let u : ℝ × ℝ := (0,1)
  let α := -7 * c.kappa^2 / 64
  have h := QG.Geometry.rayCoeff_variation (chartContrast_analytic C p q) n u v
  have he (s : ℝ) := chartContrast_rayCoeff C p q hsep (v + s • u) (n + 1) (by omega)
  simp_rw [he] at h
  have hD : HasDerivAt (fun s : ℝ =>
      if n + 1 = 2 then (v + s • u).1^2 * freeEnergy (momentumPulse p)
      else if n + 1 = 4 then α * ((v + s • u).1^4 * linkEnergy p p +
        2 * (v + s • u).1^2 * (v + s • u).2^2 * linkEnergy q p)
      else 0)
      (-(if n = 3 then 14 * Real.pi * c.G * linkEnergy q p * v.1^2 * v.2 else 0)) 0 := by
    interval_cases n
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [u] using hasDerivAt_const (0 : ℝ) (v.1^2 * freeEnergy (momentumPulse p))
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have hl := (hasDerivAt_id' (0 : ℝ)).const_add v.2
      have hd := ((((hl.pow 2).const_mul (2 * v.1^2)).mul_const (linkEnergy q p)).const_add
        (v.1^4 * linkEnergy p p)).const_mul α
      convert hd using 1
      · ext s
        simp [u]
      · norm_num [α, QG.Geometry.kappa_sq, Constants.gamma]
        ring
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  exact neg_injective (h.unique hD)

private theorem contrast_force_remainder (C : Chart c) (p q : Test)
    (hsep : Disjoint (tsupport p) (tsupport q)) (v : ℝ × ℝ) :
    let D := 14 * Real.pi * c.G * linkEnergy q p * v.1^2 * v.2
    (fun a => QG.Geometry.forceRay (chartContrast C p q) (0,1) v a - D * a^3)
      =O[𝓝 0] (fun a : ℝ => a^5) := by
  intro D
  let F := QG.Geometry.forceRay (chartContrast C p q) (0,1) v
  let L : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := -ContinuousLinearMap.apply ℝ ℝ (0,1)
  have hF : AnalyticAt ℝ F 0 := QG.Geometry.analytic_ray
    ((L.analyticAt _).comp (chartContrast_analytic C p q).fderiv) v
  have hS (a : ℝ) : (FormalMultilinearSeries.ofScalars ℝ (fun n => rayCoeff n F)).partialSum 5 a =
      D * a^3 := by
    simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
    norm_num [Finset.sum_range_succ, F, D, contrast_force_coeff C p q hsep]
  have h := hF.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 5
  change (fun a => F (0 + a) -
    (FormalMultilinearSeries.ofScalars ℝ (fun n => rayCoeff n F)).partialSum 5 a)
      =O[𝓝 0] (fun a => ‖a‖^5) at h
  simpa only [zero_add, hS, ← norm_pow, Asymptotics.isBigO_norm_right] using h

private theorem affine_deriv_at_zero {F : (ℝ × ℝ) → ℝ} {y : ℝ × ℝ}
    (h : DifferentiableAt ℝ F y) (v : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => F (y + t • v)) (fderiv ℝ F y v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  simpa only [Function.comp_def] using h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

private theorem contrast_force_eq (C : Chart c) (p q : Test) (r s : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
      QG.Geometry.forceRay (chartContrast C p q) (0,1) (r,s) a =
        -(deriv (fun u : ℝ => C.energy
          ((a * r) • momentumPulse p + (a * s) • momentumPulse q + u • momentumPulse q)) 0 -
          deriv (fun u : ℝ => C.energy ((a * s) • momentumPulse q + u • momentumPulse q)) 0) := by
  let P := momentumPlane p q
  let E (y : ℝ × ℝ) := C.energy (P y)
  let Q := E ∘ exteriorLine
  let v : ℝ × ℝ := (r,s)
  let w : ℝ × ℝ := (0,1)
  have hE : AnalyticAt ℝ E 0 := (plane_bounds C P).energy
  have hQ : AnalyticAt ℝ Q 0 := hE.comp_of_eq (exteriorLine.analyticAt _) (map_zero _)
  have hc : Continuous (fun a : ℝ => a • v) := by fun_prop
  have hT : Tendsto (fun a : ℝ => a • v) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  filter_upwards [hT.eventually hE.eventually_analyticAt, hT.eventually hQ.eventually_analyticAt]
    with a ha hb
  have h₁ := affine_deriv_at_zero ha.differentiableAt w
  have h₂ := affine_deriv_at_zero hb.differentiableAt w
  have h₃ := affine_deriv_at_zero (ha.sub hb).differentiableAt w
  have he := h₃.unique (h₁.sub h₂)
  change -(fderiv ℝ (E - Q) (a • v) w) = _
  rw [he, ← h₁.deriv, ← h₂.deriv]
  have hleft (u : ℝ) : E (a • v + u • w) = C.energy
      ((a * r) • momentumPulse p + (a * s) • momentumPulse q + u • momentumPulse q) := by
    simp [E, P, momentumPlane, v, w, momentumPulse, add_smul, add_assoc]
  have hright (u : ℝ) : Q (a • v + u • w) = C.energy
      ((a * s) • momentumPulse q + u • momentumPulse q) := by
    simp [Q, E, P, exteriorLine, momentumPlane, v, w, momentumPulse, add_smul]
  simp only [hleft, hright]

/-- The four signed initial Hamiltonian slopes on the disjoint chart
momentum plane have the prescribed cubic coefficient with fifth-order error. -/
theorem scalarNewton_chartSlope (C : Chart c) (p q : Test)
    (hsep : Disjoint (tsupport p) (tsupport q)) :
    ∃ K > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      |scalarSignAverage p q a (fun z h => deriv (fun u : ℝ => C.energy (z + u • h)) 0)
        + 14 * Real.pi * c.G * linkEnergy q p * a^3| ≤ K * a^5 := by
  let read (z h : Label) := deriv (fun u : ℝ => C.energy (z + u • h)) 0
  let D := 14 * Real.pi * c.G * linkEnergy q p
  have hr (i j : Bool) : ∃ K > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      |read ((a * fairSign i) • momentumPulse p + (a * fairSign j) • momentumPulse q) (momentumPulse q)
        - read ((a * fairSign j) • momentumPulse q) (momentumPulse q) + fairSign j * (D * a^3)| ≤
        K * a^5 := by
    let v := (fairSign i, fairSign j)
    obtain ⟨K, hK, h⟩ := Asymptotics.isBigO_iff'.mp (contrast_force_remainder C p q hsep v)
    have hsign : fairSign i ^ 2 = 1 := by cases i <;> norm_num [fairSign]
    have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
    refine ⟨K, hK, ?_⟩
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,
      (contrast_force_eq C p q (fairSign i) (fairSign j)).filter_mono nhdsWithin_le_nhds, hp]
      with a ha hf ha_pos
    let z := (a * fairSign i) • momentumPulse p + (a * fairSign j) • momentumPulse q
    let y := (a * fairSign j) • momentumPulse q
    have he : - (read z (momentumPulse q) - read y (momentumPulse q)) -
        (D * fairSign i ^ 2 * fairSign j) * a^3 =
        -(read z (momentumPulse q) - read y (momentumPulse q) + fairSign j * (D * a^3)) := by
      rw [hsign]
      ring
    change ‖QG.Geometry.forceRay (chartContrast C p q) (0,1) (fairSign i, fairSign j) a -
      (D * fairSign i ^ 2 * fairSign j) * a^3‖ ≤ K * ‖a^5‖ at ha
    rw [hf] at ha
    rw [he, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs, abs_of_pos (pow_pos ha_pos _)] at ha
    exact ha
  choose K hK hE using hr
  let M := ∑ i : Bool, ∑ j : Bool, K i j
  have hM (i j : Bool) : K i j ≤ M :=
    (Finset.single_le_sum (fun j _ => (hK i j).le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => (hK i j).le) (Finset.mem_univ i))
  refine ⟨M, (hK false false).trans_le (hM false false), ?_⟩
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hE i), hp] with a ha hap
  apply scalarSignAverage_bound p q a read (free := 0)
  intro i j
  simpa only [mul_zero, zero_sub, sub_neg_eq_add] using (ha i j).trans
    (mul_le_mul_of_nonneg_right (hM i j) (pow_nonneg hap.le _))

end QG.Scalar.Laboratory
