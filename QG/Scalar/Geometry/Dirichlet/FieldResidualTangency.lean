import QG.Scalar.Geometry.Dirichlet.WeakResidualTest
import QG.Scalar.Geometry.Dirichlet.ConstraintTangency
import QG.Scalar.Geometry.Dirichlet.FieldResidual
import QG.Scalar.Geometry.Dirichlet.WeakCritical

/-! Link the represented analytic field residual to the compactly tested
ADM constraint derivatives on a regular field curve. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Geometry.SpatialSimilarity QG.Canonical
open QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048

private theorem elliptic_multiplier_test {b : TestAux} (hzero : b.1 = 0) :
    testAux (ellipticAux b) =
      multiplierVariation (testAux (ellipticAux b)).2.1 (testAux (ellipticAux b)).2.2 := by
  obtain ⟨⟨u,Y⟩,M⟩ := b
  change (u,Y) = 0 at hzero
  have hu : u = 0 := congrArg Prod.fst hzero
  have hY : Y = 0 := congrArg Prod.snd hzero
  subst u Y
  simp [ellipticAux, testAux, multiplierVariation, ellipticTest]
  rfl

private theorem evaluate_deriv {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {F : E → B →L[ℝ] ℝ}
    {r : ℝ → E} {d : E} (hF : DifferentiableAt ℝ F (r 0)) (hr : HasDerivAt r d 0)
    (b : B) : HasDerivAt (fun t => F (r t) b) (fderiv ℝ F (r 0) d b) 0 := by
  simpa only [map_zero, add_zero, Function.comp_apply] using
    (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr rfl).clm_apply (hasDerivAt_const (0 : ℝ) b)

/-- Evaluation of the represented residual on any compact test with
zero potential component is the corresponding ADM constraint integral. -/
theorem representedResidual_multiplier_test {c : Constants} {F : FieldInput → Auxiliary 2 →L[ℝ] ℝ}
    {y : Amp} {u : Auxiliary 2}
    (hrep : ∀ b : TestAux, F (coordinates 2 y,u) (includeAux 2 b) =
      weakVariation c y (realizeAux u) (testAux (ellipticAux b)))
    (hr : Energy.RegularPoint c y (realizeAux u)) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields (realizeAux u), ContDiff ℝ 1 f)
    {b : TestAux} (hb : compactAux b) (hb₀ : b.1 = 0) :
    F (coordinates 2 y,u) (includeAux 2 b) = ∫ x,
      (testAux (ellipticAux b)).2.1 x * scalarResidual c (Energy.data y)
        (Energy.potentials (realizeAux u)) x +
      shiftDensity c (Energy.data y) (Energy.potentials (realizeAux u)) (testAux (ellipticAux b)).2.2 x := by
  let w := testAux (ellipticAux b)
  have hW := ellipticAux_compact hb
  have hm := hW w.2.1 (auxiliarySlot_mem w (true,none))
  have hV (i : Axis) := hW (w.2.2 i) (auxiliarySlot_mem w (true,some i))
  rw [hrep, elliptic_multiplier_test hb₀]
  exact weakVariation_multiplier hr hy ha (hm.2 2) hm.1 (fun i => (hV i).2 2) (fun i => (hV i).1)

/-- At a regular zero-source stationary state, the derivative of the
represented field residual along a canonical generator curve vanishes on
all compact tests with zero potential component. -/
theorem representedResidual_constraint_tangent {c : Constants}
    {F : FieldInput → Auxiliary 2 →L[ℝ] ℝ} {y : ℝ → Amp} {u : ℝ → Auxiliary 2}
    {d : FieldInput}
    (hline : HasDerivAt (fun t => (coordinates 2 (y t),u t)) d 0)
    (hf : DifferentiableAt ℝ F (coordinates 2 (y 0),u 0))
    (hrep : ∀ᶠ t in 𝓝 0, ∀ b : TestAux, F (coordinates 2 (y t),u t) (includeAux 2 b) =
      weakVariation c (y t) (realizeAux (u t)) (testAux (ellipticAux b)))
    (hr : ∀ᶠ t in 𝓝 0, Energy.RegularPoint c (y t) (realizeAux (u t)))
    (hy : ∀ᶠ t in 𝓝 0, SmoothEnergy (y t))
    (ha : ∀ᶠ t in 𝓝 0, ∀ f ∈ auxFields (realizeAux (u t)), ContDiff ℝ 1 f)
    (hs : Energy.Stationary c (y 0) 0 (realizeAux (u 0)))
    (J : HamiltonianFamily c (fun t => Energy.data (y t)) (fun t => Energy.potentials (realizeAux (u t))))
    (hmetric : MatSmooth 3 ((Energy.data (y 0)).metric c (Energy.potentials (realizeAux (u 0)))))
    (hP : MatSmooth 2 ((Energy.data (y 0)).momentum c (Energy.potentials (realizeAux (u 0)))))
    (hφ : ContDiff ℝ 3 (Energy.data (y 0)).phi) (hπ : ContDiff ℝ 2 (Energy.data (y 0)).pi)
    {n : Function3} (hn : ContDiff ℝ 3 n) {X : Vector3} (hX : ∀ i, ContDiff ℝ 3 (X i))
    (hd : ∀ x, direction c (fun t => Energy.data (y t)) (fun t => Energy.potentials (realizeAux (u t))) x =
      generator c (Energy.data (y 0)) (Energy.potentials (realizeAux (u 0))) n X x)
    (b : TestAux) (hb : compactAux b) (hb₀ : b.1 = 0) :
    fderiv ℝ F (coordinates 2 (y 0),u 0) d (includeAux 2 b) = 0 := by
  let z := fun t => Energy.data (y t)
  let p := fun t => Energy.potentials (realizeAux (u t))
  let w := testAux (ellipticAux b)
  let m := w.2.1
  let V := w.2.2
  have hW := ellipticAux_compact hb
  have hm := hW m (auxiliarySlot_mem w (true,none))
  have hV (i : Axis) := hW (V i) (auxiliarySlot_mem w (true,some i))
  have hR : ∀ᶠ t in 𝓝 0, RegularState c (z t) (p t) := by
    filter_upwards [hr,hy] with t hrt hyt
    exact ⟨regularMetric_of_posDef hrt.metric hrt.positive, hrt.symmetric, hrt.momentum,
      Energy.position_smooth hyt sc, Energy.velocity_smooth hyt sc⟩
  have H : RegularState c (z 0) (p 0) := hR.self_of_nhds
  have he : (z 0).AdmEquations c (p 0) := stationary_adm_equations hy.self_of_nhds hs
  have hl := compact_lapse_tangent_test (z := z) (p := p) (m := m)
    J H hR he hmetric hP hφ hn (hm.2 3) hm.1 hX hd
  have hv := compact_shift_tangent_test (z := z) (p := p) (V := V)
    J H hR he hmetric hP hφ hπ hn hX
    (fun i => (hV i).2 3) (fun i => (hV i).1) hd
  have hD : HasDerivAt (fun t => (∫ x, m x * scalarResidual c (z t) (p t) x) +
      ∫ x, shiftDensity c (z t) (p t) V x) 0 0 := by
    simp only [(he _).1, sub_zero] at hl
    simp only [shiftDensity, (he _).2, mul_zero, Finset.sum_const_zero, sub_zero] at hv
    have eh (t : ℝ) : shiftDensity c (z t) (p t) V =
        fun x => ∑ i, V i x * momentumResidual c (z t) (p t) x i := rfl
    simp_rw [eh]
    simpa only [add_zero] using hl.fun_add hv
  have hG : HasDerivAt (fun t => F (coordinates 2 (y t),u t) (includeAux 2 b))
      (fderiv ℝ F (coordinates 2 (y 0),u 0) d (includeAux 2 b)) 0 := by
    let r : ℝ → FieldInput := fun t => (coordinates 2 (y t),u t)
    let ξ : Auxiliary 2 := includeAux 2 b
    have hDr : HasDerivAt r d 0 := hline
    exact evaluate_deriv (r := r) hf hDr ξ
  refine hG.unique (hD.congr_of_eventuallyEq ?_)
  filter_upwards [hrep,hr,hy,ha] with t hrep' hr' hy' ha'
  have hm2 : ContDiff ℝ 2 m := hm.2 2
  have hV2 (i : Axis) : ContDiff ℝ 2 (V i) := (hV i).2 2
  have hZ (i : Axis) : ContDiff ℝ 2 ((0 : Vector3) i) := contDiff_const
  have hZK (i : Axis) : HasCompactSupport ((0 : Vector3) i) := HasCompactSupport.zero
  have hCI := (weakVariation_multiplier_data (m := m) (V := 0) hr' hy' ha' hm2 hm.1 hZ hZK).1
  have hMI := (weakVariation_multiplier_data (m := 0) (V := V) hr' hy' ha' contDiff_const
    HasCompactSupport.zero hV2 (fun i => (hV i).1)).1
  have hCI' : Integrable (fun x => m x * scalarResidual c (z t) (p t) x) := by
    simpa [shiftDensity, z, p] using hCI
  have hMI' : Integrable (fun x => shiftDensity c (z t) (p t) V x) := by
    simpa [z, p] using hMI
  have hB := representedResidual_multiplier_test (hrep := hrep') hr' hy' ha' hb hb₀
  change _ = (∫ x, m x * scalarResidual c (z t) (p t) x) + ∫ x, shiftDensity c (z t) (p t) V x
  exact hB.trans (integral_add hCI' hMI')

end QG.Scalar.Geometry.Dirichlet
