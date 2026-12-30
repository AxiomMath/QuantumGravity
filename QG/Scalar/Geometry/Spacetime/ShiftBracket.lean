import QG.Scalar.Geometry.Spacetime.ShiftCommutator
import QG.Scalar.Geometry.Dirichlet.LapseBracket

/-! The shift–shift Hamiltonian bracket via the Lie product rule. -/

noncomputable section
open Matrix MeasureTheory
namespace QG.Geometry.Hamiltonian
open ScalarModel SpatialSimilarity

private theorem stress_zero (c : Constants) (z : Fields) (p : Potentials) (x : Space3) :
    stress c z p 0 x = 0 := by
  have hh : CurvatureChange.hessian (z.metric c p) 0 x = 0 := by
    ext i j
    simp [CurvatureChange.hessian, covHess]
  have hr : raised (z.metric c p x)⁻¹ 0 = 0 := by
    ext i j
    simp [raised]
  simp [stress, CurvatureChange.load, hh, hr, dot3]

private theorem generator_shift (c : Constants) (z : Fields) (p : Potentials)
    (X : Vector3) (x : Space3) :
    generator c z p 0 X x =
      ⟨metricLie (z.metric c p) X x, momentumLie (z.momentum c p) X x,
        shiftAct X z.phi x, divergence (transport X z.pi) x⟩ := by
  have hf : scalarFlow (z.metric c p) z 0 X = transport X z.pi := by
    funext i y
    simp [scalarFlow, transport]
  simp [generator, hf, stress_zero, shiftAct]

private theorem metricLie_symm {h : Metric3} (hs : ∀ x, (h x).IsSymm)
    (X : Vector3) (x : Space3) : (metricLie h X x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, metricLie, Matrix.of_apply, lieMetric]
  have hd (k : Axis) : entryD h k j i = entryD h k i j :=
    congrArg (fun f => partialD f k) (funext fun y => (hs y).apply i j)
  exact Finset.sum_congr rfl fun k _ => by
    rw [hd k, (hs x).apply i k, (hs x).apply k j]
    ring

private theorem shiftAct_product_rule {X : Vector3} {f g : Function3}
    (hX : Current X) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : Space3) :
    g x * shiftAct X f x + f x * divergence (transport X g) x =
      divergence (transport X (fun y => g y * f y)) x := by
  rw [transport_div X hX hg, transport_div X hX (hg.mul hf)]
  have hd (i : Axis) := partialD_mul (hg.differentiable one_ne_zero x)
    (hf.differentiable one_ne_zero x) i
  simp only [shiftAct, hd, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : (∑ i, g x * (X i x * partialD f i x)) =
      ∑ i, X i x * (g x * partialD f i x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (∑ i, f x * (X i x * partialD g i x)) =
      ∑ i, X i x * (f x * partialD g i x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]
  ring

private def shiftPairDensity (c : Constants) (z : Fields) (p : Potentials)
    (X : Vector3) (x : Space3) :=
  dot3 (z.momentum c p x) (metricLie (z.metric c p) X x) + z.pi x * shiftAct X z.phi x

private theorem shiftPairDensity_smooth {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {X : Vector3} (hX : ∀ i, ContDiff ℝ 2 (X i)) :
    ContDiff ℝ 1 (shiftPairDensity c z p X) := by
  have hx : Current X := fun i => (hX i).of_le (by decide)
  exact (dot_smooth (metricLie_smooth H.metric.smooth hX) H.momentum).add
    (H.pi.mul (shiftAct_smooth hx H.scalar))

private theorem compact_sum {f : Axis → Function3} (hf : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i, f i x) := by
  change HasCompactSupport (∑ i, f i)
  exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
    HasCompactSupport.zero fun i _ => hf i

private theorem shiftPairDensity_compact {c : Constants} {z : Fields} {p : Potentials}
    {X : Vector3} (hX : ∀ i, HasCompactSupport (X i)) :
    HasCompactSupport (shiftPairDensity c z p X) := by
  have hL (i j : Axis) : HasCompactSupport (fun x => metricLie (z.metric c p) X x i j) := by
    simp only [metricLie, Matrix.of_apply, lieMetric]
    apply compact_sum
    intro k
    exact (((hX k).mul_right).add (((hX k).fderiv_apply ℝ (axis i)).mul_left)).add
      (((hX k).fderiv_apply ℝ (axis j)).mul_left)
  have hS : HasCompactSupport (shiftAct X z.phi) :=
    compact_sum fun k => (hX k).mul_right
  exact (compact_sum fun i => compact_sum fun j => (hL i j).mul_left).add hS.mul_left

private theorem shiftPairDensity_eq {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {X : Vector3} (hX : Current X) (x : Space3) :
    shiftPairDensity c z p X x =
      shiftDensity c z p X x + 2 * divergence (shiftFlux (z.metric c p) (z.momentum c p) X) x := by
  have he := shift_identity H hX x
  have hs : z.pi x * shiftAct X z.phi x = advection X z x := by
    simp only [shiftAct, advection, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [shiftPairDensity, hs, dot3_comm]
  linear_combination -he

private theorem shift_pair_product {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {X Z : Vector3} (hX : ∀ i, ContDiff ℝ 2 (X i))
    (hZ : Current Z) (x : Space3) :
    dot3 (metricLie (z.metric c p) X x) (momentumLie (z.momentum c p) Z x) +
      shiftAct X z.phi x * divergence (transport Z z.pi) x =
    divergence (transport Z (shiftPairDensity c z p X)) x -
      (dot3 (metricLie (metricLie (z.metric c p) X) Z x) (z.momentum c p x) +
       z.pi x * shiftAct Z (shiftAct X z.phi) x) := by
  have hx : Current X := fun i => (hX i).of_le (by decide)
  have hh := metricLie_smooth H.metric.smooth hX
  have hg := lie_pair (metricLie_symm H.metric.symm X x) (H.symmetric x) Z hh H.momentum hZ
  have hp := shiftAct_product_rule hZ (shiftAct_smooth hx H.scalar) H.pi x
  have hf := transport_smooth hZ (dot_smooth hh H.momentum)
  have hs := transport_smooth hZ (H.pi.mul (shiftAct_smooth hx H.scalar))
  have he : transport Z (shiftPairDensity c z p X) =
      transport Z (fun y => dot3 (z.momentum c p y) (metricLie (z.metric c p) X y)) +
        transport Z (fun y => z.pi y * shiftAct X z.phi y) := by
    funext i y
    exact mul_add _ _ _
  rw [he, hf.div_add hs, dot3_comm (metricLie (z.metric c p) X x)]
  linear_combination hg + hp

/-- Boundary current of the shift–shift bracket. -/
def shiftBracketCurrent (c : Constants) (z : Fields) (p : Potentials)
    (X Z : Vector3) : Vector3 :=
  (transport Z (shiftPairDensity c z p X) - transport X (shiftPairDensity c z p Z)) +
    (2 : ℝ) • shiftFlux (z.metric c p) (z.momentum c p) (shiftCommutator X Z)

private theorem shiftBracketCurrent_smooth {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {X Z : Vector3}
    (hX : ∀ i, ContDiff ℝ 2 (X i)) (hZ : ∀ i, ContDiff ℝ 2 (Z i)) :
    Current (shiftBracketCurrent c z p X Z) := by
  have hx : Current X := fun i => (hX i).of_le (by decide)
  have hz : Current Z := fun i => (hZ i).of_le (by decide)
  exact ((transport_smooth hz (shiftPairDensity_smooth H hX)).sub
    (transport_smooth hx (shiftPairDensity_smooth H hZ))).add
    ((shiftFlux_smooth (H.metric.smooth.of_le (by decide)) H.momentum
      (shiftCommutator_smooth hX hZ)).scale _)

private theorem shiftBracketCurrent_compact {c : Constants} {z : Fields} {p : Potentials}
    {X Z : Vector3} (hX : ∀ i, HasCompactSupport (X i)) (i : Axis) :
    HasCompactSupport (shiftBracketCurrent c z p X Z i) := by
  have hA : HasCompactSupport (transport Z (shiftPairDensity c z p X) i) :=
    (shiftPairDensity_compact hX).mul_left
  have hB : HasCompactSupport (transport X (shiftPairDensity c z p Z) i) :=
    (hX i).mul_right
  have hC : HasCompactSupport (shiftFlux (z.metric c p) (z.momentum c p) (shiftCommutator X Z) i) :=
    compact_sum fun j => (shiftCommutator_compact hX j).mul_right
  exact (hA.sub hB).add (hC.smul_left (f := fun _ => (2 : ℝ)))

/-- Pointwise shift bracket with its divergence retained. -/
theorem shift_bracket_pointwise {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {X Z : Vector3} (hX : ∀ i, ContDiff ℝ 2 (X i))
    (hZ : ∀ i, ContDiff ℝ 2 (Z i)) (x : Space3) :
    pairing (generator c z p 0 X x) (generator c z p 0 Z x) =
      shiftDensity c z p (shiftCommutator X Z) x + divergence (shiftBracketCurrent c z p X Z) x := by
  have hx : Current X := fun i => (hX i).of_le (by decide)
  have hz : Current Z := fun i => (hZ i).of_le (by decide)
  have hT := transport_smooth hz (shiftPairDensity_smooth H hX)
  have hU := transport_smooth hx (shiftPairDensity_smooth H hZ)
  have hB := shiftCommutator_smooth hX hZ
  have hF := shiftFlux_smooth (H.metric.smooth.of_le (by decide)) H.momentum hB
  have hm := metricLie_commutator H.metric.smooth hX hZ x
  have hs := shiftAct_commutator hx hz H.scalar x
  have hdot := congrArg (fun D => dot3 D (z.momentum c p x)) hm
  simp only [dot3_sub_left] at hdot
  rw [shiftBracketCurrent, (hT.sub hU).div_add (hF.scale _), hT.div_sub hU, div_scale,
    ← add_assoc]
  have hEq := shiftPairDensity_eq H hB x
  rw [generator_shift, generator_shift]
  have hXZ := shift_pair_product H hX hz x
  have hZX := shift_pair_product H hZ hx x
  simp only [pairing,
    dot3_comm (momentumLie (z.momentum c p) X x) _, mul_comm (divergence (transport X z.pi) x) _]
  simp only [shiftPairDensity, dot3_comm (z.momentum c p x) _] at hEq
  linear_combination hXZ - hZX + hdot + z.pi x * hs + hEq

/-- The shift–shift bracket under Lebesgue integration, with compact
test shift and arbitrary smooth generating shift. -/
theorem shift_bracket_integral {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {X Z : Vector3} (hX : ∀ i, ContDiff ℝ 2 (X i))
    (hZ : ∀ i, ContDiff ℝ 2 (Z i)) (hXK : ∀ i, HasCompactSupport (X i)) :
    Integrable (fun x => pairing (generator c z p 0 X x) (generator c z p 0 Z x)) ∧
      (∫ x, pairing (generator c z p 0 X x) (generator c z p 0 Z x)) =
        ∫ x, shiftDensity c z p (shiftCommutator X Z) x := by
  have hJ := QG.Scalar.Geometry.compact_current_integral
    (shiftBracketCurrent_smooth H hX hZ) (shiftBracketCurrent_compact hXK)
  have hD : Integrable (shiftDensity c z p (shiftCommutator X Z)) :=
    integrable_finsetSum _ fun i _ =>
      (((shiftCommutator_smooth hX hZ i).continuous).mul
        (momentumResidual_continuous H i)).integrable_of_hasCompactSupport
        (shiftCommutator_compact hXK i).mul_right
  simp only [shift_bracket_pointwise H hX hZ]
  refine ⟨hD.add hJ.1, ?_⟩
  rw [integral_add hD hJ.1, hJ.2, add_zero]

/-- The shift–shift bracket vanishes on the ADM constraint surface. -/
theorem shift_bracket_zero {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) (he : z.AdmEquations c p) {X Z : Vector3}
    (hX : ∀ i, ContDiff ℝ 2 (X i)) (hZ : ∀ i, ContDiff ℝ 2 (Z i))
    (hXK : ∀ i, HasCompactSupport (X i)) :
    (∫ x, pairing (generator c z p 0 X x) (generator c z p 0 Z x)) = 0 := by
  rw [(shift_bracket_integral H hX hZ hXK).2]
  simp only [shiftDensity, (he _).2, mul_zero, Finset.sum_const_zero, integral_zero]

end QG.Geometry.Hamiltonian
