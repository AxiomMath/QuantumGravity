import QG.Scalar.Laboratory.Dials.LabTriangleMoved
import QG.Spectral.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Modulus of the original origin translation on the centered spatial charge graph. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Laboratory.LabTriangle

open QG.ScalarModel QG.ScalarModel.Lab QG.Recognition QG.Spectral

variable {c : Constants} (x : Realized c)

/-- The maximal radial graph of total spatial charge relative to a reference charge. -/
def centeredMomentum (P : Space3) : PartialOp x.H :=
  x.F.charge.mult fun q => (‖q.2 - P‖ : ℂ)

/-- The centered spatial momentum in the units of the original origin shift. -/
def rescaledMomentum (S : ℝ) (P : Space3) : PartialOp x.H :=
  x.F.charge.mult fun q => ((|S * c.length| / c.hbar * ‖q.2 - P‖ : ℝ) : ℂ)

/-- The scalar origin phase of the reference spatial charge. -/
def referencePhase (S : ℝ) (P p : Space3) : ℂ :=
  character c.hbar (0, (S * c.length) • p) (0, P)

private theorem centeredMetric_measurable (P : Space3) :
    Measurable (fun q : Four => (‖q.2 - P‖ : ℂ)) := by fun_prop

theorem rescaledMomentum_graph (S : ℝ) (P : Space3) {v w : x.H.E}
    (hw : Graph (centeredMomentum x P) v w) :
    Graph (rescaledMomentum x S P) v (((|S * c.length| / c.hbar : ℝ) : ℂ) • w) := by
  have hm := graphSmul (centeredMetric_measurable P) hw ((|S * c.length| / c.hbar : ℝ) : ℂ)
  have he : ((|S * c.length| / c.hbar : ℝ) : ℂ) • (fun q : Four => (‖q.2 - P‖ : ℂ)) =
      fun q => ((|S * c.length| / c.hbar * ‖q.2 - P‖ : ℝ) : ℂ) := by
    funext q
    push_cast
    rfl
  rw [he] at hm
  exact hm

/-- The same exact rescaled graph on a continuum column, carried into the
physical Fock charge resolution by the realized spectral identification. -/
theorem rescaledMomentum_graph_transport (S : ℝ) (P : Space3) (v w : x.H.E) :
    Graph (x.C.charge.mult fun q => ((|S * c.length| / c.hbar * ‖q.2 - P‖ : ℝ) : ℂ)) v w ↔
      Graph (rescaledMomentum x S P) (x.energyMap v) (x.energyMap w) := by
  exact transportGraph x.Q.charges (by fun_prop) v w

private theorem norm_graph_le {H : Hilbert} {A : Spectral H Four}
    {f g : Four → ℂ} (hf : Measurable f) (hg : Measurable g) {v y w : H.E}
    (hy : Graph (A.mult f) v y) (hw : Graph (A.mult g) v w)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ q, ‖f q‖ ≤ K * ‖g q‖) :
    ‖y‖ ≤ K * ‖w‖ := by
  have hIntf := (A.domain f hf v).mp hy.choose
  have hIntg := (A.domain g hg v).mp hw.choose
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  rw [mul_pow, graphNorm A hf hy, graphNorm A hg hw, ← integral_const_mul]
  apply integral_mono hIntf (hIntg.const_mul _)
  intro q
  change ‖f q‖ ^ 2 ≤ K ^ 2 * ‖g q‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h q) 2

private theorem phase_sub_bound (S : ℝ) (P p : Space3) (q : Four) :
    ‖character c.hbar (0, (S * c.length) • p) q - referencePhase (c := c) S P p‖ ≤
      ‖p‖ * (|S * c.length| / c.hbar * ‖q.2 - P‖) := by
  let b : Space3 := (S * c.length) • p
  let z : ℝ := -(⟪b,P⟫_ℝ / c.hbar)
  let e : ℝ := -(⟪b,q.2-P⟫_ℝ / c.hbar)
  have hz : character c.hbar (0,b) (0,P) = cis z := by simp [character, cis, z, neg_div]
  have he : character c.hbar (0,b) q = cis z * cis e := by
    rw [cis, cis, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    unfold character
    have hreal : (0 * q.1 - ⟪b,q.2⟫_ℝ) / c.hbar = z + e := by
      simp only [z, e, inner_sub_right]
      ring
    simp only [hreal]
  change ‖character c.hbar (0,b) q - character c.hbar (0,b) (0,P)‖ ≤ _
  rw [hz, he, ← mul_sub_one, norm_mul, show ‖cis z‖ = 1 from Complex.norm_exp_I_mul_ofReal z,
    one_mul]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  calc
    _ = ‖⟪b,q.2-P⟫_ℝ‖ / c.hbar := by
      simp [e, Real.norm_eq_abs, abs_of_pos c.quantum]
    _ ≤ (‖b‖ * ‖q.2-P‖) / c.hbar :=
      div_le_div_of_nonneg_right (norm_inner_le_norm _ _) c.quantum.le
    _ = _ := by
      dsimp [b]
      rw [norm_smul, Real.norm_eq_abs]
      ring

/-- On the exact charge graph, a centered translation differs from its
reference phase by at most the scaled momentum norm times displacement. -/
theorem shiftOrigin_centered_le (S : ℝ) (P p : Space3) {v w : x.H.E}
    (hw : Graph (rescaledMomentum x S P) v w) :
    ‖shiftOrigin x S p v - referencePhase (c := c) S P p • v‖ ≤ ‖p‖ * ‖w‖ := by
  let a : Four := (0, (S * c.length) • p)
  let z := referencePhase (c := c) S P p
  let f : Four → ℂ := fun q => character c.hbar a q - z
  let g : Four → ℂ := fun q => ((|S * c.length| / c.hbar * ‖q.2 - P‖ : ℝ) : ℂ)
  have hf : Measurable f := (charBB c.hbar a).1.sub measurable_const
  have hg : Measurable g := by unfold g; fun_prop
  have hy : Graph (x.F.charge.mult f) v (shiftOrigin x S p v - z • v) := by
    have h := graphAdd (charBB c.hbar a).1 (measurable_const (a := -z))
      (graphBounded x.F.charge (charBB c.hbar a) v) (graphConst x.F.charge v (-z))
    have he : f = character c.hbar a + (fun _ => -z) := by
      funext q
      simp [f, sub_eq_add_neg]
    rw [he]
    simpa only [shiftOrigin, a, sub_eq_add_neg, neg_smul] using h
  refine norm_graph_le hf hg hy hw (norm_nonneg _) fun q => ?_
  simpa only [g, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) c.quantum.le) (norm_nonneg _))] using
    phase_sub_bound (c := c) S P p q

/-- Zero reference momentum gives a bound for the unmodified original shift. -/
theorem shiftOrigin_le (S : ℝ) (p : Space3) {v w : x.H.E}
    (hw : Graph (rescaledMomentum x S 0) v w) :
    ‖shiftOrigin x S p v - v‖ ≤ ‖p‖ * ‖w‖ := by
  simpa [referencePhase, character] using shiftOrigin_centered_le x S 0 p hw

private theorem length_nonneg : 0 ≤ c.length := Real.sqrt_nonneg _

theorem shiftOrigin_le_raw (S : ℝ) (p : Space3) {v w : x.H.E}
    (hw : Graph (centeredMomentum x 0) v w) :
    ‖shiftOrigin x S p v - v‖ ≤ ‖p‖ * (|S| * (c.length / c.hbar) * ‖w‖) := by
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (length_nonneg (c := c)), abs_of_pos c.quantum, abs_div, abs_abs,
    mul_div_assoc] using shiftOrigin_le x S p (rescaledMomentum_graph x S 0 hw)

open private translation translation_apply from QG.Scalar.Laboratory.Dials.LabTriangleMoved in
/-- The origin graph is needed on the centered input column. The separate
rotation error passes through the original origin translation isometrically. -/
theorem moved_centered_le (B : Triangle) (S : ℝ) (P : Space3) (X : Forty) {v w : x.H.E}
    (hw : Graph (rescaledMomentum x S P) v w) :
    ‖moved x B S X v - referencePhase (c := c) S P (X 0) • v‖ ≤
      ‖x.F.boost (B.pose X) v - v‖ + ‖X 0‖ * ‖w‖ := by
  let T := shiftOrigin x S (X 0)
  let r := x.F.boost (B.pose X) v
  let z := referencePhase (c := c) S P (X 0)
  have hT : ‖T r - T v‖ = ‖r - v‖ := by
    rw [← map_sub]
    change ‖x.F.charge.bounded (character c.hbar (0, (S * c.length) • X 0)) (r-v)‖ = _
    rw [← translation_apply x, LinearIsometryEquiv.norm_map]
  change ‖T r - z • v‖ ≤ ‖r - v‖ + _
  exact (norm_sub_le_norm_sub_add_norm_sub (T r) (T v) (z • v)).trans
    (add_le_add (le_of_eq hT) (shiftOrigin_centered_le x S P (X 0) hw))

end QG.Scalar.Laboratory.LabTriangle
