import QG.Cutoffs.Differentiate
import QG.Oscillator.Schrodinger
import QG.Recognition.Physical

/-! Write an amplitude increment by equal half displacements on the two
sides. The first variation then has constant coefficients, including at
finite counts where the symplectic form is the projected one. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} {g s : ℕ}

def HalfStep (D : Dynamics H hbar) : Prop :=
  ∀ z w v, D.S.act (.disp w) (D.S.act (.disp z) (D.S.act (.disp w) v)) =
    D.S.act (.disp (z + (w + w))) v

private theorem halfStepOfPairing (D : Dynamics H hbar)
    (h : ∀ z w, D.S.sigma z w + D.S.sigma w (z + w) = 0) : HalfStep D := by
  intro z w v
  rw [D.S.weyl z w v, map_smul, D.S.weyl, smul_smul,
    show w + (z + w) = z + (w + w) by abel, phase, phase, ← Complex.exp_add,
    ← add_div, ← mul_add, ← Complex.ofReal_add, h, Complex.ofReal_zero,
    mul_zero, zero_div, Complex.exp_zero, one_smul]

theorem oscillatorHalfStep (A : ScalarModel.Oscillator H hbar g s) : HalfStep A.dyn := by
  apply halfStepOfPairing
  intro z w
  simp only [A.skew, Resolution.skew, Prod.fst_add, Prod.snd_add,
    Oscillator.project_add, inner_add_right]
  rw [real_inner_comm (A.B.project w.1) (A.B.project z.2),
    real_inner_comm (A.B.project w.2) (A.B.project z.1),
    real_inner_comm (A.B.project w.1) (A.B.project w.2)]
  ring

theorem continuumHalfStep (C : Continuum hbar) : HalfStep C.D := by
  apply halfStepOfPairing
  intro z w
  rw [C.skew]
  simp only [sigma, Prod.fst_add, Prod.snd_add, Oscillator.flat_add_right]
  rw [Recognition.flatSymm w.1 z.2, Recognition.flatSymm w.2 z.1,
    Recognition.flatSymm w.1 w.2]
  ring

variable {D : Dynamics H hbar}

theorem displacementZero (D : Dynamics H hbar) (v : H.E) : D.S.act (.disp 0) v = v := by
  have hz := (D.stone 0).1 0 v
  change D.S.act (.disp ((0 : ℝ) • (0 : Label))) v =
    (D.field 0).bounded (Recognition.wave 0) v at hz
  rw [zero_smul, Recognition.waveZero, Recognition.boundedOne] at hz
  exact hz

theorem lineDerivative {z : Label} {x y : H.E} (h : Graph (D.field z).operator x y) (b : ℝ) :
    HasDerivAt (fun t : ℝ => D.S.act (.disp ((t * b) • z)) x) ((b : ℂ) • Complex.I • y) 0 := by
  have hd := ((D.stone z).2 x y).mpr h
  have hs := (hasDerivAt_id' (0 : ℝ)).mul_const b
  rw [one_mul] at hs
  rw [Complex.coe_smul]
  exact hd.scomp_of_eq 0 hs (by simp)

theorem movingDisplacement {x : ℝ → H.E} {v w : H.E} {z : Label}
    (hx : HasDerivAt x v 0) (hw : Graph (D.field z).operator (x 0) w) (b : ℝ) :
    HasDerivAt (fun t : ℝ => D.S.act (.disp ((t * b) • z)) (x t))
      (v + (b : ℂ) • Complex.I • w) 0 := by
  let U (t : ℝ) := D.S.act (.disp ((t * b) • z))
  have hz (a) : U 0 a = a := by simp only [U, zero_mul, zero_smul, displacementZero]
  have ha : IsSelfAdjoint (D.field z).operator := (D.field z).real id measurable_id
  apply unitaryDerivative U hz _ hx (lineDerivative hw b)
  exact orbitAtZero U ha.dense_domain hz fun u hu =>
    (lineDerivative (D := D) (z := z) (x := u) (y := (D.field z).operator ⟨u,hu⟩)
      ⟨hu,rfl⟩ b).continuousAt

/-- Stone graphs give the affine field rule on the intersection of domains. -/
theorem fieldShift (h : HalfStep D) {z f : Label} {x y w : H.E}
    (hy : Graph (D.field z).operator x y) (hw : Graph (D.field f).operator x w) (b : ℝ) :
    Graph (D.field (z + b • f)).operator x (y + b • w) := by
  apply ((D.stone _).2 _ _).mp
  have hu := lineDerivative hw (b / 2)
  have hm := movingDisplacement hu (D := D) (z := z) (w := y)
    (by simpa only [zero_mul, zero_smul, displacementZero] using hy) 1
  have hr := movingDisplacement hm (D := D) (z := f) (w := w)
    (by simpa only [zero_mul, zero_smul, displacementZero] using hw) (b / 2)
  simp only [mul_one, Complex.ofReal_one, one_smul, h _ _ _] at hr
  have eq (t : ℝ) : t • z + ((t * (b / 2)) • f + (t * (b / 2)) • f) = t • (z + b • f) := by
    rw [← add_smul, smul_add, smul_smul, show t * (b / 2) + t * (b / 2) = t * b by ring]
  simp only [eq] at hr
  convert hr using 1
  rw [← Complex.coe_smul b]
  push_cast
  module

/-- Symmetric form of i W(z)(X_f + σ(z,f)/(2ℏ)), with both sums evaluated
on the original domains. -/
theorem displacementDerivative (h : HalfStep D) {z f : Label} {x : ℝ → H.E} {v y w : H.E}
    (hx : HasDerivAt x v 0) (hy : Graph (D.field f).operator (x 0) y)
    (hw : Graph (D.field f).operator (D.S.act (.disp z) (x 0)) w) :
    HasDerivAt (fun t : ℝ => D.S.act (.disp (z + t • f)) (x t))
      (D.S.act (.disp z) v + ((Complex.I / 2) • w + (Complex.I / 2) • D.S.act (.disp z) y)) 0 := by
  let W := (D.S.act (.disp z)).toLinearIsometry.toContinuousLinearMap
  have hu := fixedDerivative W (movingDisplacement hx hy (1 / 2))
  have hr := movingDisplacement hu (D := D) (z := f) (w := w)
    (by simp only [zero_mul, zero_smul, displacementZero]; exact hw) (1 / 2)
  change HasDerivAt (fun t : ℝ => D.S.act (.disp ((t * (1 / 2)) • f))
      (D.S.act (.disp z) (D.S.act (.disp ((t * (1 / 2)) • f)) (x t)))) _ _ at hr
  have eq (t : ℝ) : (t * (1 / 2)) • f + (t * (1 / 2)) • f = t • f := by
    rw [← add_smul, show t * (1 / 2) + t * (1 / 2) = t by ring]
  simp only [h _ _ _, eq, map_add, map_smul] at hr
  convert hr using 1
  change _ = D.S.act (.disp z) v +
    ((↑((1 / 2 : ℝ)) : ℂ) • Complex.I • D.S.act (.disp z) y) +
    (↑((1 / 2 : ℝ)) : ℂ) • Complex.I • w
  push_cast
  module

end QG.Cutoffs
