import QG.Scalar.Dynamics.Einstein.MarkedWords.TwoQuadratics
import QG.Scalar.Fields.Operators.MarkedComovingStone

/-! The cut Stone column from the two centered quadratics and ordinary lines. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral
open private moving_action_derivative from QG.Scalar.Fields.Returns.Closing.RareReturnWickProduct
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

private theorem prepend_scaled_unitary {H : Hilbert} (U : ℝ → Unitary H H)
    (hCont : ∀ v : H.E, ContinuousAt (fun t => U t v) 0) (hZero : ∀ v : H.E, U 0 v = v)
    (s : ℝ) {v y z : H.E} {x : ℝ → H.E} (hx₀ : x 0 = v)
    (hx : HasDerivAt x (Complex.I • z) 0)
    (hU : HasDerivAt (fun t => U t v) (Complex.I • y) 0) :
    HasDerivAt (fun t => U (s * t) (x t)) (Complex.I • (s • y + z)) 0 := by
  have hScale : HasDerivAt (fun t : ℝ => s*t) s 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul s
  have hFixed : HasDerivAt (fun t => U (s*t) (x 0)) (s • Complex.I • y) 0 := by
    rw [hx₀]
    exact hU.scomp_of_eq 0 hScale (mul_zero s).symm
  have h := moving_action_derivative (fun t => U (s*t))
    (fun w => (hCont w).comp_of_eq hScale.continuousAt (mul_zero s)) hx hFixed
  simpa only [mul_zero, hZero, smul_add, smul_comm s Complex.I] using h

/-- At zero strength the two ordinary coefficients sum to one and the two
quadratic times sum to the cut time. Both Stone values are taken on the same
incoming vector. -/
theorem cut_stone_of_quadratic {H : Hilbert} {c : Constants} (A : Shear c) (S : Sectors H)
    (B : WhiteBasis) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • f)))
    {v a q : H.E} (ha : Graph X.operator v a)
    (hq : Graph (((A.form (shift (dilate L f))).quadraticPart.pullback
      (dilationFrame hL)).stoneSpectrum S B).operator v q) :
    Graph ((generators A S B (dilate L f)).1).operator
      (S.scaling L v) (S.scaling L (a + (-1 / c.hbar) • q)) := by
  let g := dilate L f
  let τ : ℝ := -1 / c.hbar
  let Q := (A.form (shift g)).quadraticPart.pullback (dilationFrame hL)
  let V (s : ℝ) := S.displacement (s • f)
  let inner (t : ℝ) := Q.action S B (τ * (1/4) * t) v
  let innerDisplaced (t : ℝ) := V ((2/3 : ℝ)*t) (inner t)
  let outerQuadratic (t : ℝ) := Q.action S B (τ * (3/4) * t) (innerDisplaced t)
  let split (t : ℝ) := V ((1/3 : ℝ)*t) (outerQuadratic t)
  have hV : HasDerivAt (fun t => V t v) (Complex.I • a) 0 := (hX.2 v a).mpr ha
  have hQ : HasDerivAt (fun t => Q.action S B t v) (Complex.I • q) 0 :=
    ((Q.stone_action S B).2 v q).mpr hq
  have hVC (w : H.E) : ContinuousAt (fun s => V s w) 0 :=
    (ordinary_continuous S hf w).continuousAt
  have hV₀ (w : H.E) : V 0 w = w := by simp only [V, zero_smul, S.displacement_zero]
  have hQC (w : H.E) : ContinuousAt (fun s => Q.action S B s w) 0 :=
    (Q.continuous_action S B w).continuousAt
  have hQ₀ (w : H.E) : Q.action S B 0 w = w := Q.action_zero S B w
  have hInner : HasDerivAt inner (Complex.I • ((τ * (1/4)) • q)) 0 := by
    have h := prepend_scaled_unitary (Q.action S B) hQC hQ₀ (τ * (1/4))
      (x := fun _ => v) (z := 0) rfl
      (by simpa only [smul_zero] using hasDerivAt_const (0 : ℝ) v) hQ
    simpa only [inner, add_zero] using h
  have hInner₀ : inner 0 = v := by simp only [inner, mul_zero, hQ₀]
  have hInnerD := prepend_scaled_unitary V hVC hV₀ (2/3) hInner₀ hInner hV
  have hInnerD₀ : innerDisplaced 0 = v := by
    simp only [innerDisplaced, mul_zero, hV₀, hInner₀]
  have hOuter := prepend_scaled_unitary (Q.action S B) hQC hQ₀
    (τ * (3/4)) hInnerD₀ (show HasDerivAt innerDisplaced _ 0 from hInnerD) hQ
  have hOuter₀ : outerQuadratic 0 = v := by
    simp only [outerQuadratic, mul_zero, hQ₀, hInnerD₀]
  have hSplit := prepend_scaled_unitary V hVC hV₀ (1/3) hOuter₀
    (show HasDerivAt outerQuadratic _ 0 from hOuter) hV
  have hSum : (1/3 : ℝ) • a + ((τ * (3/4)) • q + ((2/3 : ℝ) • a + (τ * (1/4)) • q)) =
      a + τ • q := by
    calc
      _ = ((1/3 : ℝ) • a + (2/3 : ℝ) • a) + ((τ * (3/4)) • q + (τ * (1/4)) • q) := by abel
      _ = _ := by
        rw [← add_smul, ← add_smul, show (1/3 : ℝ) + 2/3 = 1 by norm_num,
          show τ * (3/4) + τ * (1/4) = τ by ring, one_smul]
  rw [hSum] at hSplit
  have hLab := Cutoffs.fixedDerivative (unitaryOp (S.scaling L))
    (show HasDerivAt split (Complex.I • (a + τ • q)) 0 from hSplit)
  change HasDerivAt (fun t => S.scaling L (split t))
    (S.scaling L (Complex.I • (a + τ • q))) 0 at hLab
  rw [map_smul] at hLab
  apply ((generators_spec A S B (dilate_valid hL hf)).1.2 _ _).mp
  refine hLab.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change A.W S B (t • g) (S.scaling L v) = S.scaling L (split t)
  rw [← (S.scaling L).symm_apply_eq, ← (show dilate L (t • f) = t • g from
    dilate_smul_amp L (t : ℂ) f)]
  simpa only [split, outerQuadratic, innerDisplaced, inner, V,
    show (1/3 : ℝ) * t = t/3 by ring, show (2/3 : ℝ) * t = 2*t/3 by ring]
    using cut_weyl_scaled_split A S B hL hf t v

end QG.Scalar.Dynamics.Einstein
