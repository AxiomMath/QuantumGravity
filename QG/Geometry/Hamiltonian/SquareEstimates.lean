import QG.Geometry.Hamiltonian.FreeNorm
import QG.Geometry.Hamiltonian.EndApprox

/-! Pointwise control of the primitive components by the total square. -/

noncomputable section

open MeasureTheory

namespace QG.Geometry

open ScalarModel

private theorem nonneg_gradientSquare (f : Function3) (x : Space3) : 0 ≤ gradientSquare f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem nonneg_tensorGradient (q : TT) (x : Space3) : 0 ≤ tensorGradient q x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nonneg_gradientSquare _ _

private theorem nonneg_tensorSquare (q : TT) (x : Space3) : 0 ≤ tensorSquare q x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem nonneg_longitudinalSquare (Y : Vector3) (x : Space3) :
    0 ≤ longitudinalSquare Y x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => nonneg_gradientSquare _ _)
    (mul_nonneg (by norm_num) (sq_nonneg _))

theorem potentialSquare_nonneg (p : Potentials) (x : Space3) : 0 ≤ potentialSquare p x :=
  add_nonneg (nonneg_gradientSquare p.u x) (nonneg_longitudinalSquare p.Y x)

theorem totalSquare_nonneg (z : Label) (p : Potentials) (x : Space3) :
    0 ≤ totalSquare z p x :=
  add_nonneg (freeDensity_nonneg z x) (potentialSquare_nonneg p x)

theorem potentialSquare_integrable {p : Potentials} (hp : PotentialEnd p) :
    Integrable (potentialSquare p) := by
  have hdiv : Falls 7 (divergence p.Y) := Falls.sum _ fun i _ => (hp.vector i).gradient i
  have hdivSq : Integrable (fun x => (1 / 3 : ℝ) * (divergence p.Y x) ^ 2) := by
    simpa only [pow_two] using ((hdiv.mul hdiv).integrable (by decide)).const_mul (1 / 3 : ℝ)
  have hY : Integrable (fun x => ∑ i, gradientSquare (p.Y i) x) :=
    integrable_finsetSum _ fun i _ => (hp.vector i).gradient_decay.integrable (by decide)
  exact (hp.scalar.gradient_decay.integrable (by decide)).fun_add (hY.fun_add hdivSq)

theorem totalSquare_integrable (z : Label) {p : Potentials} (hp : PotentialEnd p) :
    Integrable (totalSquare z p) :=
  (freeDensity_integrable z).fun_add (potentialSquare_integrable hp)

private theorem gradient_component_sq_le (f : Function3) (x : Space3) (i : Axis) :
    (partialD f i x) ^ 2 ≤ gradientSquare f x :=
  Finset.single_le_sum (f := fun j => (partialD f j x) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem norm_le_two_sqrt {a T : ℝ} (hT : 0 ≤ T) (ha : a ^ 2 ≤ 2 * T) :
    ‖a‖ ≤ 2 * Real.sqrt T := by
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt hT]
  linarith

private theorem norm_le_two_sqrt_of_free {a : ℝ} {z : Label} {p : Potentials} {x : Space3}
    (ha : a ^ 2 ≤ 2 * freeDensity z x) : ‖a‖ ≤ 2 * Real.sqrt (totalSquare z p x) := by
  apply norm_le_two_sqrt (totalSquare_nonneg z p x)
  unfold totalSquare
  linarith [potentialSquare_nonneg p x]

private theorem norm_le_two_sqrt_of_potential {a : ℝ} {z : Label} {p : Potentials} {x : Space3}
    (ha : a ^ 2 ≤ potentialSquare p x) : ‖a‖ ≤ 2 * Real.sqrt (totalSquare z p x) := by
  apply norm_le_two_sqrt (totalSquare_nonneg z p x)
  calc
    a ^ 2 ≤ potentialSquare p x := ha
    _ ≤ totalSquare z p x := le_add_of_nonneg_left (show 0 ≤ freeDensity z x from freeDensity_nonneg z x)
    _ ≤ 2 * totalSquare z p x := by linarith only [totalSquare_nonneg z p x]

theorem square_pi (z : Label) (p : Potentials) (x : Space3) :
    ‖z.2.2 x‖ ≤ 2 * Real.sqrt (totalSquare z p x) := by
  apply norm_le_two_sqrt_of_free
  unfold freeDensity
  linarith [nonneg_tensorGradient z.1.1 x, nonneg_gradientSquare z.1.2 x,
    nonneg_tensorSquare z.2.1 x]

theorem square_phi (z : Label) (p : Potentials) (x : Space3) (i : Axis) :
    ‖partialD z.1.2 i x‖ ≤ 2 * Real.sqrt (totalSquare z p x) := by
  apply norm_le_two_sqrt_of_free
  unfold freeDensity
  linarith [gradient_component_sq_le z.1.2 x i, nonneg_tensorGradient z.1.1 x,
    nonneg_tensorSquare z.2.1 x, sq_nonneg (z.2.2 x)]

theorem square_p (z : Label) (p : Potentials) (x : Space3) (i j : Axis) :
    ‖z.2.1.val i j x‖ ≤ 2 * Real.sqrt (totalSquare z p x) := by
  have h : (z.2.1.val i j x) ^ 2 ≤ tensorSquare z.2.1 x := calc
    _ ≤ ∑ b, (z.2.1.val i b x) ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ b, (z.2.1.val a b x) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  apply norm_le_two_sqrt_of_free
  unfold freeDensity
  linarith [h, nonneg_tensorGradient z.1.1 x, nonneg_gradientSquare z.1.2 x, sq_nonneg (z.2.2 x)]

theorem square_q (z : Label) (p : Potentials) (x : Space3) (i j k : Axis) :
    ‖partialD (z.1.1.val i j) k x‖ ≤ 2 * Real.sqrt (totalSquare z p x) := by
  have h : (partialD (z.1.1.val i j) k x) ^ 2 ≤ tensorGradient z.1.1 x := calc
    _ ≤ gradientSquare (z.1.1.val i j) x := gradient_component_sq_le _ _ _
    _ ≤ ∑ b, gradientSquare (z.1.1.val i b) x :=
      Finset.single_le_sum (f := fun b => gradientSquare (z.1.1.val i b) x)
        (fun _ _ => nonneg_gradientSquare _ _) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ b, gradientSquare (z.1.1.val a b) x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => nonneg_gradientSquare _ _) (Finset.mem_univ i)
  apply norm_le_two_sqrt_of_free
  unfold freeDensity
  linarith [h, nonneg_gradientSquare z.1.2 x, nonneg_tensorSquare z.2.1 x, sq_nonneg (z.2.2 x)]

theorem square_u (z : Label) (p : Potentials) (x : Space3) (i : Axis) :
    ‖partialD p.u i x‖ ≤ 2 * Real.sqrt (totalSquare z p x) := by
  apply norm_le_two_sqrt_of_potential
  unfold potentialSquare
  linarith [gradient_component_sq_le p.u x i, nonneg_longitudinalSquare p.Y x]

theorem square_Y (z : Label) (p : Potentials) (x : Space3) (i j : Axis) :
    ‖partialD (p.Y i) j x‖ ≤ 2 * Real.sqrt (totalSquare z p x) := by
  have h : (partialD (p.Y i) j x) ^ 2 ≤ ∑ k, gradientSquare (p.Y k) x := calc
    _ ≤ gradientSquare (p.Y i) x := gradient_component_sq_le _ _ _
    _ ≤ _ := Finset.single_le_sum (f := fun k => gradientSquare (p.Y k) x)
      (fun _ _ => nonneg_gradientSquare _ _) (Finset.mem_univ i)
  apply norm_le_two_sqrt_of_potential
  unfold potentialSquare longitudinalSquare
  linarith [h, nonneg_gradientSquare p.u x, sq_nonneg (divergence p.Y x)]

end QG.Geometry
