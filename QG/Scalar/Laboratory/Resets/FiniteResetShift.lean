import QG.Boson.Cut

/-! Exact deterministic shifts of the finite white projection of the physical cut cubic. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Laboratory
open ScalarModel Boson Recognition

variable {c : Constants} (A : Shear c) (b : WhiteBasis) {n : ℕ}

private def remainingWhite (m : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i.val < m then 0 else x i

private def centeredCubic (x : Fin n → ℝ) : ℝ :=
  let u := assemble b x
  A.A u u u - ∑ i : Fin n, 3 * A.A u (b i.val) (b i.val)

private def remainingCubic (m : ℕ) (x : Fin n → ℝ) : ℝ :=
  let u := assemble b (remainingWhite m x)
  A.A u u u - ∑ i : Fin n, if i.val < m then 0 else 3 * A.A u (b i.val) (b i.val)

/-- The centered finite Gaussian polynomial retaining the cubic terms with
at least one leg in the selected white subspace. -/
def finiteResetCubic (m : ℕ) (x : Fin n → ℝ) : ℝ :=
  centeredCubic A b x - remainingCubic A b m x

private theorem assemble_continuous : Continuous (assemble b (n := n)) := by
  unfold assemble
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

private theorem remainingWhite_continuous (m : ℕ) : Continuous (remainingWhite (n := n) m) := by
  apply continuous_pi
  intro i
  by_cases hi : i.val < m
  · simpa only [remainingWhite, ite_eq_left hi] using
      (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℝ)))
  · simpa only [remainingWhite, ite_eq_right hi] using
      (continuous_apply i : Continuous (fun x : Fin n → ℝ => x i))

private theorem centeredCubic_continuous : Continuous (centeredCubic A b (n := n)) := by
  unfold centeredCubic
  have hu := assemble_continuous b (n := n)
  refine (((A.A.continuous.comp hu).clm_apply hu).clm_apply hu).sub ?_
  apply continuous_finsetSum
  intro i _
  exact (((A.A.continuous.comp hu).clm_apply continuous_const).clm_apply
    continuous_const).const_mul 3

private theorem remainingCubic_continuous (m : ℕ) : Continuous (remainingCubic A b (n := n) m) := by
  unfold remainingCubic
  have hu := (assemble_continuous b (n := n)).comp (remainingWhite_continuous (n := n) m)
  refine (((A.A.continuous.comp hu).clm_apply hu).clm_apply hu).sub ?_
  apply continuous_finsetSum
  intro i _
  by_cases hi : i.val < m
  · simp only [ite_eq_left hi]
    exact continuous_const
  · simp only [ite_eq_right hi]
    exact (((A.A.continuous.comp hu).clm_apply continuous_const).clm_apply
      continuous_const).const_mul 3

theorem finiteResetCubic_measurable (m : ℕ) : Measurable (finiteResetCubic A b (n := n) m) :=
  ((centeredCubic_continuous A b).sub (remainingCubic_continuous A b m)).measurable

private theorem centeredCubic_increment (x y : Fin n → ℝ) :
    centeredCubic A b (x+y) - centeredCubic A b x =
      (A.form (assemble b y)).poly b n x := by
  let u := assemble b x
  let d := assemble b y
  have hc : assemble b (x+y) = u+d := assemble_add b x y
  let trace (z : realFrameSpace) := ∑ i : Fin n, 3 * A.A z (b i.val) (b i.val)
  have ht : trace (u+d) = trace u + trace d := by
    simp only [trace, map_add, add_apply, mul_add, Finset.sum_add_distrib]
  have hpoly : (A.form d).poly b n x =
      3 * A.A d u u + 3 * A.A d d u + A.A d d d - trace d :=
    (A.form d).poly_eq b x
  have hcalc :
      A.A (u+d) (u+d) (u+d) - trace (u+d) - (A.A u u u - trace u) =
      3 * A.A d u u + 3 * A.A d d u + A.A d d d - trace d := by
    exact (congrArg₂ (fun e t : ℝ => e - t - (A.A u u u - trace u))
      (A.expand u d) ht).trans (by ring)
  exact (congrArg (fun v => A.A v v v - trace v - (A.A u u u - trace u)) hc).trans
    (hcalc.trans hpoly.symm)

/-- A shift supported on the white subspace has the full physical Wick
difference. Its complementary cubic is unchanged at every finite truncation. -/
theorem finiteResetCubic_increment (m : ℕ) (x y : Fin n → ℝ)
    (hy : ∀ i : Fin n, m ≤ i.val → y i = 0) :
    finiteResetCubic A b m (x+y) - finiteResetCubic A b m x =
      (A.form (assemble b y)).poly b n x := by
  have hr : remainingWhite m (x+y) = remainingWhite m x := by
    funext i
    by_cases hi : i.val < m
    · simp [remainingWhite, hi]
    · simp [remainingWhite, hi, hy i (Nat.le_of_not_gt hi)]
  unfold finiteResetCubic
  have hc : remainingCubic A b m (x+y) = remainingCubic A b m x := by
    simp only [remainingCubic, hr]
  rw [hc, sub_sub_sub_cancel_right, centeredCubic_increment]

/-- On each finite Gaussian cylinder, conjugation by the projected cubic
gives the exact finite physical cut phase for a shift in the selected span. -/
theorem finiteResetCubic_conjugation {H : Hilbert} (S : Sectors H)
    {f : Amp} (hf : Amplitude f) (m : ℕ)
    (hs : ∀ i : Fin n, m ≤ i.val → readout b n (shift f) i = 0)
    (hcomplete : project b n (shift f) = shift f) (v : H.E) :
    let C := S.cylinder b (finiteResetCubic_measurable A b (n := n) m)
    C (-1 / c.hbar) (S.displacement f (C (1 / c.hbar) v)) =
      S.displacement f ((A.form (shift f)).step S b (-1 / c.hbar) n v) := by
  dsimp only
  rw [S.cylinder_apply, S.joint_translate b hf (bb_comp (waveBB _) (finiteResetCubic_measurable A b m))]
  apply congrArg (S.displacement f)
  let y := readout b n (shift f)
  have hm : Measurable (fun x : Fin n → ℝ => x + y) := by fun_prop
  have hF := finiteResetCubic_measurable A b (n := n) m
  have he (x : Fin n → ℝ) :
      finiteResetCubic A b m (x+y) - finiteResetCubic A b m x =
        (A.form (shift f)).poly b n x := by
    rw [finiteResetCubic_increment A b m x y hs]
    change (A.form (project b n (shift f))).poly b n x = _
    rw [hcomplete]
  rw [S.cylinder_apply]
  change (S.joint b n).bounded (wave (-1/c.hbar) ∘ (finiteResetCubic A b m ∘ fun x => x+y))
      ((S.joint b n).bounded (wave (1 / c.hbar) ∘ finiteResetCubic A b m) v) = _
  rw [boundedMul _ (bb_comp (waveBB _) (hF.comp hm)) (bb_comp (waveBB _) hF)]
  unfold WickForm.step
  congr 2
  funext x
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [show (1/c.hbar : ℝ) = -(-1/c.hbar) by ring, ← he]
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end QG.Scalar.Laboratory
