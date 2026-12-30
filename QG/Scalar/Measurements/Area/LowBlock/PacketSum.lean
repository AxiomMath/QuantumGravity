import QG.Scalar.Measurements.Area.LowBlock.Balance

/-! Physical controls on a restricted linear combination of the shell
packets and exact collapse of the disjoint diagonal. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open ScalarModel ScalarModel.BH ScalarModel.Null Boson Barriers QG.Scalar.Laboratory Exterior Synthesis
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

variable {c : Constants} {R L : ℝ} {d M : ℕ} {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem square_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : HilbertBasis ℕ ℝ E} (F : ι → E →L[ℝ] E →L[ℝ] ℝ) (r : ι → ℝ)
    (h : ∀ p, SquareBound b (F p) (r p)) (s : Finset ι) :
    SquareBound b (∑ p ∈ s, F p) (∑ p ∈ s, r p) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨le_rfl,?_,?_⟩ <;> simp
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp,Finset.sum_insert hp]
    exact (h p).add ih

private theorem square_assemble {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : HilbertBasis ℕ ℝ E} (F : ι → E →L[ℝ] E →L[ℝ] ℝ) (v : ι → ℝ)
    {δ : ℝ} (h : ∀ p, SquareBound b (F p) δ) (hv : ∀ p, |v p| ≤ 1)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (he : ∀ x y, (∑ p, v p * F p x y) = B x y) :
    SquareBound b B ((Fintype.card ι : ℝ)*δ) := by
  have hf (p) : SquareBound b (v p • F p) δ := ((h p).smul (v p)).mono
    (mul_le_of_le_one_left (h p).nonneg (hv p))
  have hs := square_sum _ _ hf Finset.univ
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  refine hs.congr fun x y => ?_
  simpa only [_root_.sum_apply,smul_apply,smul_eq_mul] using he x y

variable {a : Shear c} {t t' : ι → ℝ}

theorem packetSum_mask (a : Shear c) (hL : 0 < L) (b : ∀ p, BandScale a.cut L R (t p))
    (v : ι → ℝ) (m : CartIndex d) (x y : realFrameSpace) :
    scaledKernel a hL (packetSum b v none m) (whiteInfraredCut (lowRadius R) x)
        (whiteInfraredCut (lowRadius R) y) = scaledKernel a hL (packetSum b v none m) x y := by
  simp only [scaledKernel_apply,packetSum,slot_scaledShear_assemble_left]
  exact Finset.sum_congr rfl fun p _ => congrArg (v p * ·)
    ((shellLeg_markedBand (b p).pos m).mask (a := a) (b p) x y)

theorem packetSum_cross (a : Shear c) (hL : 0 < L) (b : ∀ p, BandScale a.cut L R (t p))
    (v : ι → ℝ) (hv : ∀ p, |v p| ≤ 1) (m : CartIndex d)
    (B : WhiteBasis) (P Q : realFrameSpace →L[ℝ] realFrameSpace) {δ : ℝ}
    (h : ∀ p, SquareBound B
      ((scaledKernel a hL (shellLeg (b p).pos none m)).bilinearComp P Q) δ) :
    SquareBound B ((scaledKernel a hL (packetSum b v none m)).bilinearComp P Q)
      ((Fintype.card ι : ℝ)*δ) :=
  square_assemble _ v h hv _ (fun x y =>
    (slot_scaledShear_assemble_left a hL (fun p => shellLeg (b p).pos none m) v (P x) (Q y)).symm)

theorem packetSum_norm {cut : ShearCut} (b : ∀ p, BandScale cut L R (t p)) (v : ι → ℝ)
    (o : Option Component) (m : CartIndex d) {Z H : ℝ} (hv : ∀ p, |v p| ≤ Z)
    (h : ∀ p, ‖shellLeg (b p).pos o m‖ ≤ H) :
    ‖packetSum b v o m‖ ≤ (Fintype.card ι : ℝ)*H*Z := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, H*Z := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_smul,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul (h p) (hv p) (abs_nonneg _) ((norm_nonneg _).trans (h p))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

private theorem disjoint_shear {t t' : ℝ} (a : Shear c) (hL : 0 < L)
    (b : BandScale a.cut L R t) (b' : BandScale a.cut L R t')
    (h : ∀ x, bandBox R t x → ¬bandCore t' x)
    (m : CartIndex d) (o : Option Component) (n : CartIndex d) (z : realFrameSpace) :
    scaledShear a hL (shellLeg b.pos none m) (shellLeg b'.pos o n) z = 0 := by
  rw [← slot_shearVector_inner,
    (shellLeg_markedBand b.pos m).disjoint (a := a) b (shellLeg_inBand b'.pos o n) h,
    inner_zero_left]

theorem packetSum_disjoint (a : Shear c) (hL : 0 < L) (b : ∀ p, BandScale a.cut L R (t p))
    (b' : ∀ p, BandScale a.cut L R (t' p)) (h : ∀ p q x, bandBox R (t p) x → ¬bandCore (t' q) x)
    (v w : ι → ℝ) (m : CartIndex d) (o : Option Component) (n : CartIndex d) :
    scaledShearVector a hL (packetSum b v none m) (packetSum b' w o n) = 0 := by
  apply ext_inner_right ℝ
  intro z
  simp only [slot_shearVector_inner,packetSum,slot_scaledShear_assemble_left,
    slot_scaledShear_assemble_middle,fun p q => disjoint_shear a hL (b p) (b' q) (h p q) m o n z,
    mul_zero,Finset.sum_const_zero,inner_zero_left]

theorem packetSum_diagonal (a : Shear c) (hL : 0 < L) (b : ∀ p, BandScale a.cut L R (t p))
    (h : ∀ p q, p ≠ q → ∀ x, bandBox R (t p) x → ¬bandCore (t q) x)
    (v w : ι → ℝ) (m : CartIndex d) (o : Option Component) (n : CartIndex d) (z : realFrameSpace) :
    scaledShear a hL (packetSum b v none m) (packetSum b (fun p => v p * w p) o n) z =
      ∑ p, (v p)^2 * (w p * scaledShear a hL (shellLeg (b p).pos none m)
        (shellLeg (b p).pos o n) z) := by
  rw [packetSum,packetSum,slot_scaledShear_assemble_left]
  simp_rw [slot_scaledShear_assemble_middle]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single p]
  · ring
  · intro q _ hq
    rw [disjoint_shear a hL (b p) (b q) (h p q hq.symm),mul_zero]
  · simp

end QG.Scalar.Measurements.Area.LowBlock
