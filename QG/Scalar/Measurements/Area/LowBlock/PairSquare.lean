import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickIntertwining
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPairDilation

/-! Bounds for the two free white slots. The same norm controls
the full Gaussian quadratic and its projection errors. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open ScalarModel Boson Boson.Removal
open private linear_square_eq from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickIntertwining
open private firstLeg_apply integral_firstLeg from QG.Boson.Removal.Spin

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hilbert--Schmidt bound, measured in the assigned white basis. -/
structure SquareBound (b : HilbertBasis ℕ ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  summable : Summable (fun p : ℕ × ℕ => B (b p.1) (b p.2) ^ 2)
  cost : (∑' p : ℕ × ℕ, B (b p.1) (b p.2) ^ 2) ≤ R ^ 2

namespace SquareBound

variable {b : HilbertBasis ℕ ℝ E} {A B : E →L[ℝ] E →L[ℝ] ℝ} {r s : ℝ}

theorem mono (h : SquareBound b A r) (hrs : r ≤ s) : SquareBound b A s :=
  ⟨h.nonneg.trans hrs,h.summable,h.cost.trans (pow_le_pow_left₀ h.nonneg hrs 2)⟩

theorem flip (h : SquareBound b A r) : SquareBound b A.flip r := by
  let e := Equiv.prodComm ℕ ℕ
  exact ⟨h.nonneg, e.summable_iff.mpr h.summable,
    (e.tsum_eq (fun p => A (b p.1) (b p.2)^2)).le.trans h.cost⟩

theorem smul (h : SquareBound b A r) (x : ℝ) : SquareBound b (x • A) (|x| * r) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg, ?_, ?_⟩
  · simp only [smul_apply, smul_eq_mul, mul_pow]
    exact h.summable.mul_left _
  · simp only [smul_apply, smul_eq_mul, mul_pow, tsum_mul_left, sq_abs]
    exact mul_le_mul_of_nonneg_left h.cost (sq_nonneg _)

private theorem finite_norm (b : HilbertBasis ℕ ℝ E) (A : E →L[ℝ] E →L[ℝ] ℝ) (I : Finset (ℕ × ℕ)) :
    ‖(WithLp.toLp 2 fun p : I => A (b p.val.1) (b p.val.2) : EuclideanSpace ℝ I)‖^2 =
      ∑ p ∈ I, A (b p.1) (b p.2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,Finset.univ_eq_attach]
  exact Finset.sum_attach I (fun p => A (b p.1) (b p.2)^2)

private theorem finite (h : SquareBound b A r) (I : Finset (ℕ × ℕ)) :
    ‖(WithLp.toLp 2 fun p : I => A (b p.val.1) (b p.val.2) : EuclideanSpace ℝ I)‖ ≤ r := by
  apply (sq_le_sq₀ (norm_nonneg _) h.nonneg).mp
  rw [finite_norm]
  exact (h.summable.sum_le_tsum I (fun _ _ => sq_nonneg _)).trans h.cost

theorem add (h : SquareBound b A r) (g : SquareBound b B s) : SquareBound b (A+B) (r+s) := by
  have hI (I : Finset (ℕ × ℕ)) : ∑ p ∈ I, (A+B) (b p.1) (b p.2) ^ 2 ≤ (r+s)^2 := by
    rw [← finite_norm]
    apply pow_le_pow_left₀ (norm_nonneg _)
    let v (D : E →L[ℝ] E →L[ℝ] ℝ) : EuclideanSpace ℝ I := WithLp.toLp 2 fun p => D (b p.val.1) (b p.val.2)
    exact (norm_add_le (v A) (v B)).trans (add_le_add (h.finite I) (g.finite I))
  exact ⟨add_nonneg h.nonneg g.nonneg,summable_of_sum_le (fun _ => sq_nonneg _) hI,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hI⟩

theorem sub (h : SquareBound b A r) (g : SquareBound b B s) : SquareBound b (A-B) (r+s) := by
  have he : A - B = A + (-1 : ℝ) • B := by
    ext u v
    change A u v - B u v = A u v + -1 * B u v
    ring
  rw [he]
  simpa only [abs_neg,abs_one,one_mul] using h.add (g.smul (-1))

variable [CompleteSpace E]

theorem right (h : SquareBound b A r) (Q : E →L[ℝ] E)
    (hQ : ‖Q‖ ≤ s) : SquareBound b (A.bilinearComp (ContinuousLinearMap.id ℝ _) Q) (s*r) := by
  let F (i j : ℕ) := A (b i) (b j) ^ 2
  let G (i j : ℕ) := A (b i) (Q (b j)) ^ 2
  have hs₀ := (norm_nonneg Q).trans hQ
  have hs : Summable (fun p : ℕ × ℕ => F p.1 p.2) := h.summable
  have hr (i : ℕ) : Summable (G i) := (linear_square ((A (b i)).comp Q) b).1
  have hrow (i : ℕ) : (∑' j, G i j) ≤ s^2 * ∑' j, F i j := by
    have hcomp : ‖(A (b i)).comp Q‖ ≤ s * ‖A (b i)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by rw [mul_comm s]; exact mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
    calc
      _ = ‖(A (b i)).comp Q‖^2 := linear_square_eq b _
      _ ≤ (s * ‖A (b i)‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hcomp 2
      _ = _ := by rw [mul_pow, ← linear_square_eq b (A (b i))]
  have hDom := hs.prod.mul_left (s^2)
  have hsum := hDom.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) hrow
  have hG : Summable (fun p : ℕ × ℕ => G p.1 p.2) :=
    (summable_prod_of_nonneg (fun p : ℕ × ℕ => sq_nonneg (A (b p.1) (Q (b p.2))))).mpr ⟨hr,hsum⟩
  refine ⟨mul_nonneg hs₀ h.nonneg,hG,?_⟩
  change (∑' p : ℕ × ℕ, G p.1 p.2) ≤ _
  rw [hG.tsum_prod' hr, mul_pow]
  refine (hsum.tsum_le_tsum hrow hDom).trans ?_
  rw [tsum_mul_left, ← hs.tsum_prod' hs.prod_factor]
  exact mul_le_mul_of_nonneg_left h.cost (sq_nonneg _)

theorem comp (h : SquareBound b A r) {P Q : E →L[ℝ] E}
    {t : ℝ} (hP : ‖P‖ ≤ s) (hQ : ‖Q‖ ≤ t) :
    SquareBound b (A.bilinearComp P Q) (s*(t*r)) :=
  (((h.right Q hQ).flip.right P hP).flip)

theorem opNorm (h : SquareBound b A r) : ‖A‖ ≤ r := by
  have hA := h.flip
  let F (i : ℕ) := ‖A.flip (b i)‖^2
  have hF (i : ℕ) : (∑' j, A.flip (b i) (b j) ^ 2) = F i := linear_square_eq b _
  have hsum : Summable F := by
    rw [← funext hF]
    exact hA.summable.prod
  have hcost : (∑' i, F i) ≤ r^2 := by
    rw [← funext hF, ← hA.summable.tsum_prod' hA.summable.prod_factor]
    exact hA.cost
  refine ContinuousLinearMap.opNorm_le_bound _ h.nonneg fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.nonneg (norm_nonneg _))).mp
  rw [← linear_square_eq b (A x), mul_pow]
  have hle (i : ℕ) : A x (b i) ^ 2 ≤ F i * ‖x‖ ^ 2 := by
    simpa only [F, mul_pow, Real.norm_eq_abs, sq_abs, ContinuousLinearMap.flip_apply] using
      pow_le_pow_left₀ (norm_nonneg _) ((A.flip (b i)).le_opNorm x) 2
  refine ((linear_square (A x) b).1.tsum_le_tsum hle (hsum.mul_right _)).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hcost (sq_nonneg _)

omit [CompleteSpace E] in
theorem congr {C : E →L[ℝ] E →L[ℝ] ℝ} (h : SquareBound b A r)
    (he : ∀ u v, A u v = C u v) : SquareBound b C r :=
  (show A = C by ext u v; exact he u v) ▸ h

theorem apply_le (h : SquareBound b A r) (x : E) : ‖A x‖ ≤ r * ‖x‖ :=
  (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right h.opNorm (norm_nonneg _))

end SquareBound

end

theorem plane_bessel (b : WhiteBasis) {F : MomentumPair → ℂ} (hF : MemLp F 2 volume)
    (a d : Component) :
    let Z (ij : ℕ × ℕ) := ∫ p, F p * frameRep (b ij.1) p.1 a * frameRep (b ij.2) p.2 d
    Summable (fun ij => ‖Z ij‖^2) ∧ (∑' ij, ‖Z ij‖^2) ≤ ∫ p, ‖F p‖^2 := by
  let K (k : Shell 3) := F (k 1,k 2)
  let f : Amp := fun _ _ => 1
  have he : firstLeg sc K f = F := by
    funext p
    rw [firstLeg_apply]
    exact mul_one _
  have h := spinTriple_hs_of_firstLeg sc a d (frame_real b)
    (show MemLp (firstLeg sc K f) 2 volume by rw [he]; exact hF)
  simp only [← integral_firstLeg, he] at h
  exact h

/-- The sum of an arbitrary finite family of spin kernels has the square
bound given by Cauchy--Schwarz on the spin index and plane Bessel. -/
theorem square_of_planes {ι : Type} [Fintype ι] (b : WhiteBasis)
    {A : WhiteBilinear} {R : ℝ} (hR : 0 ≤ R) (F : ι → MomentumPair → ℂ)
    (a d : ι → Component)
    (hF : ∀ i, MemLp (F i) 2 volume ∧ (∫ p, ‖F i p‖^2) ≤ R^2)
    (hA : ∀ u v : realFrameSpace, A u v =
      ∑ i, (∫ p : MomentumPair, F i p * frameRep u p.1 (a i) * frameRep v p.2 (d i)).re) :
    SquareBound b A ((Fintype.card ι : ℝ) * R) := by
  let N : ℝ := Fintype.card ι
  let Z (i : ι) (p : ℕ × ℕ) :=
    ∫ x, F i x * frameRep (b p.1) x.1 (a i) * frameRep (b p.2) x.2 (d i)
  have hz (i : ι) : Summable (fun p => ‖Z i p‖^2) ∧ (∑' p, ‖Z i p‖^2) ≤ R^2 := by
    have h := plane_bessel b (hF i).1 (a i) (d i)
    exact ⟨h.1,h.2.trans (hF i).2⟩
  have le (p : ℕ × ℕ) : A (b p.1) (b p.2)^2 ≤ N * ∑ i, ‖Z i p‖^2 := by
    have hh : |A (b p.1) (b p.2)| ≤ ∑ i, ‖Z i p‖ := by
      rw [hA, ← Complex.re_sum]
      exact (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
    refine (show A (b p.1) (b p.2)^2 ≤ (∑ i, ‖Z i p‖)^2 by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2).trans ?_
    simpa [N] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : ι => (1 : ℝ)) (fun i => ‖Z i p‖)
  have hsum : Summable (fun p => N * ∑ i, ‖Z i p‖^2) :=
    (summable_sum fun i _ => (hz i).1).mul_left N
  have hs := hsum.of_nonneg_of_le (fun _ => sq_nonneg _) le
  refine ⟨by positivity,hs,(hs.tsum_le_tsum le hsum).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun i _ => (hz i).1)]
  have hb : (∑ i, ∑' p, ‖Z i p‖^2) ≤ ∑ _ : ι, R^2 := Finset.sum_le_sum fun i _ => (hz i).2
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by simp [N]; ring)

end QG.Scalar.Measurements.Area.LowBlock
