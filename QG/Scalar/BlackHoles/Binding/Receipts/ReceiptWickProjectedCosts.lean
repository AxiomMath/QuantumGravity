import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickUniformCosts
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptGaussianBudget
import QG.Scalar.Laboratory.Resets.ChangedWickCovariance

/-! Finite tensor contractions in the original white basis for the receipt. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace QG.Scalar.Binding.ReceiptWickProjectedCosts

open ScalarModel ScalarModel.BH ScalarModel.BH.Body ScalarModel.Null Boson Boson.Removal
open ReceiptWhiteProjection (whiteSpan)
open ReceiptWickUniformCosts (incidentLower incidentUpper)
open ReceiptCubicSquare (difference)
open ReceiptMemoryRead (unitPrice resolution_law)
open ReceiptOccupationCovariance (occupationProb)
open ReceiptCoherentVariance (reducedLaw_eq_resolution)
open QG.Witness QG.Recognition
open QG.Scalar.Laboratory (wickReadMap wickPullback wickTrace)
open private whiteVector frameRep_sum from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWhiteProjection
open private negative_whiteAxis from QG.Scalar.Geometry.Normalization.RecenterShear
open private incidentLower_pos menu_quadrature_support from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickUniformCosts
open private occupation_price_eq from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptMemoryRead
open private physicalLength_pos from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFrame
open private cubicSum cubicSum_eq cubicSum_tendsto from QG.Scalar.Laboratory.Resets.CubicGaussianExhaustion

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

section Hilbert

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private theorem linear_parseval (b : HilbertBasis ℕ ℝ X) (f : X →L[ℝ] ℝ) :
    HasSum (fun i => f (b i) ^ 2) (‖f‖ ^ 2) := by
  let v := (InnerProductSpace.toDual ℝ X).symm f
  have hn : ‖v‖ = ‖f‖ := (InnerProductSpace.toDual ℝ X).symm.norm_map f
  have h := b.hasSum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq, hn] at h
  apply h.congr_fun
  intro i
  have hEval : ⟪v, b i⟫_ℝ = f (b i) := InnerProductSpace.toDual_symm_apply
  rw [show ⟪b i, v⟫_ℝ = f (b i) from (real_inner_comm _ _).trans hEval, hEval, pow_two]

private theorem finite_linear_contraction (b : HilbertBasis ℕ ℝ X) (f : X →L[ℝ] ℝ)
    (U : X →L[ℝ] X) (hU : ‖U‖ ≤ 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, f (U (b i)) ^ 2) ≤ ∑' i, f (b i) ^ 2 := by
  have hcomp := linear_parseval b (f.comp U)
  have hf := linear_parseval b f
  calc
    _ ≤ ‖f.comp U‖ ^ 2 := by
      rw [← hcomp.tsum_eq]
      exact hcomp.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    _ ≤ ‖f‖ ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact (ContinuousLinearMap.opNorm_comp_le f U).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hU (norm_nonneg f))
    _ = _ := hf.tsum_eq.symm

private theorem finite_pair_contractions (b : HilbertBasis ℕ ℝ X)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (V U : X →L[ℝ] X) (hV : ‖V‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    (hs : Summable (fun p : ℕ × ℕ => B (b p.1) (b p.2) ^ 2)) (n : ℕ) :
    (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, B (V (b j)) (U (b k)) ^ 2) ≤
      ∑' p : ℕ × ℕ, B (b p.1) (b p.2) ^ 2 := by
  let f (p : ℕ × ℕ) := B (b p.2) (b p.1) ^ 2
  have hswap : Summable f := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs
  calc
    _ ≤ ∑ j ∈ Finset.range n, ∑' k, B (V (b j)) (b k) ^ 2 :=
      Finset.sum_le_sum fun j _ => finite_linear_contraction b (B (V (b j))) U hU n
    _ = ∑' k, ∑ j ∈ Finset.range n, B (V (b j)) (b k) ^ 2 :=
      (Summable.tsum_finsetSum fun j _ => (linear_parseval b (B (V (b j)))).summable).symm
    _ ≤ ∑' k, ∑' j, f (k, j) := by
      have h (k : ℕ) : (∑ j ∈ Finset.range n, B (V (b j)) (b k) ^ 2) ≤ ∑' j, f (k, j) :=
        finite_linear_contraction b (B.flip (b k)) V hV n
      exact (Summable.of_nonneg_of_le (fun k => Finset.sum_nonneg (fun j _ => sq_nonneg _))
        h hswap.prod).tsum_le_tsum h hswap.prod
    _ = ∑' p : ℕ × ℕ, f p := (hswap.tsum_prod' hswap.prod_factor).symm
    _ = _ := (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => B (b p.1) (b p.2) ^ 2)

private theorem projected_linear_square (b : HilbertBasis ℕ ℝ X) (f : X →L[ℝ] ℝ)
    (E : Submodule ℝ X) [FiniteDimensional ℝ E] [E.HasOrthogonalProjection] (n : ℕ) :
    (∑ i ∈ Finset.range n, f (E.starProjection (b i)) ^ 2) ≤
      ∑ j, f ((stdOrthonormalBasis ℝ E j : E) : X) ^ 2 := by
  let v := (InnerProductSpace.toDual ℝ X).symm f
  let e := stdOrthonormalBasis ℝ E
  have hEval (i : ℕ) : f (E.starProjection (b i)) = ⟪b i, E.starProjection v⟫_ℝ := by
    have hf : ⟪v, E.starProjection (b i)⟫_ℝ = f (E.starProjection (b i)) :=
      InnerProductSpace.toDual_symm_apply
    rw [← hf, ← E.inner_starProjection_left_eq_right, real_inner_comm]
  simp_rw [hEval]
  calc
    _ ≤ ‖E.starProjection v‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        b.orthonormal.sum_inner_products_le (s := Finset.range n) (E.starProjection v)
    _ = ∑ j, ‖⟪e j, E.orthogonalProjectionOnto v⟫_ℝ‖ ^ 2 :=
      (e.sum_sq_norm_inner_right (E.orthogonalProjectionOnto v)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have hf : ⟪v, (e j : X)⟫_ℝ = f (e j) := InnerProductSpace.toDual_symm_apply
      rw [E.inner_orthogonalProjectionOnto_eq_of_mem_left (e j) v, real_inner_comm,
        hf, Real.norm_eq_abs, sq_abs]

private theorem finite_projected_first_slot (A : RealTrilinear X) (b : HilbertBasis ℕ ℝ X)
    (hs : ∀ d, Summable (fun p : ℕ × ℕ => A d (b p.1) (b p.2) ^ 2))
    (hs₁ : ∀ x y z, A x y z = A y x z) (hs₂ : ∀ x y z, A x y z = A x z y)
    (E : Submodule ℝ X) [FiniteDimensional ℝ E] [E.HasOrthogonalProjection]
    (V U : X →L[ℝ] X) (hV : ‖V‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hSlice : ∀ d ∈ E, (∑' p : ℕ × ℕ, A d (b p.1) (b p.2) ^ 2) ≤ (M * ‖d‖)^2)
    (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      A (E.starProjection (b i)) (V (b j)) (U (b k)) ^ 2) ≤ (Module.finrank ℝ E : ℝ) * M^2 := by
  let e := stdOrthonormalBasis ℝ E
  have hCycle (x y z : X) : A x y z = A y z x :=
    (hs₁ x y z).trans (hs₂ y x z)
  have hHead (j k : ℕ) :
      (∑ i ∈ Finset.range n, A (E.starProjection (b i)) (V (b j)) (U (b k)) ^ 2) ≤
        ∑ r, A (e r) (V (b j)) (U (b k)) ^ 2 := by
    simpa only [hCycle (E.starProjection _) (V (b j)) (U (b k)),
      hCycle (e _) (V (b j)) (U (b k))] using
      projected_linear_square b (A (V (b j)) (U (b k))) E n
  have hRetained (r : Fin (Module.finrank ℝ E)) :
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, A (e r) (V (b j)) (U (b k)) ^ 2) ≤ M^2 := by
    have hNorm : ‖((e r : E) : X)‖ = 1 := e.orthonormal.norm_eq_one r
    have h := finite_pair_contractions b (A (e r)) V U hV hU (hs (e r)) n
    exact h.trans (by simpa only [hNorm, mul_one] using hSlice (e r) (e r).property)
  calc
    _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n,
        A (E.starProjection (b i)) (V (b j)) (U (b k)) ^ 2 := by
      rw [Finset.sum_comm (s := Finset.range n) (t := Finset.range n)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ r,
        A (e r) (V (b j)) (U (b k)) ^ 2 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hHead j k
    _ = ∑ r, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, A (e r) (V (b j)) (U (b k)) ^ 2 := by
      calc
        _ = ∑ j ∈ Finset.range n, ∑ r, ∑ k ∈ Finset.range n, A (e r) (V (b j)) (U (b k)) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ ∑ _r : Fin (Module.finrank ℝ E), M^2 := Finset.sum_le_sum fun r _ => hRetained r
    _ = _ := by simp

private theorem sum_cube_rotate (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, f i j k) =
      ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f i j k := by
  calc
    _ = ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, f i j k :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- A finite prefix of the actual cubic difference costs at most the rank of
the removed projection times the uniform one-slot square bound, up to the
fixed factor for the three possible placements of a projected leg. -/
private theorem finite_projection_cube (A : RealTrilinear X) (b : HilbertBasis ℕ ℝ X)
    (hs : ∀ d, Summable (fun p : ℕ × ℕ => A d (b p.1) (b p.2) ^ 2))
    (hs₁ : ∀ x y z, A x y z = A y x z) (hs₂ : ∀ x y z, A x y z = A x z y)
    (E : Submodule ℝ X) [FiniteDimensional ℝ E] [E.HasOrthogonalProjection]
    {M : ℝ} (hSlice : ∀ d ∈ E, (∑' p : ℕ × ℕ, A d (b p.1) (b p.2) ^ 2) ≤ (M * ‖d‖)^2)
    (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (A (b i) (b j) (b k) - A (b i - E.starProjection (b i))
        (b j - E.starProjection (b j)) (b k - E.starProjection (b k))) ^ 2) ≤ 9 * (Module.finrank ℝ E : ℝ) * M^2 := by
  let P := E.starProjection
  let Q := (Eᗮ).starProjection
  let I := ContinuousLinearMap.id ℝ X
  let C := (Module.finrank ℝ E : ℝ) * M^2
  let F (i j k : ℕ) := A (P (b i)) (b j) (b k)
  let G (i j k : ℕ) := A (Q (b i)) (P (b j)) (b k)
  let J (i j k : ℕ) := A (Q (b i)) (Q (b j)) (P (b k))
  have hQ : ‖Q‖ ≤ 1 := (Eᗮ).starProjection_norm_le
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h₁ : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, F i j k ^ 2) ≤ C :=
    finite_projected_first_slot A b hs hs₁ hs₂ E I I hI hI hSlice n
  have hG (i j k : ℕ) : G i j k = A (P (b j)) (Q (b i)) (b k) := hs₁ _ _ _
  have h₂ : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, G i j k ^ 2) ≤ C := by
    simp only [hG]
    rw [Finset.sum_comm]
    exact finite_projected_first_slot A b hs hs₁ hs₂ E Q I hQ hI hSlice n
  have hJ (i j k : ℕ) : J i j k = A (P (b k)) (Q (b i)) (Q (b j)) :=
    (hs₂ _ _ _).trans (hs₁ _ _ _)
  have h₃ : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, J i j k ^ 2) ≤ C := by
    rw [sum_cube_rotate n (fun i j k => J i j k ^ 2)]
    simp only [hJ]
    exact finite_projected_first_slot A b hs hs₁ hs₂ E Q Q hQ hQ hSlice n
  have hComplement (v : X) : v - P v = Q v := by
    exact (sub_eq_iff_eq_add.mpr
      ((E.starProjection_add_starProjection_orthogonal v).symm.trans (add_comm _ _)))
  have hDiff (i j k : ℕ) : A (b i) (b j) (b k) -
      A (b i - P (b i)) (b j - P (b j)) (b k - P (b k)) = F i j k + G i j k + J i j k := by
    unfold F G J
    simp only [← hComplement, map_sub, sub_apply]
    ring
  have hPoint (i j k : ℕ) : (A (b i) (b j) (b k) -
      A (b i - P (b i)) (b j - P (b j)) (b k - P (b k))) ^ 2 ≤
      3 * (F i j k ^ 2 + G i j k ^ 2 + J i j k ^ 2) := by
    rw [hDiff]
    nlinarith [sq_nonneg (F i j k - G i j k), sq_nonneg (F i j k - J i j k),
      sq_nonneg (G i j k - J i j k)]
  calc
    _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        3 * (F i j k ^ 2 + G i j k ^ 2 + J i j k ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hPoint i j k
    _ ≤ _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      dsimp only [C] at h₁ h₂ h₃
      linarith

end Hilbert

section Tensor

variable {c : Constants}

/-- A covariance represented by finite Hilbert-space columns contributes its
trace after taking the square sum of any pair of contracted output legs.
The third input can range over a supported subspace without choosing a new
white basis. This also applies to a tensor with an exterior mask already
inserted in either of its retained legs. -/
theorem finite_covariance_contraction {ι : Type*} [Fintype ι]
    (B : RealTrilinear realFrameSpace) (b : WhiteBasis) {E : Submodule ℝ realFrameSpace}
    (d : ι → E) (V U : realFrameSpace →L[ℝ] realFrameSpace) (hV : ‖V‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    {C : ℝ} (hs : ∀ x : E, Summable (fun p : ℕ × ℕ => B x (b p.1) (b p.2) ^ 2))
    (hSlice : ∀ x : E, (∑' p : ℕ × ℕ, B x (b p.1) (b p.2) ^ 2) ≤ C * ‖x‖^2)
    (n : ℕ) :
    (∑ a, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, B (d a) (V (b j)) (U (b k)) ^ 2) ≤
      C * ∑ a, ‖d a‖ ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ =>
    (finite_pair_contractions b (B (d a)) V U hV hU (hs (d a)) n).trans (hSlice (d a))

/-- The exact centered covariance of two symmetric bilinear slices under a
finite Gaussian change of coordinates in the original white basis. -/
theorem finite_wick_covariance (b : WhiteBasis) {n : ℕ} (G : Fin n → Fin n → ℝ)
    (B D : realFrameSpace →L[ℝ] realFrameSpace →L[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u) (hD : ∀ u v, D u v = D v u) :
    let C (i j : Fin n) := B (b i.val) (b j.val)
    let E (i j : Fin n) := D (b i.val) (b j.val)
    let g (a : Fin n) := Boson.assemble b (fun i => G i a)
    (∫ x, (wickQuad C (wickReadMap G x) - wickTrace G C) *
      (wickQuad E (wickReadMap G x) - wickTrace G E) ∂gaussLaw 0) =
      2 * ∑ a, ∑ d, B (g a) (g d) * D (g a) (g d) := by
  let g (a : Fin n) := Boson.assemble b (fun i => G i a)
  let C (i j : Fin n) := B (b i.val) (b j.val)
  let E (i j : Fin n) := D (b i.val) (b j.val)
  have hPull (A : realFrameSpace →L[ℝ] realFrameSpace →L[ℝ] ℝ) (a d : Fin n) :
      wickPullback G (fun i j : Fin n => A (b i.val) (b j.val)) a d = A (g a) (g d) := by
    simp only [wickPullback, g, Boson.assemble, map_sum, sum_apply, map_smul,
      smul_apply, smul_eq_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change (∫ x, (wickQuad C (wickReadMap G x) - wickTrace G C) *
      (wickQuad E (wickReadMap G x) - wickTrace G E) ∂gaussLaw 0) =
    2 * ∑ a, ∑ d, B (g a) (g d) * D (g a) (g d)
  simp_rw [QG.Scalar.Laboratory.wickQuad_changed_eq, add_sub_cancel_right]
  rw [QG.Scalar.Laboratory.wickQuad_covariance _ _ (QG.Scalar.Laboratory.wickPullback_symmetric G C (fun i j => hB _ _))
    (QG.Scalar.Laboratory.wickPullback_symmetric G E (fun i j => hD _ _))]
  simp only [C, E, hPull]

/-- A prefix of the cubic difference costs at most nine times the rank of
the removed projection times the uniform one-slot square bound. -/
theorem finite_projected_difference_square (A : Shear c) (b : WhiteBasis)
    (E : Submodule ℝ realFrameSpace) [FiniteDimensional ℝ E] [E.HasOrthogonalProjection]
    {M : ℝ} (hSlice : ∀ d ∈ E, (∑' p : ℕ × ℕ, A.A d (b p.1) (b p.2) ^ 2) ≤ (M * ‖d‖)^2)
    (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      difference A E.starProjection (b i) (b j) (b k) ^ 2) ≤ 9 * (Module.finrank ℝ E : ℝ) * M^2 :=
  @finite_projection_cube realFrameSpace _ _ _ A.A b (fun d => (A.hs b d).1) A.swap₁ A.swap₂ E
    ‹FiniteDimensional ℝ E› ‹E.HasOrthogonalProjection› M hSlice n

end Tensor

section Receipt

open ReceiptWickModeCosts

variable {c : Constants} {F : Barrier} {R T a₀ a₁ : ℝ}

theorem caughtSpan_supported (L : Catch (receiptDesign (receiptMenu F) R) R T a₀ a₁)
    (H : Harmonics) (hR : 0 < R) {d : realFrameSpace} (hd : d ∈ whiteSpan L c H hR) :
    ∀ᵐ k ∂volume, ¬(incidentLower R / length c R ≤ ‖k‖ ∧
        ‖k‖ ≤ incidentUpper R / length c R) → frameRep d k = 0 := by
  classical
  let u := whiteVector L c H hR
  have hu (j : Fin L.count × Bool) : ∀ᵐ k ∂volume,
      ¬(incidentLower R / length c R ≤ ‖k‖ ∧ ‖k‖ ≤ incidentUpper R / length c R) →
      frameRep (u j) k = 0 := by
    have hAxis : ReceiptWhiteProjection.axis L c H j = -shiftAmp (quadrature L c H j) := by
      simpa only [ReceiptWhiteProjection.axis, quadrature, neg_neg] using
        congrArg Neg.neg (negative_whiteAxis (quadrature L c H j))
    have hRep : frameRep (u j) =ᵐ[volume] ReceiptWhiteProjection.axis L c H j :=
      realFrameOfAmp_rep _ (ReceiptWhiteProjection.axis_real L c H hR j)
    filter_upwards [hRep, shift_rep (quadrature_valid L c H hR j),
      menu_quadrature_support L H hR j] with k hrep hshift hs hOutside
    rw [hrep, hAxis, Pi.neg_apply, ← hshift, hs hOutside, neg_zero]
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hd
  rw [← ha]
  filter_upwards [frameRep_sum Finset.univ a u, eventually_all.mpr hu] with k hk hv hOutside
  rw [hk]
  simp only [Finset.sum_apply, Pi.smul_apply, fun j => hv j hOutside, smul_zero, Finset.sum_const_zero]

theorem caughtSpan_rank {s : Span F} (L : Catch s R T a₀ a₁) (H : Harmonics) (hR : 0 < R) :
    Module.finrank ℝ (whiteSpan L c H hR) ≤ 2 * L.count := by
  classical
  let u := whiteVector L c H hR
  let := Fintype.ofFinite (Set.range u)
  change Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ _
  exact (finrank_span_le_card (Set.range u)).trans (by
    rw [Set.toFinset_card]
    exact (Fintype.card_range_le u).trans (by simp [mul_comm]))

theorem caught_projected_difference_square (A : Shear c) :
    ∃ D : ℝ → ℝ, subpower atTop id D 0 ∧
      ∀ {F : Barrier} {R T a₀ a₁ : ℝ}
      (L : Catch (receiptDesign (receiptMenu F) R) R T a₀ a₁) (H : Harmonics) (hR : 0 < R)
      (b : WhiteBasis) (n : ℕ),
      let P := (whiteSpan L c H hR).starProjection
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        difference A P (b i) (b j) (b k) ^ 2) ≤ 18 * (L.count : ℝ) * (D R / length c R)^2 := by
  obtain ⟨D, _, hSub, hFlat⟩ := ReceiptWickUniformCosts.menu_annular_flattening A
  refine ⟨D, hSub, ?_⟩
  intro F R T a₀ a₁ L H hR b n
  let E := whiteSpan L c H hR
  have hSlice (d : realFrameSpace) (hd : d ∈ E) :=
    (hFlat hR d b (caughtSpan_supported L H hR hd)).1
  have hRank : (Module.finrank ℝ E : ℝ) ≤ 2 * (L.count : ℝ) := by
    exact_mod_cast caughtSpan_rank L H hR
  refine (finite_projected_difference_square A b E hSlice n).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRank (by norm_num))
    (sq_nonneg _)).trans_eq (by ring)

/-- The sum of squared coefficients over the full original white basis. -/
theorem caught_projected_difference_tsum (A : Shear c) :
    ∃ D : ℝ → ℝ, subpower atTop id D 0 ∧
      ∀ {F : Barrier} {R T a₀ a₁ : ℝ}
      (L : Catch (receiptDesign (receiptMenu F) R) R T a₀ a₁) (H : Harmonics) (hR : 0 < R)
      (b : WhiteBasis),
      let P := (whiteSpan L c H hR).starProjection
      (∑' p : ℕ × ℕ × ℕ, difference A P (b p.1) (b p.2.1) (b p.2.2) ^ 2) ≤
        18 * (L.count : ℝ) * (D R / length c R)^2 := by
  obtain ⟨D, hSub, hFinite⟩ := caught_projected_difference_square A
  refine ⟨D, hSub, ?_⟩
  intro F R T a₀ a₁ L H hR b
  let E := whiteSpan L c H hR
  let f (p : ℕ × ℕ × ℕ) := difference A E.starProjection (b p.1) (b p.2.1) (b p.2.2) ^ 2
  have hs : Summable f := ReceiptCubicSquare.summable_projectedDifference A b E
  apply le_of_tendsto (cubicSum_tendsto f hs)
  exact Eventually.of_forall fun n => by
    rw [cubicSum_eq, Finset.sum_product]
    simp_rw [Finset.sum_product]
    exact hFinite L H hR b n

/-- Variance-one Gaussian square mass of the full cubic gradient on each
original white cylinder, uniformly for all its finite prefixes. -/
theorem caught_projected_gradient_mass (A : Shear c) :
    ∃ D : ℝ → ℝ, subpower atTop id D 0 ∧
      ∀ {F : Barrier} {R T a₀ a₁ : ℝ}
      (L : Catch (receiptDesign (receiptMenu F) R) R T a₀ a₁) (H : Harmonics) (hR : 0 < R)
      (b : WhiteBasis) (n : ℕ),
      let P := (whiteSpan L c H hR).starProjection
      let C (i j k : Fin n) := difference A P (b i.val) (b j.val) (b k.val)
      (∑ i, ∫ x, (3 * wickQuad (C i) x)^2 ∂gaussLaw 0) ≤
        324 * (L.count : ℝ) * (D R / length c R)^2 := by
  obtain ⟨D, hSub, hFinite⟩ := caught_projected_difference_square A
  refine ⟨D, hSub, ?_⟩
  intro F R T a₀ a₁ L H hR b n
  let P := (whiteSpan L c H hR).starProjection
  let f (p : ℕ × ℕ × ℕ) := difference A P (b p.1) (b p.2.1) (b p.2.2) ^ 2
  calc
    _ = 18 * cubicSum f n := ReceiptWickGradient.finite_gradient_mass A b P n
    _ ≤ _ := by
      rw [cubicSum_eq, Finset.sum_product]
      simp_rw [Finset.sum_product]
      exact (mul_le_mul_of_nonneg_left (hFinite L H hR b n) (by norm_num)).trans_eq (by ring)

/-- A finite covariance factor on the actual caught span has the same weighted
comoving pair cost times its Hilbert trace. The Cartesian norms include both
removal weights and the indicated polynomial graph weight. -/
theorem caught_cartesian_covariance (A : Shear c) :
    ∃ D : ℕ → ℝ → ℝ, (∀ m, subpower atTop id (D m) 0) ∧
      ∀ {ι : Type} [Fintype ι] {F : Barrier} {R T a₀ a₁ : ℝ}
      (L : Catch (receiptDesign (receiptMenu F) R) R T a₀ a₁) (H : Harmonics) (hR : 0 < R)
      (d : ι → whiteSpan L c H hR),
      let U := dilationFrame (physicalLength_pos c hR)
      ∃ K : ι → Spins 3 → MomentumPair → ℂ,
        (∀ a u v, A.A (d a) (U u) (U v) =
          ∑ i : Spins 3, (∫ p, K a i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re) ∧
        (∀ a m i, MemLp (K a i) 2 volume ∧ MemLp (costPlane m (K a i)) 2 volume) ∧
        ∀ m (i : ι → Spins 3), (∑ a, ∫ p, ‖costPlane m (K a (i a)) p‖ ^ 2) ≤
          (D m R / length c R)^2 * ∑ a, ‖d a‖^2 := by
  classical
  obtain ⟨D, _, hSub, hPair⟩ := ReceiptWickUniformCosts.menu_annular_cartesian A
  refine ⟨D, hSub, ?_⟩
  intro ι _ F R T a₀ a₁ L H hR d
  choose K hEval hCost using fun a => hPair hR (d a) (caughtSpan_supported L H hR (d a).property)
  refine ⟨K, hEval, fun a m i => ⟨(hCost a m i).1, (hCost a m i).2.1⟩, ?_⟩
  intro m i
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => (hCost a m (i a)).2.2.trans_eq (by rw [mul_pow]; rfl)

private theorem unitPrice_floor {s : Span F} (L : Catch s R T a₀ a₁) (c : Constants)
    (hR : 0 < R) {δ : ℝ} (hδ : ∀ i : Fin L.count, δ ≤ (s.edges (L.address i).1).A)
    (i : Fin L.count) : c.mass * δ / R ≤ unitPrice L c i := by
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hδ i) (Real.sqrt_nonneg _)) hR.le

/-- A quadrature-normalized covariance trace is bounded by the actual
lower-edge occupation-energy price. A fixed positive floor gives the
trace in the scale of the number of rows plus radius times energy. -/
theorem covarianceTrace_of_occupation {s : Span F} (L : Catch s R T a₀ a₁) (c : Constants)
    (hR : 0 < R) {δ Cvac Cocc B trace : ℝ} (hδ : 0 < δ) (hCocc : 0 ≤ Cocc)
    (hEdge : ∀ i : Fin L.count, δ ≤ (s.edges (L.address i).1).A) (m : Fin L.count → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hTrace : trace ≤ Cvac * (L.count : ℝ) + Cocc * ∑ i, m i)
    (hBill : (∑ i, unitPrice L c i * m i) ≤ B) :
    trace ≤ Cvac * (L.count : ℝ) + Cocc * (R * B / (c.mass * δ)) := by
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hFloor : 0 < c.mass * δ / R := by positivity
  have hNumber : (c.mass * δ / R) * ∑ i, m i ≤ B := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (unitPrice_floor L c hR hEdge i) (hm i)).trans hBill
  have h := (le_div_iff₀ hFloor).mpr (by simpa only [mul_comm] using hNumber)
  rw [div_div_eq_mul_div, mul_comm B] at h
  exact hTrace.trans (add_le_add_right (mul_le_mul_of_nonneg_left h hCocc) _)

/-- The actual menu's certified lower price carries the radius-dependent
factor `1 / incidentLower R`. The fixed-floor estimate is available separately. -/
theorem menu_covarianceTrace_of_occupation
    (L : Catch (receiptDesign (receiptMenu F) R) R T a₀ a₁) (c : Constants) (hR : 0 < R)
    {Cvac Cocc B trace : ℝ} (hCocc : 0 ≤ Cocc)
    (m : Fin L.count → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hTrace : trace ≤ Cvac * (L.count : ℝ) + Cocc * ∑ i, m i)
    (hBill : (∑ i, unitPrice L c i * m i) ≤ B) :
    trace ≤ Cvac * (L.count : ℝ) + Cocc * (R * B / (c.mass * incidentLower R)) := by
  exact covarianceTrace_of_occupation L c hR (incidentLower_pos R) hCocc
    (fun i => (ReceiptWickUniformCosts.menu_edges F R (L.address i).1).1) m hm hTrace hBill

/-- The trace bound uses only the average energy bill over the label law.
The trace comparison itself holds almost everywhere in that law. -/
theorem average_covarianceTrace_of_occupation {Λ : Type*} [MeasurableSpace Λ]
    (μ : Measure Λ) [IsProbabilityMeasure μ] {s : Span F}
    (L : Catch s R T a₀ a₁) (c : Constants) (hR : 0 < R)
    {δ Cvac Cocc B : ℝ} (hδ : 0 < δ) (hCocc : 0 ≤ Cocc)
    (hEdge : ∀ i : Fin L.count, δ ≤ (s.edges (L.address i).1).A)
    (m : Fin L.count → Λ → ℝ) (t : Λ → ℝ)
    (hm : ∀ i, ∀ᵐ l ∂μ, 0 ≤ m i l) (hmInt : ∀ i, Integrable (m i) μ) (htInt : Integrable t μ)
    (hTrace : ∀ᵐ l ∂μ, t l ≤ Cvac * (L.count : ℝ) + Cocc * ∑ i, m i l)
    (hBill : (∫ l, ∑ i, unitPrice L c i * m i l ∂μ) ≤ B) :
    (∫ l, t l ∂μ) ≤ Cvac * (L.count : ℝ) + Cocc * (R * B / (c.mass * δ)) := by
  have hOcc : Integrable (fun l => ∑ i, m i l) μ :=
    integrable_finsetSum _ (fun i _ => hmInt i)
  have hAvgTrace := integral_mono_ae htInt ((integrable_const _).add (hOcc.const_mul Cocc)) hTrace
  simp only [Pi.add_apply] at hAvgTrace
  rw [integral_add (integrable_const _) (hOcc.const_mul Cocc)] at hAvgTrace
  simp only [integral_const_mul, integral_finsetSum _ (fun i _ => hmInt i)] at hAvgTrace
  simp only [integral_const, probReal_univ, one_smul] at hAvgTrace
  rw [integral_finsetSum _ (fun i _ => (hmInt i).const_mul (unitPrice L c i))] at hBill
  simp_rw [integral_const_mul] at hBill
  exact covarianceTrace_of_occupation L c hR hδ hCocc hEdge (fun i => ∫ l, m i l ∂μ)
    (fun i => integral_nonneg_of_ae (hm i)) hAvgTrace hBill

/-- Finite Wick coefficient cost with one covariance factor on the caught
span and an exterior mask supplied in the trilinear form. The scalar slice
bound and the quadrature-to-occupation trace comparison are explicit inputs. -/
theorem caught_exterior_covariance_of_occupation {ι : Type*} [Fintype ι]
    (L : Catch (receiptDesign (receiptMenu F) R) R T a₀ a₁) (H : Harmonics) (hR : 0 < R)
    (Aout : RealTrilinear realFrameSpace) (b : WhiteBasis)
    (d : ι → whiteSpan L c H hR)
    (V U : realFrameSpace →L[ℝ] realFrameSpace) (hV : ‖V‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    {C q δ Cvac Cocc B : ℝ} (hC : 0 ≤ C) (hq : 0 < q) (hδ : 0 < δ) (hCocc : 0 ≤ Cocc)
    (hEdge : ∀ i : Fin L.count, δ ≤ ((receiptDesign (receiptMenu F) R).edges (L.address i).1).A)
    (m : Fin L.count → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hTrace : (∑ a, ‖d a‖^2) ≤ Cvac * (L.count : ℝ) + Cocc * ∑ i, m i)
    (hBill : (∑ i, unitPrice L c i * m i) ≤ B)
    (hs : ∀ x : whiteSpan L c H hR, Summable (fun p : ℕ × ℕ => Aout x (b p.1) (b p.2) ^ 2))
    (hSlice : ∀ x : whiteSpan L c H hR,
      (∑' p : ℕ × ℕ, Aout x (b p.1) (b p.2) ^ 2) ≤ C / (q * R^2) * ‖x‖^2)
    (n : ℕ) :
    (∑ a, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, Aout (d a) (V (b j)) (U (b k)) ^ 2) ≤
      C / (q * R^2) * (Cvac * (L.count : ℝ) + Cocc * (R * B / (c.mass * δ))) := by
  exact (finite_covariance_contraction Aout b d V U hV hU hs hSlice n).trans
    (mul_le_mul_of_nonneg_left (covarianceTrace_of_occupation L c hR hδ hCocc hEdge m hm hTrace hBill)
      (div_nonneg hC (mul_nonneg hq.le (sq_nonneg _))))

/-- The first occupation moments used by the Gaussian covariance budget have
exactly the lower-edge price in the reduced memory law. -/
theorem reduced_firstMoment_of_occupation {x : Realized c} {s : Span F}
    {L : Catch s R T a₀ a₁} {H : Harmonics} (W : Swap x H L)
    (hR : 0 < R) {v : W.kit.H.E} {τ : State W.kit.equipment}
    (hτ : VectorInput W.kit.split.right.pull v τ) (m : Fin L.count → ℝ)
    (h₁ : ∀ i, HasSum (fun n => (n i : ℝ) * occupationProb W v n) (m i)) :
    (∫⁻ e, ENNReal.ofReal e ∂stateLaw τ W.kit.A) = ENNReal.ofReal (∑ i, unitPrice L c i * m i) := by
  have hp (i : Fin L.count) : 0 ≤ unitPrice L c i :=
    (by simpa only [mul_zero, zero_div] using (unitPrice_floor L c hR
      (δ := 0) (fun j => (sub_pos.mpr (s.edges (L.address j).1).inside.2).le) i))
  have hPrice (n : Fin L.count → ℕ) : 0 ≤ c.mass * L.charge n := by
    rw [occupation_price_eq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Nat.cast_nonneg _)
  have hs : HasSum (fun n => (c.mass * L.charge n) * occupationProb W v n)
      (∑ i, unitPrice L c i * m i) := by
    convert hasSum_sum (s := Finset.univ) (fun i _ => (h₁ i).mul_left (unitPrice L c i)) using 1
    funext n
    rw [occupation_price_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change HasSum (fun n => (c.mass * L.charge n) * ‖ReceiptMemoryRead.column W v n‖^2) _ at hs
  rw [reducedLaw_eq_resolution W hτ, resolution_law, lintegral_sum_measure, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hPrice n) (sq_nonneg _)) hs.summable]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

end Receipt

end QG.Scalar.Binding.ReceiptWickProjectedCosts
