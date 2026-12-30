import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShell
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonSobolev
import QG.Boson.TensorTests.Screen

/-! The first-slot shell comparison in the real white Hilbert tensor. -/

noncomputable section

open Filter MeasureTheory InnerProductSpace Set
open scoped BigOperators Classical ComplexConjugate ContDiff InnerProductSpace TensorProduct
open QG.ScalarModel QG.Boson QG.Boson.Labels QG.Recognition

namespace QG.Scalar.Evaporation.TerminalContractedShellMembership

open TerminalCompactLabels TerminalContractedShell TerminalMarkedKernel TerminalMarkedProjection
open QG.Boson.TensorTests (screenCoordinate measurable_screenCoordinate screenCoordinate_screen
  screenCoordinate_pair contDiffAt_screenCoordinate)
open private cartesian_inner_real spinProduct_inner packKernel_sub from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShell
open private tensor tensor_mem from QG.Boson.PlaneSquare
open private pure2_inner from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalMarkedKernel

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

/-- The closed real span of zero-shift multiplication labels supported in the region. -/
def multiplicationSpace (c : Constants) (region : Set Space3) : Submodule ℝ realFrameSpace :=
  (Submodule.span ℝ {u : realFrameSpace | ∃ l : Label,
    SliceSupport l.1 region ∧ SliceSupport l.2 region ∧
    shift (amplitude c.hbar l) = 0 ∧
    configuration u =ᵐ[volume] amplitude c.hbar l}).topologicalClosure

instance (c : Constants) (region : Set Space3) :
    (multiplicationSpace c region).HasOrthogonalProjection := by
  have hClosed : IsClosed (multiplicationSpace c region : Set realFrameSpace) :=
    Submodule.isClosed_topologicalClosure _
  let := hClosed.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The TT position and negative scalar momentum slots give a multiplication label. -/
def multiplicationTest (u : CauchyTests) : Label :=
  ((u.slice.1, 0), (0, -u.scalar))

private theorem multiplicationTest_zero (c : Constants) (u : CauchyTests) :
    shift (amplitude c.hbar (multiplicationTest u)) = 0 := by
  apply shift_zero_of_commuting c.quantum
  funext k a
  rcases a with ⟨i, j⟩ | a
  · change fourierSlice ((0, -u.scalar) : Slice) k (tt i j) = 0
    rw [fourierSlice_component]
    change transformSchwartz (0 : Test) k = 0
    simp
  · cases a
    change (‖k‖ : ℂ) * fourierSlice ((u.slice.1, 0) : Slice) k sc = 0
    rw [fourierSlice_component]
    change (‖k‖ : ℂ) * transformSchwartz (0 : Test) k = 0
    simp

/-- The exact white half-weights of the scalar and TT multiplication coordinates. -/
def whiteTestSpectrum (h : ℝ) (u : CauchyTests) (k : Space3) (a : Component) : ℂ :=
  fieldScale h * ((if a = sc then momentumWeight k else positionWeight k : ℝ) : ℂ) *
    fourierSlice u.slice k a

private theorem rotate_multiplicationTest (c : Constants) (u : CauchyTests) :
    rotateScalar (amplitude c.hbar (multiplicationTest u)) = whiteTestSpectrum c.hbar u := by
  rw [amplitude_eq_weighted c.quantum]
  funext k a
  rcases a with ⟨i, j⟩ | a
  · change (fieldScale c.hbar *
        ((positionWeight k : ℂ) * fourierSlice ((u.slice.1, 0) : Slice) k (tt i j) +
          Complex.I * ((momentumWeight k : ℂ) * fourierSlice ((0, -u.scalar) : Slice) k (tt i j)))) =
      fieldScale c.hbar * (positionWeight k : ℂ) * fourierSlice u.slice k (tt i j)
    simp only [fourierSlice_component]
    change fieldScale c.hbar *
        ((positionWeight k : ℂ) * transformSchwartz (u.slice.1.val i j) k +
          Complex.I * ((momentumWeight k : ℂ) * transformSchwartz (0 : Test) k)) =
      fieldScale c.hbar * (positionWeight k : ℂ) * transformSchwartz (u.slice.1.val i j) k
    simp [mul_assoc]
  · cases a
    simp only [rotateScalar, signAmp, undoScalar, ite_eq_left (show Sum.inr PUnit.unit = sc from rfl),
      neg_mul, neg_neg]
    change Complex.I * (fieldScale c.hbar *
        ((positionWeight k : ℂ) * fourierSlice ((u.slice.1, 0) : Slice) k sc +
          Complex.I * ((momentumWeight k : ℂ) * fourierSlice ((0, -u.scalar) : Slice) k sc))) =
      fieldScale c.hbar * (momentumWeight k : ℂ) * fourierSlice u.slice k sc
    simp only [fourierSlice_component]
    change Complex.I * (fieldScale c.hbar *
        ((positionWeight k : ℂ) * transformSchwartz (0 : Test) k +
          Complex.I * ((momentumWeight k : ℂ) * transformSchwartz (-u.scalar) k))) =
      fieldScale c.hbar * (momentumWeight k : ℂ) * transformSchwartz u.scalar k
    rw [map_zero, map_neg]
    change Complex.I * (fieldScale c.hbar *
      ((positionWeight k : ℂ) * 0 +
        Complex.I * ((momentumWeight k : ℂ) * -(transformSchwartz u.scalar k)))) =
      fieldScale c.hbar * (momentumWeight k : ℂ) * transformSchwartz u.scalar k
    linear_combination
      -(fieldScale c.hbar * (momentumWeight k : ℂ) * transformSchwartz u.scalar k) * Complex.I_sq

private theorem whiteTestSpectrum_real (c : Constants) (u : CauchyTests) :
    RealSection (whiteTestSpectrum c.hbar u) := by
  refine ⟨?_, EventuallyEq.of_eq ?_⟩
  · rw [← rotate_multiplicationTest c u]
    exact rotate_valid (amplitude_valid c.quantum _)
  · funext k a
    have h := congrFun (congrFun (fourierSlice_mate u.slice) k) a
    change conj (fourierSlice u.slice (-k) a) = _ at h
    simp only [realMate, whiteTestSpectrum, map_mul, Complex.conj_ofReal, fieldScale, map_inv₀, norm_neg,
      momentumWeight, positionWeight, h]

/-- The real white vector of the scalar and Cotton multiplication tests. -/
def whiteTestRow (c : Constants) (u : CauchyTests) : realFrameSpace :=
  realFrameOfAmp _ (whiteTestSpectrum_real c u)

theorem whiteTestRow_rep (c : Constants) (u : CauchyTests) :
    frameRep (whiteTestRow c u) =ᵐ[volume] whiteTestSpectrum c.hbar u :=
  realFrameOfAmp_rep _ _

theorem cutWhiteTestRow_mem (c : Constants) {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    {region : Set Space3} (hregion : tsupport (TerminalShellCut.shellCut C R) ⊆ region)
    (u : CauchyTests) : whiteTestRow c (u.cut hC hR) ∈ multiplicationSpace c region := by
  let v := u.cut hC hR
  have ht : ∀ i j, tsupport (v.slice.1.val i j) ⊆ region := by
    intro i j
    apply cottonTest_support
    intro a b
    exact (TerminalShellCut.cutWave_support C R (u.potential a b)).trans hregion
  have hs : tsupport v.scalar ⊆ region :=
    (TerminalShellCut.cutWave_support C R u.scalar).trans hregion
  apply Submodule.le_topologicalClosure _
  apply Submodule.subset_span
  refine ⟨multiplicationTest v, ⟨by simp [multiplicationTest], ht⟩, ⟨?_, by simp [multiplicationTest]⟩,
    multiplicationTest_zero c v, ?_⟩
  · change tsupport (⇑(-v.scalar) : Space3 → ℝ) ⊆ region
    change tsupport (-(⇑v.scalar : Space3 → ℝ)) ⊆ region
    rw [tsupport_neg]
    exact hs
  · apply (undo_congr (whiteTestRow_rep c v)).trans
    exact EventuallyEq.of_eq (by rw [← rotate_multiplicationTest c v, undo_rotate])

private theorem physicalKernel_spinProduct (b : WhiteBasis) (y z : realFrameSpace) :
    physicalKernel b (spinProduct y z) = pure2 y z := by
  apply (productHilbertBasis b).repr.injective
  ext i
  simp only [HilbertBasis.repr_apply_apply, productHilbertBasis_apply]
  calc
    _ = ⟪physicalKernel b (spinProduct y z), pure2 (b i.1) (b i.2)⟫_ℝ := real_inner_comm _ _
    _ = ⟪spinProduct y z, cartesianEmbedding b (pure2 (b i.1) (b i.2))⟫_ℝ :=
      (cartesianEmbedding b).toContinuousLinearMap.adjoint_inner_left _ _
    _ = ⟪y, b i.1⟫_ℝ * ⟪z, b i.2⟫_ℝ := by
      rw [cartesianEmbedding_basis, cartesian_inner_real, spinProduct_inner, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    _ = ⟪pure2 y z, pure2 (b i.1) (b i.2)⟫_ℝ := (pure2_inner _ _ _ _).symm
    _ = _ := real_inner_comm _ _

private theorem cartesianEmbedding_pure (b : WhiteBasis) (y z : realFrameSpace) :
    cartesianEmbedding b (pure2 y z) = spinProduct y z := by
  let U := cartesianEmbedding b (pure2 y z)
  let V := spinProduct y z
  have hU : ‖U‖ ^ 2 = ‖y‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [show ‖U‖ = ‖pure2 y z‖ from (cartesianEmbedding b).norm_map _,
      ← real_inner_self_eq_norm_sq, pure2_inner, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have hV : ‖V‖ ^ 2 = ‖y‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪spinProduct y z, spinProduct y z⟫_ℝ = _
    rw [cartesian_inner_real, spinProduct_inner, ← Complex.ofReal_mul, Complex.ofReal_re,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hUV : ⟪V, U⟫_ℝ = ‖U‖ ^ 2 := by
    rw [hU]
    change ⟪V, (cartesianEmbedding b).toContinuousLinearMap (pure2 y z)⟫_ℝ = _
    rw [← (cartesianEmbedding b).toContinuousLinearMap.adjoint_inner_left]
    change ⟪physicalKernel b (spinProduct y z), pure2 y z⟫_ℝ = _
    rw [physicalKernel_spinProduct, pure2_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  change U = V
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hh : ‖U - V‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_comm, hUV, hU, hV]
    ring
  exact sq_eq_zero_iff.mp hh

private theorem map2_pair (B C : realFrameSpace →L[ℝ] realFrameSpace)
    (T : Tensor2 realFrameSpace) (y z : realFrameSpace) :
    ⟪map2 B C T, pure2 y z⟫_ℝ = ⟪T, pure2 (B.adjoint y) (C.adjoint z)⟫_ℝ := by
  have hAdj : (map2 B C).adjoint (pure2 y z) = pure2 (B.adjoint y) (C.adjoint z) := by
    apply tensor2_ext
    intro x v
    calc
      _ = ⟪pure2 y z, map2 B C (pure2 x v)⟫_ℝ :=
        (map2 B C).adjoint_inner_left (pure2 x v) (pure2 y z)
      _ = ⟪pure2 y z, pure2 (B x) (C v)⟫_ℝ :=
        congrArg (fun K : Tensor2 realFrameSpace => ⟪pure2 y z, K⟫_ℝ) (map2_pure B C x v)
      _ = ⟪y, B x⟫_ℝ * ⟪z, C v⟫_ℝ := pure2_inner y z (B x) (C v)
      _ = ⟪B.adjoint y, x⟫_ℝ * ⟪C.adjoint z, v⟫_ℝ :=
        congrArg₂ (· * ·) (B.adjoint_inner_left x y).symm (C.adjoint_inner_left v z).symm
      _ = _ := (pure2_inner (B.adjoint y) (C.adjoint z) x v).symm
  exact ((map2 B C).adjoint_inner_right T (pure2 y z)).symm.trans
    (congrArg (fun K : Tensor2 realFrameSpace => ⟪T, K⟫_ℝ) hAdj)

private theorem whiteColumn_pair (u y : realFrameSpace) :
    (∑ a : Component, ∫ k, conj (frameRep u k a) * frameRep y k a) = (⟪u, y⟫_ℝ : ℂ) := by
  rw [← realFrame_pair_rep, pairAmp]
  exact (integral_finsetSum _ (fun a _ =>
    ((frameRep_real u).1.1 a).star.integrable_mul ((frameRep_real y).1.1 a))).symm

private theorem physicalKernel_pair (b : WhiteBasis) (G : SpinPair → Plane → ℂ)
    (hG : ∀ i, MemLp (G i) 2 volume) (y z : realFrameSpace) :
    ⟪physicalKernel b (packKernel G), pure2 y z⟫_ℝ =
      (∑ i : SpinPair, ∫ q, conj (G i q) * (frameRep y q.1 i.1 * frameRep z q.2 i.2)).re := by
  change ⟪(cartesianEmbedding b).toContinuousLinearMap.adjoint (packKernel G), pure2 y z⟫_ℝ = _
  have hEmbed : (cartesianEmbedding b).toContinuousLinearMap (pure2 y z) = spinProduct y z :=
    cartesianEmbedding_pure b y z
  rw [(cartesianEmbedding b).toContinuousLinearMap.adjoint_inner_left, hEmbed,
    cartesian_inner_real, PiLp.inner_apply]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪sqRep volume (G i), sqRep volume
    (tensor (fun k => frameRep y k i.1) (fun p => frameRep z p i.2))⟫_ℂ = _
  exact sqInner (hG i) (tensor_mem ((frameRep_real y).1.1 i.1) ((frameRep_real z).1.1 i.2))

/-- Fibrewise real and imaginary shell vectors force the first slot of the
physical restriction into the closed multiplication span. -/
theorem physicalKernel_shell_first (b : WhiteBasis) (S : Submodule ℝ realFrameSpace)
    [S.HasOrthogonalProjection] (G : SpinPair → Plane → ℂ) (hG : ∀ i, MemLp (G i) 2 volume)
    (hFib : ∀ᵐ p : Space3 ∂volume, ∀ j : Component, ∃ u ∈ S, ∃ v ∈ S,
      ∀ᵐ k : Space3 ∂volume, ∀ a : Component,
        G (a, j) (k, p) = frameRep u k a + Complex.I * frameRep v k a) :
    map2 (complement S.starProjection) (ContinuousLinearMap.id ℝ realFrameSpace)
      (physicalKernel b (packKernel G)) = 0 := by
  apply tensor2_ext
  intro y z
  let D := complement S.starProjection
  let I := ContinuousLinearMap.id ℝ realFrameSpace
  have hSelf : D.adjoint = D := by
    have hP : S.starProjection.adjoint = S.starProjection :=
      S.starProjection_isSymmetric.clm_adjoint_eq
    simp only [D, complement, map_sub, ContinuousLinearMap.adjoint_id, hP]
  have hId : I.adjoint z = z :=
    DFunLike.congr_fun (ContinuousLinearMap.adjoint_id (𝕜 := ℝ) (E := realFrameSpace)) z
  let y' := D y
  refine (map2_pair D I (physicalKernel b (packKernel G)) y z).trans ?_
  have hTest : pure2 (D.adjoint y) (I.adjoint z) = pure2 y' z :=
    congrArg₂ pure2 (DFunLike.congr_fun hSelf y) hId
  have hZero : ⟪(0 : Tensor2 realFrameSpace), pure2 y z⟫_ℝ = 0 := inner_zero_left _
  refine (congrArg (fun K : Tensor2 realFrameSpace =>
    ⟪physicalKernel b (packKernel G), K⟫_ℝ) hTest).trans (Eq.trans ?_ hZero.symm)
  have hy : y' ∈ Submodule.orthogonal S := S.sub_starProjection_mem_orthogonal y
  refine (physicalKernel_pair b G hG y' z).trans ?_
  let f (a j : Component) (q : Plane) :=
    conj (G (a, j) q) * (frameRep y' q.1 a * frameRep z q.2 j)
  have hf (a j : Component) : Integrable (f a j) := (hG (a, j)).star.integrable_mul
    (tensor_mem ((frameRep_real y').1.1 a) ((frameRep_real z).1.1 j))
  suffices he : (∑ i : SpinPair, ∫ q, f i.1 i.2 q) = 0 by
    change (∑ i : SpinPair, ∫ q, f i.1 i.2 q).re = 0
    rw [he, Complex.zero_re]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hFub (a : Component) : (∫ q, f a j q) = ∫ p, ∫ k, f a j (k, p) :=
    integral_prod_symm _ (hf a j)
  simp_rw [hFub]
  rw [← integral_finsetSum _ (fun a _ => (hf a j).integral_prod_right)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hFib] with p hp
  obtain ⟨u, hu, v, hv, hRep⟩ := hp j
  have he (a : Component) :
      (∫ k, f a j (k, p)) =
        ((∫ k, conj (frameRep u k a) * frameRep y' k a) -
          Complex.I * (∫ k, conj (frameRep v k a) * frameRep y' k a)) * frameRep z p j := by
    let U := fun k => conj (frameRep u k a) * frameRep y' k a
    let V := fun k => conj (frameRep v k a) * frameRep y' k a
    have hU : Integrable U := ((frameRep_real u).1.1 a).star.integrable_mul ((frameRep_real y').1.1 a)
    have hV : Integrable V := ((frameRep_real v).1.1 a).star.integrable_mul ((frameRep_real y').1.1 a)
    rw [← integral_const_mul, ← integral_sub hU (hV.const_mul _), ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hRep] with k hk
    simp only [f, hk a, map_add, map_mul, Complex.conj_I, U, V]
    ring
  simp_rw [he]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, whiteColumn_pair, whiteColumn_pair,
    (S.mem_orthogonal y').mp hy u hu, (S.mem_orthogonal y').mp hy v hv]
  simp


private theorem screenCoordinate_norm_le (a b : Component) (k : Space3) :
    ‖screenCoordinate a k b‖ ≤ 1 := by
  by_cases hk : k = 0
  · subst k
    rcases a with ⟨_, _⟩ | _ <;> rcases b with ⟨_, _⟩ | _ <;> simp [screenCoordinate]
  have h := screenCoordinate_pair hk (screenCoordinate_screen a k) a
  have he (j : Component) : conj (screenCoordinate a k j) * screenCoordinate a k j =
      (‖screenCoordinate a k j‖ ^ 2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp_rw [he, ← Complex.ofReal_sum] at h
  have hn := congrArg norm h
  rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hn
  have hle (j : Component) : ‖screenCoordinate a k j‖ ^ 2 ≤ ‖screenCoordinate a k a‖ := by
    rw [← hn]
    exact Finset.single_le_sum (fun l _ => sq_nonneg ‖screenCoordinate a k l‖) (Finset.mem_univ j)
  have ha : ‖screenCoordinate a k a‖ ≤ 1 := by
    by_contra! h
    exact (not_lt_of_ge (hle a))
      (by simpa [pow_two] using mul_lt_mul_of_pos_left h (zero_lt_one.trans h))
  exact le_of_sq_le_sq ((hle b).trans (by simpa using ha)) zero_le_one

/-- Screen the first surviving momentum. This is the physical real white
scalar line and TT projection on the Cartesian comparison kernel. -/
def screenFirst (F : SpinPair → Plane → ℂ) (i : SpinPair) (q : Plane) : ℂ :=
  ∑ a : Component, F (a, i.2) q * screenCoordinate a q.1 i.1

theorem screenFirst_screen (F : SpinPair → Plane → ℂ) (q : Plane) (j : Component) :
    Screen q.1 (fun a => screenFirst F (a, j) q) := by
  change Screen q.1 (∑ a : Component, F (a, j) q • screenCoordinate a q.1)
  exact Finset.sum_induction _ (Screen q.1) (fun _ _ => screen_add) (screen_zero q.1)
    (fun a _ => screen_smul _ (screenCoordinate_screen a q.1))

theorem screenFirst_measurable {F : SpinPair → Plane → ℂ} (hF : ∀ i, Measurable (F i))
    (i : SpinPair) : Measurable (screenFirst F i) :=
  Finset.measurable_sum _ fun a _ =>
    (hF (a, i.2)).mul ((measurable_screenCoordinate a i.1).comp measurable_fst)

theorem screenFirst_memLp {F : SpinPair → Plane → ℂ} (hF : ∀ i, MemLp (F i) 2 volume)
    (i : SpinPair) : MemLp (screenFirst F i) 2 volume := by
  refine memLp_finsetSum (f := fun a q => F (a, i.2) q * screenCoordinate a q.1 i.1)
    Finset.univ fun a _ => ?_
  refine (hF (a, i.2)).of_le ((hF (a, i.2)).aestronglyMeasurable.mul
    ((measurable_screenCoordinate a i.1).comp measurable_fst).aestronglyMeasurable) (ae_of_all _ fun q => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (screenCoordinate_norm_le a i.1 q.1)

private theorem screenFirst_pair {F : SpinPair → Plane → ℂ} (q : Plane) (j : Component)
    {w : Fibre} (hq : q.1 ≠ 0) (hw : Screen q.1 w) :
    (∑ a, conj (screenFirst F (a, j) q) * w a) = ∑ a, conj (F (a, j) q) * w a := by
  simp only [screenFirst, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, screenCoordinate_pair hq hw]

/-- The first-leg compression leaves the actual physical contraction unchanged. -/
theorem physicalKernel_screenFirst (b : WhiteBasis) (F : SpinPair → Plane → ℂ)
    (hF : ∀ i, MemLp (F i) 2 volume) :
    physicalKernel b (packKernel (screenFirst F)) = physicalKernel b (packKernel F) := by
  refine tensor2_ext (E := realFrameSpace) fun y z => ?_
  have h₁ := physicalKernel_pair b (screenFirst F) (screenFirst_memLp hF) y z
  have h₂ := physicalKernel_pair b F hF y z
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  apply congrArg Complex.re
  let t (i : SpinPair) := tensor (fun k => frameRep y k i.1) (fun p => frameRep z p i.2)
  have ht (i : SpinPair) : MemLp (t i) 2 volume :=
    tensor_mem ((frameRep_real y).1.1 _) ((frameRep_real z).1.1 _)
  let g (B : SpinPair → Plane → ℂ) (i : SpinPair) (q : Plane) :=
    conj (B i q) * (frameRep y q.1 i.1 * frameRep z q.2 i.2)
  have hInt (B : SpinPair → Plane → ℂ) (hB : ∀ i, MemLp (B i) 2 volume) (i : SpinPair) :
      Integrable (g B i) := (hB i).star.integrable_mul (ht i)
  change (∑ i, ∫ q, g (screenFirst F) i q) = ∑ i, ∫ q, g F i q
  refine (integral_finsetSum Finset.univ (fun i _ => hInt _ (screenFirst_memLp hF) i)).symm.trans
    (Eq.trans (integral_congr_ae ?_) (integral_finsetSum Finset.univ (fun i _ => hInt F hF i)))
  have hFst : Measure.QuasiMeasurePreserving Prod.fst (volume : Measure Plane)
      (volume : Measure Space3) := Measure.quasiMeasurePreserving_fst
  have hn : ∀ᵐ q : Plane ∂volume, q.1 ≠ 0 :=
    hFst.ae (Measure.ae_ne (volume : Measure Space3) 0)
  filter_upwards [hFst.ae (frameRep_real y).1.2, hn] with q hq hne
  have hSum (P : SpinPair → ℂ) : (∑ i, P i) = ∑ j : Component, ∑ a : Component, P (a, j) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hSum, hSum]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ a : Component, conj (screenFirst F (a, j) q) *
    (frameRep y q.1 a * frameRep z q.2 j)) =
    ∑ a : Component, conj (F (a, j) q) * (frameRep y q.1 a * frameRep z q.2 j)
  simp_rw [← mul_assoc, ← Finset.sum_mul, screenFirst_pair q j hne hq]

/-- The Cartesian column built from the two real potential tests for a
spectator momentum and component. -/
def potentialSpectrum (h : ℝ) (U V : Space3 → Component → CauchyTests)
    (i : SpinPair) (q : Plane) : ℂ :=
  whiteTestSpectrum h (U q.2 i.2) q.1 i.1 +
    Complex.I * whiteTestSpectrum h (V q.2 i.2) q.1 i.1

private theorem whiteTestSpectrum_sub_cut (h : ℝ) {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (u : CauchyTests) : whiteTestSpectrum h u - whiteTestSpectrum h (u.cut hC hR) =
      whiteTestSpectrum h (u.omitted (R := R) hC) := by
  have he := congrArg fourierSlice (u.slice_sub_cut hC hR)
  have hf (k : Space3) (a : Component) :
      fourierSlice u.slice k a - fourierSlice (u.cut hC hR).slice k a =
        fourierSlice (u.omitted (R := R) hC).slice k a := by
    rw [← congrFun (congrFun he k) a, fourierSlice_component, fourierSlice_component,
      fourierSlice_component, map_sub, map_sub, sub_apply]
  funext k a
  simp only [Pi.sub_apply, whiteTestSpectrum, ← mul_sub, hf]

/-- Cut both real potential tests. Every resulting component is still in the
physical real white scalar and TT multiplication space. -/
theorem cutPotentialSpectrum_shell_first (c : Constants) (b : WhiteBasis)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    {region : Set Space3} (hregion : tsupport (TerminalShellCut.shellCut C R) ⊆ region)
    (U V : Space3 → Component → CauchyTests)
    (hG : ∀ i, MemLp (potentialSpectrum c.hbar
      (fun p j => (U p j).cut hC hR) (fun p j => (V p j).cut hC hR) i) 2 volume) :
    map2 (complement (multiplicationSpace c region).starProjection) (ContinuousLinearMap.id ℝ realFrameSpace)
      (physicalKernel b (packKernel (potentialSpectrum c.hbar
        (fun p j => (U p j).cut hC hR) (fun p j => (V p j).cut hC hR)))) = 0 := by
  refine physicalKernel_shell_first b _ _ hG (ae_of_all _ fun p j => ?_)
  let u := (U p j).cut hC hR
  let v := (V p j).cut hC hR
  refine ⟨whiteTestRow c u, cutWhiteTestRow_mem c hC hR hregion (U p j),
    whiteTestRow c v, cutWhiteTestRow_mem c hC hR hregion (V p j), ?_⟩
  filter_upwards [whiteTestRow_rep c u, whiteTestRow_rep c v] with k hu hv
  intro a
  rw [congrFun hu a, congrFun hv a]
  rfl

private theorem partialPosition_congr {F G : Plane → ℂ} (h : F =ᵐ[volume] G) :
    partialPosition F =ᵐ[volume] partialPosition G := by
  have h₁ : ∀ᵐ p : Space3 ∂volume, ∀ᵐ k : Space3 ∂volume, F (k, p) = G (k, p) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  have h₂ : ∀ᵐ q : Plane ∂volume, ∀ᵐ k : Space3 ∂volume, F (k, q.2) = G (k, q.2) :=
    Measure.quasiMeasurePreserving_snd.ae h₁
  filter_upwards [h₂] with q hq
  rw [partialPosition_integral, partialPosition_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [hq] with k hk
  exact congrArg (fun w : ℂ => Complex.exp (↑⟪k, q.1⟫_ℝ * Complex.I) * w) hk

private theorem potentialSpectrum_sub_cut (h : ℝ) {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (U V : Space3 → Component → CauchyTests) (i : SpinPair) :
    potentialSpectrum h U V i - potentialSpectrum h
      (fun p j => (U p j).cut hC hR) (fun p j => (V p j).cut hC hR) i =
      potentialSpectrum h (fun p j => (U p j).omitted (R := R) hC)
        (fun p j => (V p j).omitted (R := R) hC) i := by
  funext q
  have hu := congrFun (congrFun (whiteTestSpectrum_sub_cut h hC hR (U q.2 i.2)) q.1) i.1
  have hv := congrFun (congrFun (whiteTestSpectrum_sub_cut h hC hR (V q.2 i.2)) q.1) i.1
  simp only [potentialSpectrum, Pi.sub_apply] at hu hv ⊢
  rw [← hu, ← hv]
  ring

/-- The mixed-position tail is the partially transformed omitted potential
after applying the physical half-weights and Cotton multiplier. -/
def omittedPotentialPosition (h : ℝ) (C R : ℝ) (hC : 0 ≤ C)
    (U V : Space3 → Component → CauchyTests) (i : SpinPair) : Plane → ℂ :=
  partialPosition (potentialSpectrum h (fun p j => (U p j).omitted (R := R) hC)
    (fun p j => (V p j).omitted (R := R) hC) i)

private theorem firstComplement_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [S.HasOrthogonalProjection] :
    ‖map2 (complement S.starProjection) (ContinuousLinearMap.id ℝ E)‖ ≤ 1 := by
  have hCompl : ‖complement S.starProjection‖ ≤ 1 := by
    unfold complement
    rw [← S.starProjection_orthogonal]
    exact (Submodule.orthogonal S).starProjection_norm_le
  exact (map2_norm_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg (ContinuousLinearMap.id ℝ E)) hCompl).trans
      ContinuousLinearMap.norm_id_le)

/-- Supply the compact first-leg comparison for the literal contracted shear.
The remaining quantitative input is the weighted mixed-position square
integral of the omitted scalar and Cotton tests. -/
theorem contractedShell_le_of_potentials {c : Constants} (A : Shear c) (b : WhiteBasis)
    (x : realFrameSpace) {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    {region : Set Space3} (hregion : tsupport (TerminalShellCut.shellCut C R) ⊆ region)
    (U V : Space3 → Component → CauchyTests)
    (hUncut : ∀ i, screenFirst (contractedMomentum A x) i =ᵐ[volume]
      potentialSpectrum c.hbar U V i)
    (hCutMeas : ∀ i, Measurable (potentialSpectrum c.hbar
      (fun p j => (U p j).cut hC hR) (fun p j => (V p j).cut hC hR) i))
    (hOmitted : ∀ i, MemLp (potentialSpectrum c.hbar (fun p j => (U p j).omitted (R := R) hC)
      (fun p j => (V p j).omitted (R := R) hC) i) 2 volume)
    (hOmittedL1 : ∀ i, ∀ᵐ p ∂volume, Integrable (fun k =>
      potentialSpectrum c.hbar (fun p j => (U p j).omitted (R := R) hC)
        (fun p j => (V p j).omitted (R := R) hC) i (k, p))) :
    ‖map2 (complement (multiplicationSpace c region).starProjection) (ContinuousLinearMap.id ℝ realFrameSpace)
      (shearKernel A b x)‖ ^ 2 ≤ ∑ i, ∫ q, ‖omittedPotentialPosition c.hbar C R hC U V i q‖ ^ 2 := by
  let F := screenFirst (contractedMomentum A x)
  let G := potentialSpectrum c.hbar (fun p j => (U p j).cut hC hR) (fun p j => (V p j).cut hC hR)
  let D := potentialSpectrum c.hbar (fun p j => (U p j).omitted (R := R) hC)
    (fun p j => (V p j).omitted (R := R) hC)
  let L := map2 (complement (multiplicationSpace c region).starProjection) (ContinuousLinearMap.id ℝ realFrameSpace)
  have hRaw := contractedMomentum_memLp A x
  have hF : ∀ i, MemLp (F i) 2 volume := screenFirst_memLp hRaw
  have hDiff (i : SpinPair) : F i - G i =ᵐ[volume] D i :=
    ((hUncut i).sub EventuallyEq.rfl).trans (EventuallyEq.of_eq (potentialSpectrum_sub_cut c.hbar hC hR U V i))
  have hG (i : SpinPair) : MemLp (G i) 2 volume := by
    refine MemLp.ae_eq ?_ ((hF i).sub (hOmitted i))
    filter_upwards [hDiff i] with q hq
    change F i q - D i q = G i q
    have hq' : F i q - G i q = D i q := hq
    rw [← hq', sub_sub_cancel]
  have hPhys : shearKernel A b x = physicalKernel b (packKernel F) :=
    (physicalKernel_contractedMomentum A b x).symm.trans (physicalKernel_screenFirst b _ hRaw).symm
  have hShell : L (physicalKernel b (packKernel G)) = 0 :=
    cutPotentialSpectrum_shell_first c b hC hR hregion U V hG
  have hSub : ∀ i, MemLp (F i - G i) 2 volume := fun i => (hF i).sub (hG i)
  have hMeas (i : SpinPair) : Measurable (F i - G i) :=
    (screenFirst_measurable (contractedMomentum_measurable A x) i).sub (hCutMeas i)
  have hL1 (i : SpinPair) : ∀ᵐ p : Space3 ∂volume,
      Integrable (fun k => (F i - G i) (k, p)) := by
    have hf : ∀ᵐ p : Space3 ∂volume, (fun k : Space3 => (F i - G i) (k, p)) =ᵐ[volume]
        fun k => D i (k, p) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hDiff i))
    filter_upwards [hOmittedL1 i, hf] with p hp hEq
    exact hp.congr hEq.symm
  have hErase :
      L (physicalKernel b (packKernel (fun i => F i - G i))) = L (shearKernel A b x) :=
    calc
      _ = L (physicalKernel b (packKernel F - packKernel G)) :=
        congrArg (fun K : CartesianKernel => L (physicalKernel b K)) (packKernel_sub hF hG)
      _ = L (physicalKernel b (packKernel F) - physicalKernel b (packKernel G)) :=
        congrArg L ((physicalKernel b).map_sub _ _)
      _ = L (physicalKernel b (packKernel F)) - L (physicalKernel b (packKernel G)) :=
        L.map_sub _ _
      _ = L (physicalKernel b (packKernel F)) - 0 :=
        congrArg (fun T : Tensor2 realFrameSpace => L (physicalKernel b (packKernel F)) - T) hShell
      _ = L (physicalKernel b (packKernel F)) := sub_zero _
      _ = L (shearKernel A b x) := congrArg L hPhys.symm
  have hNormL : ‖L‖ ≤ 1 := firstComplement_norm_le (multiplicationSpace c region)
  let M := packKernel (fun i => F i - G i)
  have hBound : ‖L (shearKernel A b x)‖ ≤ ‖M‖ :=
    calc
      _ = ‖L (physicalKernel b M)‖ := congrArg norm hErase.symm
      _ ≤ ‖L‖ * ‖physicalKernel b M‖ := L.le_opNorm _
      _ ≤ ‖physicalKernel b M‖ := mul_le_of_le_one_left (norm_nonneg _) hNormL
      _ ≤ _ := physicalKernel_norm_le b M
  refine (pow_le_pow_left₀ (norm_nonneg _) hBound 2).trans_eq
    ((packKernel_norm_sq hSub).trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (partialPosition_mem_and_sq (hMeas i) (hSub i) (hL1 i)).2.symm.trans
    (integral_congr_ae ((partialPosition_congr (hDiff i)).mono fun _ h =>
      congrArg (fun z : ℂ => ‖z‖ ^ 2) h))

end QG.Scalar.Evaporation.TerminalContractedShellMembership
