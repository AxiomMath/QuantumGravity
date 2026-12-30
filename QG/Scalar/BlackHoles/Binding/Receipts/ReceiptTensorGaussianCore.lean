import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptTensorCoreLower
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickGradient
import QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShellMembership

/-! The scalar-core contraction of the installed tensor-marked receipt shear. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.ReceiptTensorGaussianCore

open ScalarModel ScalarModel.BH ScalarModel.BH.Body ScalarModel.Null Boson Boson.Removal
open QG.Scalar.Fields
open ReceiptTensorCoreLower (scalarCore coreKernel)
open ReceiptTensorCoreUpper (coreMask coreMixedCoefficient coreMixed_firstLeg)
open ReceiptFarTensorWickSymbol (TensorIndex markedLabCoefficient markedContraction)
open ReceiptWickExteriorSlice (rawMixedPlacement white_mixedPlacement_screened
  installed_shear_ordered orderedMixed_dilation)
open private scalarCore_measurable matrixAt from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptTensorCoreLower
open private coreEntry_eq from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptTensorCoreUpper
open private mixedNormalization spinTriple_integrable_of_dilatedFirstLeg
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice
open private integral_firstLeg from QG.Boson.Removal.Spin
open private tensor_mem from QG.Boson.PlaneSquare

private def labCoreCoefficient (c : Constants) (cut : ShearCut) (L δ Q : ℝ)
    (a : TensorIndex) (k : Shell 3) : ℂ :=
  if (L • k 1, L • k 2) ∈ coreMask δ Q (scalarCore Q) (scalarCore Q) then
    markedLabCoefficient c cut a k else 0

private theorem labCoreCoefficient_dilate (c : Constants) (cut : ShearCut) {L : ℝ}
    (hL : 0 < L) (δ Q : ℝ) (a : TensorIndex) :
    rareReturn_dilatedShell L (labCoreCoefficient c cut L δ Q a) =
      coreMixedCoefficient c cut L δ Q (scalarCore Q) (scalarCore Q) a.1 a.2 := by
  funext k
  have hs (v : Space3) : L • (L⁻¹ • v) = v := by
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  unfold rareReturn_dilatedShell labCoreCoefficient coreMixedCoefficient
  dsimp only
  simp only [hs]
  let B := (δ ≤ ‖-k 1 - k 2‖ ∧
    (Q / 2 ≤ ‖k 1‖ ∧ ‖k 1‖ ≤ 3 * Q) ∧ Q / 2 ≤ ‖k 2‖ ∧ ‖k 2‖ ≤ 3 * Q) ∧
      k 1 ∈ scalarCore Q ∧ k 2 ∈ scalarCore Q
  by_cases hk : B
  · have hk' : (k 1,k 2) ∈ coreMask δ Q (scalarCore Q) (scalarCore Q) := hk
    rw [ite_eq_left hk', ite_eq_left hk]
    unfold markedLabCoefficient
    dsimp only
    calc
      _ = ↑(L^(-3/2 : ℝ) * (mixedNormalization c *
          ReceiptWickExteriorSlice.screenedRatio (L⁻¹ • k 1) (L⁻¹ • k 2) a.1 a.2) *
          cut.weight (fun j => L⁻¹ • k j)) := by push_cast; ring
      _ = _ := by rw [orderedMixed_dilation c hL]; push_cast; ring
  · have hk' : (k 1,k 2) ∉ coreMask δ Q (scalarCore Q) (scalarCore Q) := hk
    rw [ite_eq_right hk', ite_eq_right hk, mul_zero]

private theorem dilatedScalarOnly {L : ℝ} (hL : 0 < L) {u : realFrameSpace}
    (hu : ScalarOnly (frameRep u)) :
    ScalarOnly (frameRep (dilationFrame hL u)) := by
  filter_upwards [dilationFrame_rep hL u,
    (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hu]
    with k hk hz i j
  rw [hk]
  simp [dilate, hz i j]

private theorem dilatedScalarSupported {L : ℝ} (hL : 0 < L) {Q : ℝ} {u : realFrameSpace}
    (hu : ∀ᵐ k ∂(volume : Measure Space3), k ∉ scalarCore Q → frameRep u k sc = 0) :
    ∀ᵐ k ∂(volume : Measure Space3), L • k ∉ scalarCore Q →
      frameRep (dilationFrame hL u) k sc = 0 := by
  filter_upwards [dilationFrame_rep hL u,
    (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hu]
    with k hk hz h
  rw [hk]
  simp [dilate, hz h]

set_option maxHeartbeats 1600000 in
/-- The actual installed shear on the two scalar core inputs. The factor of
three is the coefficient from contracting one leg of the Wick cubic. -/
theorem installed_shear_tensor_core {c : Constants} (A : Shear c) {L δ Q : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hQ : 0 < Q) (e u v : realFrameSpace)
    (hu : ScalarOnly (frameRep u)) (hv : ScalarOnly (frameRep v))
    (he : ∀ᵐ t ∂(volume : Measure Space3), ‖L • t‖ < δ → ∀ a : TensorIndex,
      frameRep e t (tt a.1 a.2) = 0)
    (huQ : ∀ᵐ k ∂(volume : Measure Space3), k ∉ scalarCore Q → frameRep u k sc = 0)
    (hvQ : ∀ᵐ k ∂(volume : Measure Space3), k ∉ scalarCore Q → frameRep v k sc = 0) :
    3 * A.A e (dilationFrame hL u) (dilationFrame hL v) =
      (∫ p, coreKernel c A.cut L δ Q (dilate L⁻¹ (frameRep e)) p *
        frameRep u p.1 sc * frameRep v p.2 sc).re := by
  let U := dilationFrame hL u
  let V := dilationFrame hL v
  let O := scalarCore Q
  let f := dilate L⁻¹ (frameRep e)
  let lab (a : TensorIndex) := labCoreCoefficient c A.cut L δ Q a
  let G (a : TensorIndex) (p : MomentumPair) :=
    spinTriple (tt a.1 a.2) sc sc (lab a) (frameRep e) (frameRep U) (frameRep V) p
  let F := rawMixedPlacement c A.cut (white c.hbar (frameRep e))
    (white c.hbar (frameRep U)) (white c.hbar (frameRep V))
  let T (p : MomentumPair) := (p.2,-p.1-p.2)
  have hT : MeasurePreserving T volume volume := plane_pair 1 2 (by decide)
  have hEq : F =ᵐ[volume] fun p => ∑ a, G a p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (frameRep_real e).1.2,
      Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae (dilatedScalarSupported hL huQ),
      hT.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (dilatedScalarSupported hL hvQ))]
      with p hScreen ht hk hl
    obtain ⟨t,k⟩ := p
    let l := -t-k
    have hm : -k-l = t := by dsimp [l]; abel
    have hl' : L • l ∉ O → frameRep V l sc = 0 := hl
    have hk' : L • k ∉ O → frameRep U k sc = 0 := hk
    have hScreen' : Screen t (frameRep e t) := hScreen
    have ht' : ‖L • t‖ < δ → ∀ a : TensorIndex, frameRep e t (tt a.1 a.2) = 0 := ht
    rw [show F (t,k) = _ from white_mixedPlacement_screened c A.cut (frameRep e)
      (frameRep U) (frameRep V) t k hScreen', Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change _ = (if (L • k, L • l) ∈ coreMask δ Q O O then
      markedLabCoefficient c A.cut (i,j) (planeTriple (t,k)) else 0) *
      frameRep e t (tt i j) * frameRep U k sc * frameRep V l sc
    by_cases hs : (L • k, L • l) ∈ coreMask δ Q O O
    · rw [ite_eq_left hs]
      rfl
    · rw [ite_eq_right hs]
      by_cases hh : δ ≤ ‖L • t‖
      · by_cases hko : L • k ∈ O
        · by_cases hlo : L • l ∈ O
          · have hko' : Q < ‖L • k‖ ∧ ‖L • k‖ < 2 * Q := hko
            have hlo' : Q < ‖L • l‖ ∧ ‖L • l‖ < 2 * Q := hlo
            have hmark : -(L • k) - L • l = L • t := by rw [← smul_neg, ← smul_sub, hm]
            exact (hs ⟨⟨hmark.symm ▸ hh, ⟨by linarith [hko'.1], by linarith [hko'.2]⟩,
              ⟨by linarith [hlo'.1], by linarith [hlo'.2]⟩⟩, hko, hlo⟩).elim
          · simp [show frameRep V (-t-k) sc = 0 from hl' hlo]
        · simp [hk' hko]
      · simp [ht' (lt_of_not_ge hh) (i,j)]
  have hAmp : Amplitude f := dilate_valid (inv_pos.mpr hL) (frameRep_real e).1
  let K (a : TensorIndex) := firstLeg (tt a.1 a.2)
    (coreMixedCoefficient c A.cut L δ Q O O a.1 a.2) f
  obtain ⟨_, _, hBound⟩ := coreMixed_firstLeg hδ c
  have hMem (a : TensorIndex) : MemLp (K a) 2 volume :=
    (hBound A.cut hL hQ (scalarCore_measurable Q) (scalarCore_measurable Q) a.1 a.2 f hAmp).1
  have hInt (a : TensorIndex) : Integrable (G a) := by
    apply spinTriple_integrable_of_dilatedFirstLeg hL
    rw [show rareReturn_dilatedShell L (lab a) = _ from labCoreCoefficient_dilate c A.cut hL δ Q a]
    exact hMem a
  have hF : Integrable F := (integrable_finsetSum _ fun a _ => hInt a).congr hEq.symm
  have hPair : MemLp (fun p : MomentumPair => frameRep u p.1 sc * frameRep v p.2 sc) 2 volume :=
    tensor_mem ((frameRep_real u).1.1 sc) ((frameRep_real v).1.1 sc)
  have hI (a : TensorIndex) : Integrable (fun p => K a p * frameRep u p.1 sc * frameRep v p.2 sc) := by
    exact ((hMem a).integrable_mul hPair).congr (ae_of_all _ fun p => by
      change K a p * (frameRep u p.1 sc * frameRep v p.2 sc) = _
      exact (mul_assoc _ _ _).symm)
  change 3 * A.A e U V = _
  rw [A.swap₁ e U V, installed_shear_ordered A U e V (dilatedScalarOnly hL hu)
    (dilatedScalarOnly hL hv) hF, integral_congr_ae hEq, integral_finsetSum _ (fun a _ => hInt a)]
  have hTerm (a : TensorIndex) : (∫ p, G a p) = ∫ p, K a p * frameRep u p.1 sc * frameRep v p.2 sc := by
    change (∫ p, spinTriple (tt a.1 a.2) sc sc (lab a) (frameRep e)
      (frameRep (dilationFrame hL u)) (frameRep (dilationFrame hL v)) p) = _
    rw [rareReturn_dilated_pair_symbol hL,
      show rareReturn_dilatedShell L (lab a) = _ from labCoreCoefficient_dilate c A.cut hL δ Q a]
  simp_rw [hTerm]
  rw [← integral_finsetSum _ (fun a _ => hI a)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    simp only [← Finset.sum_mul, K, coreEntry_eq c A.cut hL]
    by_cases hp : p ∈ coreMask δ Q O O <;> simp [coreKernel, O, hp, markedContraction, matrixAt, f]

open private scalarPart scalarPart_rep whiteCut_rep from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice
open private whiteCutCLM from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts

private theorem scalarCore_even (Q : ℝ) (k : Space3) : -k ∈ scalarCore Q ↔ k ∈ scalarCore Q := by
  simp [scalarCore, norm_neg]

/-- Keep the scalar component inside the smaller real white core. -/
def scalarCoreInput (Q : ℝ) (u : realFrameSpace) : realFrameSpace :=
  whiteCutCLM (scalarCore Q) (scalarCore_measurable Q) (scalarCore_even Q) (scalarPart u)

theorem scalarCoreInput_rep (Q : ℝ) (u : realFrameSpace) :
    frameRep (scalarCoreInput Q u) =ᵐ[volume] fun k a =>
      if k ∈ scalarCore Q ∧ a = sc then frameRep u k a else 0 := by
  filter_upwards [whiteCut_rep (scalarCore Q) (scalarCore_measurable Q) (scalarCore_even Q) (scalarPart u),
    scalarPart_rep u] with k hk hs
  funext a
  change frameRep (whiteCutCLM (scalarCore Q) (scalarCore_measurable Q) (scalarCore_even Q)
    (scalarPart u)) k a = _
  rw [hk]
  by_cases h : k ∈ scalarCore Q
  · rw [indicator_of_mem h, hs]
    simp [h]
  · rw [indicator_of_notMem h]
    simp [h]

private theorem scalarCoreInput_scalar (Q : ℝ) (u : realFrameSpace) :
    ScalarOnly (frameRep (scalarCoreInput Q u)) := by
  filter_upwards [scalarCoreInput_rep Q u] with k hk i j
  rw [hk]
  simp [tt, sc]

private theorem scalarCoreInput_supported (Q : ℝ) (u : realFrameSpace) :
    ∀ᵐ k ∂(volume : Measure Space3), k ∉ scalarCore Q →
      frameRep (scalarCoreInput Q u) k sc = 0 := by
  filter_upwards [scalarCoreInput_rep Q u] with k hk hz
  rw [hk]
  simp [hz]

/-- The quadratic coefficient of the difference of the two contracted Wick
phases. The shared slot is used in both terms. -/
def doubledForm {c : Constants} (A : Shear c) (P : realFrameSpace →L[ℝ] realFrameSpace)
    (e : realFrameSpace) (s t : realFrameSpace × realFrameSpace × realFrameSpace) : ℝ :=
  3 * (ReceiptCubicSquare.difference A P e (s.1 + s.2.2) (t.1 + t.2.2) -
    ReceiptCubicSquare.difference A P e (s.2.1 + s.2.2) (t.2.1 + t.2.2))

/-- The first-copy block has the actual ordered mixed coefficient. Wick
centering changes only the scalar term, and the other copy and shared
coordinates disappear in this block. -/
theorem doubledForm_firstCopy {c : Constants} (A : Shear c)
    (P : realFrameSpace →L[ℝ] realFrameSpace) {L δ Q : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hQ : 0 < Q) (e u v : realFrameSpace) (hP : P e = e)
    (he : ∀ᵐ t ∂(volume : Measure Space3), ‖L • t‖ < δ → ∀ a : TensorIndex,
      frameRep e t (tt a.1 a.2) = 0) :
    doubledForm A P e (dilationFrame hL (scalarCoreInput Q u), 0, 0)
      (dilationFrame hL (scalarCoreInput Q v), 0, 0) =
      (∫ p, coreKernel c A.cut L δ Q (dilate L⁻¹ (frameRep e)) p *
        frameRep u p.1 sc * frameRep v p.2 sc).re := by
  have h := installed_shear_tensor_core A hL hδ hQ e (scalarCoreInput Q u) (scalarCoreInput Q v)
    (scalarCoreInput_scalar Q u) (scalarCoreInput_scalar Q v) he
    (scalarCoreInput_supported Q u) (scalarCoreInput_supported Q v)
  unfold doubledForm ReceiptCubicSquare.difference
  simp only [add_zero, hP, sub_self, map_zero, zero_apply, sub_zero]
  rw [h]
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (scalarCoreInput_rep Q u),
    Measure.quasiMeasurePreserving_snd.ae (scalarCoreInput_rep Q v)] with p hu hv
  rw [hu, hv]
  by_cases hp : p ∈ coreMask δ Q (scalarCore Q) (scalarCore Q)
  · simp [hp.2.1, hp.2.2]
  · simp [coreKernel, hp]

open QG.Scalar.Evaporation.TerminalContractedShell (physicalKernel packKernel SpinPair)
open QG.Scalar.Evaporation.TerminalMarkedProjection (Tensor2 pure2)
open QG.Scalar.Evaporation.TerminalMarkedKernel (tensor2_ext)
open private physicalKernel_pair from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShellMembership
open ReceiptTensorCoreUpper (coreMarkedContraction_square)

/-- Cartesian representative of the scalar block, with the conjugation
required by the convention that Hilbert pairing is conjugate-linear on the left. -/
def scalarBlock (K : MomentumPair → ℂ) (i : SpinPair) (p : MomentumPair) : ℂ :=
  if i = (sc, sc) then conj (K p) else 0

private theorem scalarBlock_mem {K : MomentumPair → ℂ} (hK : MemLp K 2 volume) (i : SpinPair) :
    MemLp (scalarBlock K i) 2 volume := by
  by_cases h : i = (sc, sc)
  · exact hK.star.ae_eq (ae_of_all _ fun p => by
      change conj (K p) = scalarBlock K i p
      simp [scalarBlock, h])
  · exact MemLp.zero.ae_eq (ae_of_all _ fun p => by simp [scalarBlock, h])

private theorem coreKernel_mem {c : Constants} (cut : ShearCut) {L δ Q : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hQ : 0 < Q) {f : Amp} (hf : Amplitude f) :
    MemLp (coreKernel c cut L δ Q f) 2 volume := by
  obtain ⟨_, _, hMem⟩ := coreMarkedContraction_square hδ c
  exact (hMem cut hL hQ (scalarCore_measurable Q) (scalarCore_measurable Q) f hf).1

private theorem scalarBlock_pair (b : WhiteBasis) {K : MomentumPair → ℂ}
    (hK : MemLp K 2 volume) (u v : realFrameSpace) :
    ⟪physicalKernel b (packKernel (scalarBlock K)), pure2 u v⟫_ℝ =
      (∫ p, K p * frameRep u p.1 sc * frameRep v p.2 sc).re := by
  rw [physicalKernel_pair b _ (scalarBlock_mem hK)]
  apply congrArg Complex.re
  calc
    _ = ∑ i : SpinPair, if i = (sc, sc) then
        ∫ p, K p * frameRep u p.1 sc * frameRep v p.2 sc else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = (sc, sc)
      · subst i
        simp [scalarBlock, mul_assoc]
      · simp [scalarBlock, h]
    _ = _ := by simp

/-- Exact first-copy compression in the physical ordered two-particle
space, tested on the real white product basis. -/
theorem firstCopy_physicalKernel_of_pair (b : WhiteBasis) {K : MomentumPair → ℂ}
    (hK : MemLp K 2 volume) (J : Tensor2 realFrameSpace) (τ : ℝ)
    (hJ : ∀ u v : realFrameSpace, ⟪J, pure2 u v⟫_ℝ =
      τ * (∫ p, K p * frameRep u p.1 sc * frameRep v p.2 sc).re) :
    J = τ • physicalKernel b (packKernel (scalarBlock K)) := by
  apply tensor2_ext
  intro u v
  calc
    _ = τ * (∫ p, K p * frameRep u p.1 sc * frameRep v p.2 sc).re := hJ u v
    _ = τ * ⟪physicalKernel b (packKernel (scalarBlock K)), pure2 u v⟫_ℝ := by
      rw [scalarBlock_pair b hK]
    _ = _ := (real_inner_smul_left (physicalKernel b (packKernel (scalarBlock K))) (pure2 u v) τ).symm

set_option maxHeartbeats 450000 in
/-- The physical ordered first-copy block of the literal doubled Wick
coefficient uses the Cartesian scalar block at the supplied phase time. -/
theorem firstCopy_physicalKernel {c : Constants} (A : Shear c)
    (P : realFrameSpace →L[ℝ] realFrameSpace) (b : WhiteBasis) {L δ Q : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hQ : 0 < Q) (e : realFrameSpace) (hP : P e = e)
    (he : ∀ᵐ t ∂(volume : Measure Space3), ‖L • t‖ < δ → ∀ a : TensorIndex,
      frameRep e t (tt a.1 a.2) = 0)
    (J : Tensor2 realFrameSpace) (τ : ℝ)
    (hJ : ∀ u v : realFrameSpace, ⟪J, pure2 u v⟫_ℝ =
      τ * doubledForm A P e (dilationFrame hL (scalarCoreInput Q u), 0, 0)
        (dilationFrame hL (scalarCoreInput Q v), 0, 0)) :
    J = τ • physicalKernel b (packKernel (scalarBlock
      (coreKernel c A.cut L δ Q (dilate L⁻¹ (frameRep e))))) := by
  have hK := coreKernel_mem (c := c) A.cut hL hδ hQ (dilate_valid (inv_pos.mpr hL) (frameRep_real e).1)
  apply firstCopy_physicalKernel_of_pair b hK J τ
  intro u v
  exact (hJ u v).trans (congrArg (fun z : ℝ => τ * z)
    (doubledForm_firstCopy A P hL hδ hQ e u v hP he))

open QG.Scalar.Evaporation.TerminalContractedShell (cartesianEmbedding packKernel_norm_sq)

private theorem adjoint_norm_of_range {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (W : E →ₗᵢ[ℝ] F) {z : F} (hz : z ∈ range W) :
    ‖W.toContinuousLinearMap.adjoint z‖ = ‖z‖ := by
  obtain ⟨v, rfl⟩ := hz
  have he : W.toContinuousLinearMap.adjoint (W v) = v := DFunLike.congr_fun W.adjoint_comp_self v
  rw [he, W.norm_map]

private theorem norm_sq_real_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ) (x : E) : ‖τ • x‖ ^ 2 = τ ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem scalarBlock_norm_sum (K : MomentumPair → ℂ) :
    (∑ i : SpinPair, ∫ p, ‖scalarBlock K i p‖ ^ 2) = ∫ p, ‖K p‖ ^ 2 := by
  calc
    _ = ∑ i : SpinPair, if i = (sc, sc) then ∫ p, ‖K p‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = (sc, sc) <;> simp [scalarBlock, h]
    _ = _ := by simp

/-- If the literal packed scalar block lies in the range of the white
Cartesian chart, its physical tensor norm is exactly its Lebesgue norm. -/
theorem scalarBlock_physical_norm_sq_of_range (b : WhiteBasis) {K : MomentumPair → ℂ}
    (hK : MemLp K 2 volume) (τ : ℝ)
    (hRange : packKernel (scalarBlock K) ∈ range (cartesianEmbedding b)) :
    ‖τ • physicalKernel b (packKernel (scalarBlock K))‖ ^ 2 =
      τ ^ 2 * (∫ p, ‖K p‖ ^ 2) := by
  have hn : ‖physicalKernel b (packKernel (scalarBlock K))‖ = ‖packKernel (scalarBlock K)‖ :=
    adjoint_norm_of_range (cartesianEmbedding b) hRange
  calc
    _ = τ ^ 2 * ‖physicalKernel b (packKernel (scalarBlock K))‖ ^ 2 :=
      norm_sq_real_smul τ (physicalKernel b (packKernel (scalarBlock K)))
    _ = τ ^ 2 * ‖packKernel (scalarBlock K)‖ ^ 2 :=
      congrArg (fun r : ℝ => τ ^ 2 * r ^ 2) hn
    _ = τ ^ 2 * (∑ i : SpinPair, ∫ p, ‖scalarBlock K i p‖ ^ 2) :=
      congrArg (fun r : ℝ => τ ^ 2 * r) (packKernel_norm_sq (scalarBlock_mem hK))
    _ = _ := congrArg (fun r : ℝ => τ ^ 2 * r) (scalarBlock_norm_sum K)

open private offBand_pair offBand_exp_mem exterior_pair_zero
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw

private theorem displacement_offBand_mem {H : Hilbert} (S : Sectors H) {D : Set Space3}
    {g : Amp} (hg : Amplitude g) (hgD : ∀ᵐ k ∂volume, k ∈ D → g k = 0)
    {v : H.E} (hv : v ∈ sharpOffBand S D) : S.displacement g v ∈ sharpOffBand S D := by
  let K := sharpOffBand S D
  let U := unitaryOp (S.displacement g)
  have hpre : K ≤ K.comap U.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨f, hf, hfD, rfl⟩
      change S.displacement g (S.expVec f) ∈ K
      rw [S.ordinary hg hf]
      apply K.smul_mem
      exact offBand_exp_mem S (amplitude_add hg hf) (by
        filter_upwards [hgD, hfD] with k hk hl hkD
        simp [hk hkD, hl hkD])
    · exact (Submodule.isClosed_topologicalClosure _).preimage U.continuous
  exact hpre hv

/-- A state carried by the zero-occupation subspace on the larger annulus
has a product white characteristic there. The rest of the state is arbitrary. -/
theorem offBand_white_characteristic {H : Hilbert} (S : Sectors H) {D : Set Space3}
    {v : H.E} (hv : v ∈ sharpOffBand S D) (u w : realFrameSpace)
    (hu : ∀ᵐ k ∂volume, k ∉ D → configuration u k = 0)
    (hw : ∀ᵐ k ∂volume, k ∈ D → configuration w k = 0) :
    ⟪v, S.M (u + w) v⟫_ℂ =
      Complex.exp (-((‖u‖ ^ 2 : ℝ) : ℂ) / 2) * ⟪v, S.M w v⟫_ℂ := by
  have hComm (f : Amp) (hf : Amplitude f) (hfD : ∀ᵐ k ∂volume, k ∈ D → f k = 0)
      (z : H.E) : unitaryOp (S.M u) (S.displacement f z) =
        S.displacement f (unitaryOp (S.M u) z) := by
    change S.displacement (configuration u) (S.displacement f z) =
      S.displacement f (S.displacement (configuration u) z)
    rw [S.displacement_swap (config_valid u) hf, exterior_pair_zero hu hfD]
    simp
  have hW : S.M w v ∈ sharpOffBand S D := displacement_offBand_mem S (config_valid w) hw hv
  have h := offBand_pair S (unitaryOp (S.M u)) hComm hv hW
  change ⟪v,S.M u (S.M w v)⟫_ℂ = ⟪S.vac,S.M u S.vac⟫_ℂ * ⟪v,S.M w v⟫_ℂ at h
  rw [S.M_add, S.M_expect] at h
  exact h

/-- The larger core in lab momenta. It includes both scalar and TT species. -/
def labOuterCore (L Q : ℝ) : Set Space3 := {k | Q / 2 < ‖L • k‖ ∧ ‖L • k‖ < 3 * Q}

private theorem labOuterCore_measurable (L Q : ℝ) : MeasurableSet (labOuterCore L Q) := by
  have h : Measurable fun k : Space3 => ‖L • k‖ := by fun_prop
  exact (measurableSet_lt measurable_const h).inter (measurableSet_lt h measurable_const)

/-- Exact physical premise for a reference at the receipt entrance. A
wave-support supplier can use the ordinary reached vector itself or a
nearby comparison vector whose entire ordinary occupation avoids the band. -/
theorem outerCore_characteristic_of_wave {H : Hilbert} (S : Sectors H) (L Q : ℝ)
    {v : H.E} (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 →
      ∀ j, k j ∉ labOuterCore L Q) (u w : realFrameSpace)
    (hu : ∀ᵐ k ∂volume, k ∉ labOuterCore L Q → configuration u k = 0)
    (hw : ∀ᵐ k ∂volume, k ∈ labOuterCore L Q → configuration w k = 0) :
    ⟪v, S.M (u + w) v⟫_ℂ =
      Complex.exp (-((‖u‖ ^ 2 : ℝ) : ℂ) / 2) * ⟪v, S.M w v⟫_ℂ :=
  offBand_white_characteristic S (sharpOffBand_mem_of_wave S (labOuterCore_measurable L Q) hv) u w hu hw

private theorem unitary_expectation_sub_le {H : Hilbert} (U : Unitary H H) (v r : H.E) :
    ‖⟪v,U v⟫_ℂ - ⟪r,U r⟫_ℂ‖ ≤ (‖v‖ + ‖r‖) * ‖v-r‖ := by
  rw [show ⟪v,U v⟫_ℂ - ⟪r,U r⟫_ℂ = ⟪v-r,U v⟫_ℂ + ⟪r,U (v-r)⟫_ℂ by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring]
  calc
    _ ≤ ‖⟪v-r,U v⟫_ℂ‖ + ‖⟪r,U (v-r)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖v-r‖ * ‖U v‖ + ‖r‖ * ‖U (v-r)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = _ := by rw [U.norm_map, U.norm_map]; ring

/-- Comparison of the ordinary entrance vector with the exact vacuum-core
reference obtained by the zero-count projection in the larger annulus. The
single defect norm is uniform over all core and exterior Weyl tests. -/
theorem outerCore_characteristic_comparison {H : Hilbert} (S : Sectors H) (L Q : ℝ)
    (v : H.E) (u w : realFrameSpace)
    (hu : ∀ᵐ k ∂volume, k ∉ labOuterCore L Q → configuration u k = 0)
    (hw : ∀ᵐ k ∂volume, k ∈ labOuterCore L Q → configuration w k = 0) :
    let r := (sharpOffBand S (labOuterCore L Q)).starProjection v
    ‖⟪v, S.M (u + w) v⟫_ℂ -
      Complex.exp (-((‖u‖ ^ 2 : ℝ) : ℂ) / 2) * ⟪r, S.M w r⟫_ℂ‖ ≤
      (‖v‖ + ‖r‖) * ‖v-r‖ := by
  intro r
  have hr : r ∈ sharpOffBand S (labOuterCore L Q) :=
    (sharpOffBand S (labOuterCore L Q)).starProjection_apply_mem v
  rw [← offBand_white_characteristic S hr u w hu hw]
  exact unitary_expectation_sub_le (S.M (u+w)) v r

end QG.Scalar.Binding.ReceiptTensorGaussianCore
