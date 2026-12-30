import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateMetaplecticCappedTransport
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickMomentumWeight
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticFrameCoordinates
import Mathlib.MeasureTheory.Function.Holder

/-! The literal capped momentum weight on the original phase chart. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal
open QG.ScalarModel (Space3 Amp Constants Realized)
open QG.Boson

namespace QG.Scalar.Laboratory

open QG.Scalar.Evaporation.TerminalSymplecticPath
open QG.Scalar.Evaporation.TerminalQuadraticGraph
open QG.Scalar.Evaporation.TerminalQuadraticCompactTransport
open QG.Scalar.Evaporation.TerminalQuadraticFrameCoordinates
open QG.Scalar.Geometry.PriorGaussian (positionMomentumJ positionMomentumJ_transpose)
open private near_of_log from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticCompactTransport

attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

private def physicalCapSymbol (j : ℕ) (D : ℝ) (p : Space3) : ℂ :=
  (min D ((1 + ‖p‖) ^ j) : ℝ)

private theorem physicalCapSymbol_memLp (j : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    MemLp (physicalCapSymbol j D) ∞ (volume : Measure Space3) := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.comp
    (continuous_const.min ((continuous_const.add continuous_norm).pow j))).aestronglyMeasurable
    D (Eventually.of_forall fun p => ?_)
  have h : 1 ≤ min D ((1 + ‖p‖) ^ j) :=
    le_min hD (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  simp only [physicalCapSymbol, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans h)]
  exact min_le_left ..

/-- Multiplication by the same positive cap on the entire complex amplitude space. -/
def oneDateAmbientPhysicalCap (j : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    RealFrameAmbient →L[ℂ] RealFrameAmbient :=
  ((ContinuousLinearMap.lsmul ℂ ℂ (E := RealFrameFibre)).holderL volume ∞ 2 2)
    ((physicalCapSymbol_memLp j hD).toLp (physicalCapSymbol j D))

theorem oneDateAmbientPhysicalCap_ae (j : ℕ) {D : ℝ} (hD : 1 ≤ D) (v : RealFrameAmbient) :
    ⇑(oneDateAmbientPhysicalCap j hD v) =ᵐ[volume]
      fun p => ((min D ((1 + ‖p‖) ^ j) : ℝ) : ℂ) • v p := by
  let h := physicalCapSymbol_memLp j hD
  exact ((ContinuousLinearMap.lsmul ℂ ℂ (E := RealFrameFibre)).coeFn_holder
    (h.toLp (physicalCapSymbol j D)) v).trans
      (h.coeFn_toLp.mono fun p hp => by
        change h.toLp (physicalCapSymbol j D) p • v p = _
        rw [hp]
        rfl)

theorem oneDateAmbientPhysicalCap_expansive (j : ℕ) {D : ℝ} (hD : 1 ≤ D) (v : RealFrameAmbient) :
    ‖v‖ ≤ ‖oneDateAmbientPhysicalCap j hD v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [oneDateAmbientPhysicalCap_ae j hD v] with p hp
  have h : 1 ≤ min D ((1 + ‖p‖) ^ j) :=
    le_min hD (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  rw [hp, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans h)]
  exact le_mul_of_one_le_left (norm_nonneg _) h

/-- The full complex multiplier restricts to the established real white cap. -/
theorem oneDateAmbientPhysicalCap_real (j : ℕ) {D : ℝ} (hD : 1 ≤ D) (v : realFrameSpace) :
    oneDateAmbientPhysicalCap j hD (v : RealFrameAmbient) =
      (whiteWickTruncatedWeight j hD v : RealFrameAmbient) := by
  have h : frameRep (whiteWickTruncatedWeight j hD v) =ᵐ[volume]
      weightAmp (fun p => min D ((1 + ‖p‖) ^ j)) (frameRep v) := by
    unfold whiteWickTruncatedWeight
    exact whiteWickMomentumWeight_rep _ _ _ _ _ v
  apply Lp.ext
  filter_upwards [oneDateAmbientPhysicalCap_ae j hD (v : RealFrameAmbient), h] with p hp hw
  rw [hp]
  apply PiLp.ext
  intro i
  exact (congrFun hw i).symm

section Chart

variable {ι : Type*} {g : ι → Amp} (P : PhaseChart g)

private def chartEmbedding : Phase P.n →L[ℝ] RealFrameAmbient :=
  (realSpan g).subtypeL.comp P.coordinates.symm.toLinearIsometry.toContinuousLinearMap

private theorem chartEmbedding_apply (z : Phase P.n) :
    chartEmbedding P z = ampLp (P.amplitudeAt z) :=
  (P.ampLp_amplitudeAt z).symm

/-- The cap applied to the literal ordered Weyl label on the original phase chart. -/
def oneDatePhasePhysicalCap (j : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    Phase P.n →L[ℝ] RealFrameAmbient :=
  ((oneDateAmbientPhysicalCap j hD).restrictScalars ℝ).comp (chartEmbedding P)

theorem oneDatePhasePhysicalCap_apply (j : ℕ) {D : ℝ} (hD : 1 ≤ D) (z : Phase P.n) :
    oneDatePhasePhysicalCap P j hD z = oneDateAmbientPhysicalCap j hD (ampLp (P.amplitudeAt z)) :=
  congrArg (oneDateAmbientPhysicalCap j hD) (chartEmbedding_apply P z)

/-- The weighted operator obtained by reading in the chart equals
weighting the supplied physical operator directly. -/
theorem oneDatePhasePhysicalCap_coordinateMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) {D : ℝ} (hD : 1 ≤ D) (A : E →L[ℝ] RealFrameAmbient)
    (hA : ∀ a, A a ∈ commonSpan g) :
    (oneDatePhasePhysicalCap P j hD).comp (P.coordinateMap A hA) =
      ((oneDateAmbientPhysicalCap j hD).restrictScalars ℝ).comp A := by
  apply ContinuousLinearMap.ext
  intro a
  change oneDatePhasePhysicalCap P j hD (P.coordinateMap A hA a) = oneDateAmbientPhysicalCap j hD (A a)
  rw [oneDatePhasePhysicalCap_apply, P.ampLp_coordinateMap]

theorem oneDatePhasePhysicalCap_expansive (j : ℕ) {D : ℝ} (hD : 1 ≤ D) (z : Phase P.n) :
    ‖z‖ ≤ ‖oneDatePhasePhysicalCap P j hD z‖ := by
  exact (P.coordinates.symm.norm_map z).symm.le.trans
    (oneDateAmbientPhysicalCap_expansive j hD (chartEmbedding P z))

private def ambientSkew : (RealFrameAmbient →L[ℝ] RealFrameAmbient)ˣ where
  val := (ContinuousLinearMap.lsmul ℂ ℂ (-Complex.I)).restrictScalars ℝ
  inv := (ContinuousLinearMap.lsmul ℂ ℂ Complex.I).restrictScalars ℝ
  val_inv := by
    apply ContinuousLinearMap.ext
    intro v
    change (-Complex.I) • (Complex.I • v) = v
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  inv_val := by
    apply ContinuousLinearMap.ext
    intro v
    change Complex.I • ((-Complex.I) • v) = v
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

private theorem ambientSkew_norms :
    ‖(↑ambientSkew : RealFrameAmbient →L[ℝ] RealFrameAmbient)‖ ≤ 1 ∧
      ‖(↑ambientSkew⁻¹ : RealFrameAmbient →L[ℝ] RealFrameAmbient)‖ ≤ 1 := by
  constructor <;> apply opNorm_le_bound _ zero_le_one <;> intro v
  · change ‖(-Complex.I) • v‖ ≤ 1 * ‖v‖
    rw [norm_smul, norm_neg, Complex.norm_I]
  · change ‖Complex.I • v‖ ≤ 1 * ‖v‖
    rw [norm_smul, Complex.norm_I]

private theorem ambientSkew_adjoint :
    (↑ambientSkew : RealFrameAmbient →L[ℝ] RealFrameAmbient).adjoint =
      -(↑ambientSkew : RealFrameAmbient →L[ℝ] RealFrameAmbient) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [adjoint_inner_right, real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  change (⟪(-Complex.I) • u, v⟫_ℂ).re = (⟪u, -((-Complex.I) • v)⟫_ℂ).re
  have h : (starRingEnd ℂ) (-Complex.I) = Complex.I := by
    have hi : star Complex.I = -Complex.I := Complex.conj_I
    rw [map_neg, starRingEnd_apply, hi, neg_neg]
  rw [inner_smul_left, ← neg_smul, neg_neg, inner_smul_right, h]

private theorem chartEmbedding_skew (z : Phase P.n) :
    chartEmbedding P (phaseMap P.n positionMomentumJ z) = (-Complex.I) • chartEmbedding P z := by
  let v := P.coordinates.symm z
  let w : realSpan g := (-Complex.I) • (v : commonSpan g)
  have hw : P.coordinates w = phaseMap P.n positionMomentumJ z := by
    apply ext_inner_left ℝ
    intro u
    calc
      ⟪u, P.coordinates w⟫_ℝ = ⟪P.coordinates.symm u, w⟫_ℝ := by
        rw [← P.coordinates.inner_map_map, P.coordinates.apply_symm_apply]
      _ = (⟪(P.coordinates.symm u : RealFrameAmbient), (w : RealFrameAmbient)⟫_ℂ).re := by
        rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
          ← RCLike.re_to_complex, re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
        rfl
      _ = (⟪(P.coordinates.symm u : RealFrameAmbient), (v : RealFrameAmbient)⟫_ℂ).im := by
        change (⟪(P.coordinates.symm u : RealFrameAmbient), (-Complex.I) •
          (v : RealFrameAmbient)⟫_ℂ).re = _
        rw [inner_smul_right]
        simp [Complex.mul_re]
      _ = _ := by
        rw [P.coordinates_pairing, P.coordinates.apply_symm_apply]
        rw [show P.coordinates v = z from P.coordinates.apply_symm_apply z]
  rw [← hw]
  change (P.coordinates.symm (P.coordinates w) : RealFrameAmbient) = _
  rw [P.coordinates.symm_apply_apply]
  rfl

private theorem phaseCap_skew (j : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    (oneDatePhasePhysicalCap P j hD).comp (↑(positionMomentumUnit P.n) : Phase P.n →L[ℝ] Phase P.n) =
      (↑ambientSkew : RealFrameAmbient →L[ℝ] RealFrameAmbient).comp (oneDatePhasePhysicalCap P j hD) := by
  apply ContinuousLinearMap.ext
  intro z
  change oneDateAmbientPhysicalCap j hD (chartEmbedding P (phaseMap P.n positionMomentumJ z)) =
    (-Complex.I) • oneDateAmbientPhysicalCap j hD (chartEmbedding P z)
  rw [chartEmbedding_skew, map_smul]

private theorem positionMomentumUnit_adjoint (n : ℕ) :
    (↑(positionMomentumUnit n) : Phase n →L[ℝ] Phase n).adjoint =
      -(↑(positionMomentumUnit n) : Phase n →L[ℝ] Phase n) := by
  rw [positionMomentumUnit_coe, ← star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, positionMomentumJ_transpose, map_neg]

private theorem phaseCap_skew_inv (j : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    (oneDatePhasePhysicalCap P j hD).comp (↑(positionMomentumUnit P.n)⁻¹ : Phase P.n →L[ℝ] Phase P.n) =
      (↑ambientSkew⁻¹ : RealFrameAmbient →L[ℝ] RealFrameAmbient).comp (oneDatePhasePhysicalCap P j hD) := by
  let J := (↑(positionMomentumUnit P.n) : Phase P.n →L[ℝ] Phase P.n)
  let Ji := (↑(positionMomentumUnit P.n)⁻¹ : Phase P.n →L[ℝ] Phase P.n)
  let K := (↑ambientSkew : RealFrameAmbient →L[ℝ] RealFrameAmbient)
  let Ki := (↑ambientSkew⁻¹ : RealFrameAmbient →L[ℝ] RealFrameAmbient)
  let W := oneDatePhasePhysicalCap P j hD
  have hJ : J.comp Ji = ContinuousLinearMap.id ℝ _ := Units.mul_inv (positionMomentumUnit P.n)
  have hK : Ki.comp K = ContinuousLinearMap.id ℝ _ := Units.inv_mul ambientSkew
  change W.comp Ji = Ki.comp W
  calc
    W.comp Ji = Ki.comp ((K.comp W).comp Ji) := by
      rw [← comp_assoc Ki, ← comp_assoc Ki, hK, id_comp]
    _ = Ki.comp ((W.comp J).comp Ji) := by rw [phaseCap_skew P j hD]
    _ = Ki.comp W := by rw [comp_assoc W, hJ, comp_id]

/-- At every date, the same symplectic matrix used in the ordered lift
and its inverse have two-sided capped defects on the original physical
amplitude space. The endpoint uses the smallness premise of
`CompactTransport.endpoint`. The Gronwall majorant uses only the original
weighted frame and velocity maps and the unweighted factors shown below. -/
theorem oneDatePhysicalCappedTransport_path
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {J₀ : (E →L[ℝ] E)ˣ} {A Δ : E →L[ℝ] Phase P.n}
    (T : CompactTransport (positionMomentumUnit P.n) J₀ A Δ)
    (hSmall : (transportMajorant (positionMomentumUnit P.n) J₀ A Δ : ℝ) ≤ Real.log (3 / 2))
    (j : ℕ) {D : ℝ} (hD : 1 ≤ D) {C : ℝ}
    (hC : ∀ s ∈ Icc (0 : ℝ) 1,
      let W := oneDatePhasePhysicalCap P j hD
      let v := ‖W.comp (T.velocity s)‖
      let l := ‖W.comp (T.frame s)‖ * ‖(↑J₀⁻¹ : E →L[ℝ] E)‖
      2 * (v * l) + l^2 * (‖T.frame s‖ *
        (‖(↑(positionMomentumUnit P.n) : Phase P.n →L[ℝ] Phase P.n)‖ * ‖T.velocity s‖)) ≤ C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let W := oneDatePhasePhysicalCap P j hD
    ∃ U : (Phase P.n →L[ℝ] Phase P.n)ˣ, (↑U : Phase P.n →L[ℝ] Phase P.n) =
      phaseMap P.n (T.classical.matrix t) ∧
      ‖W.comp (((↑U : Phase P.n →L[ℝ] Phase P.n) - 1).comp W.adjoint)‖ ≤ gronwallBound 0 C C t ∧
      ‖W.comp (((↑U⁻¹ : Phase P.n →L[ℝ] Phase P.n) - 1).comp W.adjoint)‖ ≤ gronwallBound 0 C C t := by
  intro W
  have hj := phaseCap_skew P j hD
  have hadj : W.comp (↑(positionMomentumUnit P.n) : Phase P.n →L[ℝ] Phase P.n).adjoint =
      (↑ambientSkew : RealFrameAmbient →L[ℝ] RealFrameAmbient).adjoint.comp W := by
    rw [positionMomentumUnit_adjoint, ambientSkew_adjoint, comp_neg, neg_comp, hj]
  obtain ⟨hk, hkInv⟩ := ambientSkew_norms
  have hGenerator (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      let v := ‖(↑ambientSkew : RealFrameAmbient →L[ℝ] RealFrameAmbient)‖ * ‖W.comp (T.velocity s)‖
      let l := ‖(↑ambientSkew : RealFrameAmbient →L[ℝ] RealFrameAmbient)‖ *
        (‖W.comp (T.frame s)‖ * ‖(↑J₀⁻¹ : E →L[ℝ] E)‖)
      ‖(↑ambientSkew⁻¹ : RealFrameAmbient →L[ℝ] RealFrameAmbient)‖ * (2 * (v * l) + l^2 *
        (‖T.frame s‖ * (‖(↑(positionMomentumUnit P.n) : Phase P.n →L[ℝ] Phase P.n)‖ * ‖T.velocity s‖))) ≤ C := by
    let v := ‖W.comp (T.velocity s)‖
    let l := ‖W.comp (T.frame s)‖ * ‖(↑J₀⁻¹ : E →L[ℝ] E)‖
    let m := ‖T.frame s‖ *
      (‖(↑(positionMomentumUnit P.n) : Phase P.n →L[ℝ] Phase P.n)‖ * ‖T.velocity s‖)
    let k := ‖(↑ambientSkew : RealFrameAmbient →L[ℝ] RealFrameAmbient)‖
    let q := ‖(↑ambientSkew⁻¹ : RealFrameAmbient →L[ℝ] RealFrameAmbient)‖
    change q * (2 * ((k * v) * (k * l)) + (k * l)^2 * m) ≤ C
    have hv : k * v ≤ v := mul_le_of_le_one_left (norm_nonneg _) hk
    have hl : k * l ≤ l := mul_le_of_le_one_left (by positivity) hk
    calc
      _ ≤ 1 * (2 * (v * l) + l^2 * m) := by gcongr
      _ = _ := one_mul _
      _ ≤ _ := hC s hs
  obtain ⟨U, hU, hFor, hInv⟩ := oneDateMetaplecticCappedTransport_path T
    (positionMomentumUnit_coe P.n) (near_of_log hSmall) W ambientSkew
    (oneDatePhasePhysicalCap_expansive P j hD) hj hadj (phaseCap_skew_inv P j hD) hGenerator ht
  refine ⟨U, hU, hFor, hInv.trans ?_⟩
  have h₀ : 0 ≤ gronwallBound 0 C C t := (norm_nonneg _).trans hFor
  calc
    _ ≤ (1 * gronwallBound 0 C C t) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hkInv h₀) hk (norm_nonneg _) (by positivity)
    _ = _ := by rw [one_mul, mul_one]

/-- A common frame and velocity majorant prices every cap for the same
forward and inverse operators. -/
theorem oneDatePhysicalCappedTransport_uniform
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {J₀ : (E →L[ℝ] E)ˣ} {A Δ : E →L[ℝ] Phase P.n}
    (T : CompactTransport (positionMomentumUnit P.n) J₀ A Δ)
    (hSmall : (transportMajorant (positionMomentumUnit P.n) J₀ A Δ : ℝ) ≤ Real.log (3 / 2))
    (j : ℕ) {C : ℝ}
    (hC : ∀ (D : ℝ) (hD : 1 ≤ D) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      let W := oneDatePhasePhysicalCap P j hD
      let v := ‖W.comp (T.velocity s)‖
      let l := ‖W.comp (T.frame s)‖ * ‖(↑J₀⁻¹ : E →L[ℝ] E)‖
      2 * (v * l) + l^2 * (‖T.frame s‖ *
        (‖(↑(positionMomentumUnit P.n) : Phase P.n →L[ℝ] Phase P.n)‖ * ‖T.velocity s‖)) ≤ C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ U : (Phase P.n →L[ℝ] Phase P.n)ˣ, (↑U : Phase P.n →L[ℝ] Phase P.n) =
      phaseMap P.n (T.classical.matrix t) ∧
      ∀ (D : ℝ) (hD : 1 ≤ D),
        let W := oneDatePhasePhysicalCap P j hD
        ‖W.comp (((↑U : Phase P.n →L[ℝ] Phase P.n) - 1).comp W.adjoint)‖ ≤ gronwallBound 0 C C t ∧
        ‖W.comp (((↑U⁻¹ : Phase P.n →L[ℝ] Phase P.n) - 1).comp W.adjoint)‖ ≤ gronwallBound 0 C C t := by
  obtain ⟨U, hU, _, _⟩ :=
    oneDatePhysicalCappedTransport_path P T hSmall j (le_refl 1) (hC 1 (le_refl 1)) ht
  refine ⟨U, hU, fun D hD => ?_⟩
  obtain ⟨U', hU', hFor, hInv⟩ := oneDatePhysicalCappedTransport_path P T hSmall j hD (hC D hD) ht
  rw [show U = U' from Units.ext (hU.trans hU'.symm)]
  exact ⟨hFor, hInv⟩

/-- The matrices bounded above carry the literal physical Weyl labels
under the ordered lift and its inverse. -/
theorem oneDatePhysicalCappedLift_weyl {c : Constants} (x : Realized c)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {J₀ : (E →L[ℝ] E)ˣ} {A Δ : E →L[ℝ] Phase P.n}
    (T : CompactTransport (positionMomentumUnit P.n) J₀ A Δ)
    (hSmall : (transportMajorant (positionMomentumUnit P.n) J₀ A Δ : ℝ) ≤ Real.log (3 / 2))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (U : (Phase P.n →L[ℝ] Phase P.n)ˣ)
    (hU : (↑U : Phase P.n →L[ℝ] Phase P.n) = phaseMap P.n (T.classical.matrix t)) :
    let V := pathLift x P.modes P.valid P.gram T.classical (near_of_log hSmall) t
    ∀ z v, V (x.F.D (P.amplitudeAt z) v) =
      x.F.D (P.amplitudeAt ((↑U : Phase P.n →L[ℝ] Phase P.n) z)) (V v) ∧
      V.symm (x.F.D (P.amplitudeAt z) v) =
        x.F.D (P.amplitudeAt ((↑U⁻¹ : Phase P.n →L[ℝ] Phase P.n) z)) (V.symm v) := by
  intro V
  have hFor (z : Phase P.n) (v : x.H.E) : V (x.F.D (P.amplitudeAt z) v) =
      x.F.D (P.amplitudeAt ((↑U : Phase P.n →L[ℝ] Phase P.n) z)) (V v) := by
    have hz : (((↑U : Phase P.n →L[ℝ] Phase P.n) z).ofLp) =
        Matrix.mulVec (T.classical.matrix t) z.ofLp := by
      rw [hU]
      exact Matrix.ofLp_toEuclideanCLM _ _
    simpa only [PhaseChart.amplitudeAt, hz] using
      pathLift_weyl x P.modes P.valid P.gram T.classical (near_of_log hSmall) t ht z.ofLp v
  intro z v
  refine ⟨hFor z v, ?_⟩
  apply V.injective
  rw [V.apply_symm_apply, hFor, V.apply_symm_apply]
  have hz : (↑U : Phase P.n →L[ℝ] Phase P.n) ((↑U⁻¹ : Phase P.n →L[ℝ] Phase P.n) z) = z :=
    congrArg (fun B : Phase P.n →L[ℝ] Phase P.n => B z) (Units.mul_inv U)
  rw [hz]

end Chart

end QG.Scalar.Laboratory
