import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickMomentumWeight
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhaseGraph

/-! Uniform coefficient estimates with the diagonal dyadic momentum weights. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open QG.Scalar.Evaporation.TerminalPhaseGraph QG.Scalar.Evaporation.TerminalMarkedProjection
open scoped InnerProductSpace TensorProduct

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open private whiteVal from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph
open private whiteDyadic_disjoint from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts
open private tensorCoeff_square_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhaseGraph
open private eval_pure tensor3_induction eval_add from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalMarkedProjection

/-- Capped lower dyadic representative of one physical momentum power. -/
def oneDateDyadicCubicWeight (m : ℕ) (D : ℝ) (j : ℤ) : ℝ :=
  min D ((1 + (2 : ℝ)^j)^m)

private def cappedPhysicalWeight (m : ℕ) (D : ℝ) (p : Space3) : ℝ :=
  min D ((1 + ‖p‖)^m)

private def cappedDyadicWeight (J : Finset ℤ) (m : ℕ) (D : ℝ) (p : Space3) : ℝ :=
  ∑ j ∈ J, (whiteDyadicBand j).indicator (fun _ => oneDateDyadicCubicWeight m D j) p

private theorem cappedDyadicWeight_measurable (J : Finset ℤ) (m : ℕ) (D : ℝ) :
    Measurable (cappedDyadicWeight J m D) :=
  Finset.measurable_sum _ fun j _ =>
    measurable_const.indicator (measurableSet_whiteDyadicBand j)

private theorem cappedDyadicWeight_onBand (J : Finset ℤ) (m : ℕ) (D : ℝ) {j : ℤ}
    (hj : j ∈ J) {p : Space3} (hp : p ∈ whiteDyadicBand j) :
    cappedDyadicWeight J m D p = oneDateDyadicCubicWeight m D j := by
  unfold cappedDyadicWeight
  rw [Finset.sum_eq_single_of_mem j hj, Set.indicator_of_mem hp]
  intro k _ hkj
  exact Set.indicator_of_notMem (fun hk => Set.disjoint_left.mp (whiteDyadic_disjoint hkj) hk hp) _

private theorem cappedPhysicalWeight_pos (m : ℕ) {D : ℝ} (hD : 1 ≤ D) (p : Space3) :
    0 < cappedPhysicalWeight m D p :=
  lt_min (zero_lt_one.trans_le hD) (by positivity)

private theorem cappedDyadicWeight_le (J : Finset ℤ) (m : ℕ) {D : ℝ} (hD : 1 ≤ D)
    (p : Space3) :
    0 ≤ cappedDyadicWeight J m D p ∧
      cappedDyadicWeight J m D p ≤ cappedPhysicalWeight m D p := by
  by_cases h : ∃ j ∈ J, p ∈ whiteDyadicBand j
  · obtain ⟨j, hj, hp⟩ := h
    rw [cappedDyadicWeight_onBand J m D hj hp]
    have hLow := hp.1
    exact ⟨le_min (zero_le_one.trans hD) (by positivity),
      min_le_min_left _ (pow_le_pow_left₀ (by positivity) (by linarith) _)⟩
  · push Not at h
    have hz : cappedDyadicWeight J m D p = 0 :=
      Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (h j hj) _
    rw [hz]
    exact ⟨le_rfl, (cappedPhysicalWeight_pos m hD p).le⟩

private def cappedDyadicRatio (J : Finset ℤ) (m : ℕ) (D : ℝ) (p : Space3) : ℝ :=
  cappedDyadicWeight J m D p / cappedPhysicalWeight m D p

private theorem cappedDyadicRatio_measurable (J : Finset ℤ) (m : ℕ) (D : ℝ) :
    Measurable (cappedDyadicRatio J m D) := by
  apply (cappedDyadicWeight_measurable J m D).div
  unfold cappedPhysicalWeight
  fun_prop

private theorem cappedDyadicRatio_even (J : Finset ℤ) (m : ℕ) (D : ℝ) (p : Space3) :
    cappedDyadicRatio J m D (-p) = cappedDyadicRatio J m D p := by
  unfold cappedDyadicRatio cappedPhysicalWeight cappedDyadicWeight
  simp only [norm_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Set.indicator_apply, whiteDyadicBand, Set.mem_ofPred_eq, norm_neg]

private theorem cappedDyadicRatio_bound (J : Finset ℤ) (m : ℕ) {D : ℝ}
    (hD : 1 ≤ D) (p : Space3) :
    |cappedDyadicRatio J m D p| ≤ 1 := by
  have h := cappedDyadicWeight_le J m hD p
  have hp := cappedPhysicalWeight_pos m hD p
  rw [cappedDyadicRatio, abs_of_nonneg (div_nonneg h.1 hp.le), div_le_iff₀ hp, one_mul]
  exact h.2

private def cappedDyadicContraction (J : Finset ℤ) (m : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    realFrameSpace →L[ℝ] realFrameSpace :=
  whiteWickMomentumWeight (cappedDyadicRatio J m D) (cappedDyadicRatio_measurable J m D)
    (cappedDyadicRatio_even J m D) zero_le_one (cappedDyadicRatio_bound J m hD)

private theorem cappedDyadicContraction_norm (J : Finset ℤ) (m : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ‖cappedDyadicContraction J m hD‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  change ‖(cappedDyadicContraction J m hD x : RealFrameAmbient)‖ ≤ ‖(x : RealFrameAmbient)‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [whiteWickMomentumWeight_rep (cappedDyadicRatio J m D)
    (cappedDyadicRatio_measurable J m D) (cappedDyadicRatio_even J m D)
    zero_le_one (cappedDyadicRatio_bound J m hD) x] with p hp
  have hValue : (cappedDyadicContraction J m hD x : RealFrameAmbient) p =
      (cappedDyadicRatio J m D p : ℂ) • (x : RealFrameAmbient) p := by
    apply PiLp.ext
    exact congrFun hp
  rw [hValue, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (cappedDyadicRatio_bound J m hD p)

private theorem cappedDyadicContraction_adjoint (J : Finset ℤ) (m : ℕ)
    {D : ℝ} (hD : 1 ≤ D) {j : ℤ} (hj : j ∈ J)
    (x : realFrameSpace) (hx : WhiteSupported (whiteDyadicBand j) x) :
    (whiteWickTruncatedWeight m hD).adjoint ((cappedDyadicContraction J m hD).adjoint x) =
      oneDateDyadicCubicWeight m D j • x := by
  let A := cappedDyadicContraction J m hD
  let W := whiteWickTruncatedWeight m hD
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [whiteWickTruncatedWeight_adjoint_rep m hD (A.adjoint x),
    whiteWickMomentumWeight_adjoint_rep (cappedDyadicRatio J m D)
      (cappedDyadicRatio_measurable J m D) (cappedDyadicRatio_even J m D)
      zero_le_one (cappedDyadicRatio_bound J m hD) x,
    frameRep_real_smul (oneDateDyadicCubicWeight m D j) x, hx]
    with p hp hA hScale hSupp
  change frameRep (W.adjoint (A.adjoint x)) p = _
  rw [hp, hScale]
  change frameRep (A.adjoint x) p = _ at hA
  simp only [weightAmp, hA, smul_smul, ← Complex.ofReal_mul]
  change (↑(cappedPhysicalWeight m D p * cappedDyadicRatio J m D p) : ℂ) • frameRep x p =
    (↑(oneDateDyadicCubicWeight m D j) : ℂ) • frameRep x p
  by_cases h : p ∈ whiteDyadicBand j
  · have hm := (cappedPhysicalWeight_pos m hD p).ne'
    have he : cappedPhysicalWeight m D p * cappedDyadicRatio J m D p =
        oneDateDyadicCubicWeight m D j := by
      rw [cappedDyadicRatio, ← mul_div_assoc, mul_div_cancel_left₀ _ hm, cappedDyadicWeight_onBand J m D hj h]
    rw [he]
  · have hz : frameRep x p = 0 := by
      have he := hSupp h
      funext a
      change whiteVal x p a = 0
      rw [he]
      rfl
    rw [hz, smul_zero, smul_zero]

private theorem weightedEval {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (R : Tensor3 E)
    (A₁ A₂ A₃ W₁ W₂ W₃ : E →L[ℝ] E) (x y z : E) (a₁ a₂ a₃ : ℝ)
    (h₁ : W₁.adjoint (A₁.adjoint x) = a₁ • x)
    (h₂ : W₂.adjoint (A₂.adjoint y) = a₂ • y)
    (h₃ : W₃.adjoint (A₃.adjoint z) = a₃ • z) :
    eval (map3 A₁ A₂ A₃ (map3 W₁ W₂ W₃ R)) x y z = a₁ * a₂ * a₃ * eval R x y z := by
  rw [eval_map3, eval_map3, h₁, h₂, h₃]
  have hClosed : IsClosed {T : Tensor3 E |
      eval T (a₁ • x) (a₂ • y) (a₃ • z) = a₁ * a₂ * a₃ * eval T x y z} := by
    unfold eval
    have hc (u : Tensor3 E) : Continuous (fun T : Tensor3 E => ⟪T, u⟫_ℝ) :=
      UniformSpace.Completion.Continuous.inner (𝕜 := ℝ) (E := E ⊗[ℝ] (E ⊗[ℝ] E))
        (f := fun T : Tensor3 E => T) (g := fun _ : Tensor3 E => u)
        continuous_id continuous_const
    exact isClosed_eq (hc _) (Continuous.const_mul (hc _) _)
  refine tensor3_induction hClosed ?_ ?_ R
  · intro T U hT hU
    change eval T (a₁ • x) (a₂ • y) (a₃ • z) = _ at hT
    change eval U (a₁ • x) (a₂ • y) (a₃ • z) = _ at hU
    rw [eval_add, eval_add, hT, hU, mul_add]
  · intro x' y' z'
    rw [eval_pure, eval_pure]
    simp only [real_inner_smul_right]
    ring

/-- At every original prefix the fully weighted coefficient mass is
bounded by the corresponding cap-weighted Hilbert tensor. The dyadic
rounding is contractive on each leg, so no factor grows with prefix
length, band multiplicity, or the three independent caps. -/
theorem oneDateDyadicCubicMass_le (b : WhiteBasis) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b i))
    (R : WhiteTensor) (n m₁ m₂ m₃ : ℕ) {D₁ D₂ D₃ : ℝ}
    (h₁ : 1 ≤ D₁) (h₂ : 1 ≤ D₂) (h₃ : 1 ≤ D₃) :
    let a₁ := oneDateDyadicCubicWeight m₁ D₁ ∘ band
    let a₂ := oneDateDyadicCubicWeight m₂ D₂ ∘ band
    let a₃ := oneDateDyadicCubicWeight m₃ D₃ ∘ band
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (a₁ i * a₂ j * a₃ k * tensorCoeff R b i j k)^2) ≤
      ‖map3 (whiteWickTruncatedWeight m₁ h₁) (whiteWickTruncatedWeight m₂ h₂)
        (whiteWickTruncatedWeight m₃ h₃) R‖^2 := by
  intro a₁ a₂ a₃
  let J := (Finset.range n).image band
  let A₁ := cappedDyadicContraction J m₁ h₁
  let A₂ := cappedDyadicContraction J m₂ h₂
  let A₃ := cappedDyadicContraction J m₃ h₃
  let M := map3 (whiteWickTruncatedWeight m₁ h₁) (whiteWickTruncatedWeight m₂ h₂)
    (whiteWickTruncatedWeight m₃ h₃) R
  have hJ (i : Fin n) : band i ∈ J :=
    Finset.mem_image_of_mem band (Finset.mem_range.mpr i.isLt)
  have hCoeff (i j k : Fin n) : tensorCoeff (map3 A₁ A₂ A₃ M) b i j k =
      a₁ i * a₂ j * a₃ k * tensorCoeff R b i j k := by
    exact weightedEval R A₁ A₂ A₃
      (whiteWickTruncatedWeight m₁ h₁) (whiteWickTruncatedWeight m₂ h₂)
      (whiteWickTruncatedWeight m₃ h₃) (b i) (b j) (b k) (a₁ i) (a₂ j) (a₃ k)
      (cappedDyadicContraction_adjoint J m₁ h₁ (hJ i) _ (hs i))
      (cappedDyadicContraction_adjoint J m₂ h₂ (hJ j) _ (hs j))
      (cappedDyadicContraction_adjoint J m₃ h₃ (hJ k) _ (hs k))
  simp_rw [← hCoeff]
  apply (tensorCoeff_square_le b (map3 A₁ A₂ A₃ M) n).trans
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  have hOp : ‖map3 A₁ A₂ A₃‖ ≤ 1 :=
    (map3_norm_le _ _ _).trans (by
      have e₁ := cappedDyadicContraction_norm J m₁ h₁
      have e₂ := cappedDyadicContraction_norm J m₂ h₂
      have e₃ := cappedDyadicContraction_norm J m₃ h₃
      change ‖A₁‖ ≤ 1 at e₁
      change ‖A₂‖ ≤ 1 at e₂
      change ‖A₃‖ ≤ 1 at e₃
      calc
        ‖A₁‖ * ‖A₂‖ * ‖A₃‖ ≤ ‖A₁‖ * ‖A₂‖ := mul_le_of_le_one_right (by positivity) e₃
        _ ≤ ‖A₁‖ := mul_le_of_le_one_right (norm_nonneg A₁) e₂
        _ ≤ 1 := e₁)
  exact ((map3 A₁ A₂ A₃).le_opNorm M).trans (mul_le_of_le_one_left (norm_nonneg _) hOp)

end QG.Scalar.Laboratory
