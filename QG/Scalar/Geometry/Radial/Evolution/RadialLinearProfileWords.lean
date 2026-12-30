import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumWords
import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix

/-! Order-zero physical rate readouts determine all ordered words on a
regular linear radial-centre path. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow QG.Scalar.Fields
open private realInverseAngular spectralMultiplier spectralMultiplier_ae spatialWeight_measurable
  weightedSpectrum_measurable from QG.Scalar.Geometry.Dirichlet.Plancherel
open private positionWeightSix_bound from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixFourier
open private momentumWordSpectrum_cons inverseAngular_weakDerivative_of_ae
  from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumWords
open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

abbrev RadialLinearL2 := Lp ℝ 2 (volume : Measure Space3)

/-- The physical Fourier readout of a velocity or configuration-gradient
slot, including the ordered spatial word. -/
def radialLinearWord (F : Phase) (c : Component) (b : Option Axis)
    (l : List Axis) (hl : l.length ≤ 6) : RadialLinearL2 :=
  match b with
  | none => phaseSixVelocityDerivativeLp l hl c F
  | some j => phaseSixPositionDerivativeLp (l ++ [j]) (by simp)
    (by simpa using Nat.succ_le_succ hl) c F

private def positionSpectrumForWord (F : Phase) (c : Component) (j : Axis)
    (l : List Axis) (hl : l.length ≤ 6) : FourierLp :=
  spectralMultiplier (weightedSpectrum_measurable 6
    (spatialWeight_measurable (l ++ [j]) (by unfold positionFourierWeight; fun_prop)))
    (positionWeightSix_bound (by simp) (by simpa using Nat.succ_le_succ hl))
    (fourierSlot 1 c F)

private theorem positionSpectrumForWord_cons (F : Phase) (c : Component) (j i : Axis)
    (l : List Axis) (hl : (i :: l).length ≤ 6) :
    ⇑(positionSpectrumForWord F c j (i :: l) hl) =ᵐ[volume]
      derivWeight i (positionSpectrumForWord F c j l (Nat.le_of_succ_le hl)) := by
  let h := Nat.le_of_succ_le hl
  filter_upwards [spectralMultiplier_ae (weightedSpectrum_measurable 6
      (spatialWeight_measurable ((i :: l) ++ [j]) (by unfold positionFourierWeight; fun_prop)))
      (positionWeightSix_bound (by simp) (by simpa using Nat.succ_le_succ hl)) (fourierSlot 1 c F),
    spectralMultiplier_ae (weightedSpectrum_measurable 6
      (spatialWeight_measurable (l ++ [j]) (by unfold positionFourierWeight; fun_prop)))
      (positionWeightSix_bound (by simp) (by simpa using Nat.succ_le_succ h)) (fourierSlot 1 c F)]
    with k hs ht
  rw [show positionSpectrumForWord F c j (i :: l) hl k = _ from hs]
  change energyFourierWeight 6 (spatialWeight ((i :: l) ++ [j]) positionFourierWeight) k *
      fourierSlot 1 c F k = ((k i : ℂ) * Complex.I) * positionSpectrumForWord F c j l h k
  rw [show positionSpectrumForWord F c j l h k = _ from ht]
  let z := spatialWeight (l ++ [j]) positionFourierWeight k
  let u : ℂ := fourierSlot 1 c F k
  let b : ℝ := (ScalarModel.bracket k ^ 6)⁻¹
  let d : ℂ := (k i : ℂ) * Complex.I
  change (b • (d * z)) * u = d * ((b • z) * u)
  simp only [Complex.real_smul]
  ring

/-- The successive physical continuous linear readouts satisfy the
weak derivative identity on the completed phase. -/
theorem radial_linear_word_weak (F : Phase) (c : Component) (b : Option Axis)
    (i : Axis) (l : List Axis) (hl : (i :: l).length ≤ 6) (q : Test) :
    ⟪scalarL2 q, radialLinearWord F c b (i :: l) hl⟫_ℝ =
      -⟪scalarL2 (testD i q), radialLinearWord F c b l (Nat.le_of_succ_le hl)⟫_ℝ := by
  cases b with
  | none => exact inverseAngular_weakDerivative_of_ae i (momentumWordSpectrum_cons F i l hl c) q
  | some j => exact inverseAngular_weakDerivative_of_ae i (positionSpectrumForWord_cons F c j i l hl) q

/-- Equality on one uncommuted observed field extends to every ordered
word when the other family follows the same weak differentiation. -/
theorem radial_linear_word_eq_of_zero (F : Phase) (c : Component) (b : Option Axis)
    (U : (l : List Axis) → l.length ≤ 6 → RadialLinearL2)
    (hZero : radialLinearWord F c b [] (by simp) = U [] (by simp))
    (hWeak : ∀ i l (hl : (i :: l).length ≤ 6) (q : Test),
      ⟪scalarL2 q, U (i :: l) hl⟫_ℝ = -⟪scalarL2 (testD i q), U l (Nat.le_of_succ_le hl)⟫_ℝ) :
    ∀ l hl, radialLinearWord F c b l hl = U l hl := by
  intro l hl
  induction l with
  | nil => exact hZero
  | cons i l ih =>
    let a := radialLinearWord F c b (i :: l) hl
    let d := U (i :: l) hl
    have ht (q : Test) : ⟪scalarL2 q, a⟫_ℝ = ⟪scalarL2 q, d⟫_ℝ := by
      exact (radial_linear_word_weak F c b i l hl q).trans
        ((congrArg (fun x => -⟪scalarL2 (testD i q), x⟫_ℝ) (ih (Nat.le_of_succ_le hl))).trans
        (hWeak i l hl q).symm)
    have hDense : DenseRange scalarL2 :=
      SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℝ) (μ := (volume : Measure Space3))
        (p := 2) (by norm_num)
    have hInner (z : RadialLinearL2) : ⟪z, a⟫_ℝ = ⟪z, d⟫_ℝ :=
      hDense.induction_on z (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) ht
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_right, hInner, sub_self]

theorem radial_linear_word_eq_of_spatial (F : Phase) (c : Component) (b : Option Axis)
    (X : Function3) (H : SpatialLpJets 2 6 X)
    (hZero : radialLinearWord F c b [] (by simp) = H.value.toLp X) :
    ∀ l hl, radialLinearWord F c b l hl = (H.mem l hl).toLp (spatialDerivative X l) := by
  apply radial_linear_word_eq_of_zero F c b _ hZero
  intro i l hl q
  let f := spatialDerivative X l
  have hf : ContDiff ℝ 1 f := spatial_smooth H.smooth l 1
  have hf₀ : MemLp f 2 volume := H.mem l (Nat.le_of_succ_le hl)
  have hf₁ : MemLp (partialD f i) 2 volume := H.mem (i :: l) hl
  have hPair (g : Test) {u : Function3} (hu : MemLp u 2 volume) :
      ⟪scalarL2 g, hu.toLp u⟫_ℝ = ∫ x, g x * u x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [g.coeFn_toLp 2 volume, hu.coeFn_toLp] with x hg hx
    change ⟪g.toLp 2 volume x, hu.toLp u x⟫_ℝ = _
    rw [hg, hx, real_inner_comm]
    rfl
  change ⟪scalarL2 q, hf₁.toLp (partialD f i)⟫_ℝ =
    -⟪scalarL2 (testD i q), hf₀.toLp f⟫_ℝ
  rw [hPair q hf₁, hPair (testD i q) hf₀]
  have hq : MemLp (fun x => q x) 2 volume := q.memLp 2 volume
  have hd : MemLp (partialD q i) 2 volume := (testD i q).memLp 2 volume
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := axis i)
    (hd.integrable_mul hf₀) (hq.integrable_mul hf₁) (hq.integrable_mul hf₀)
    (fun x _ => q.differentiableAt) (fun x _ => hf.differentiable one_ne_zero x)

end QG.Scalar.Geometry.Dirichlet
