import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPositionReadTrace
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingRetainedSupport

/-! Compact position labels for the actual half-threshold scalar-plus-TT read. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Recognition QG.Boson
open MeasureTheory hiding average
open scoped Classical ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingPhysicalCollarLabels

open PressureFillingLocalRank (componentRead_norm halfThreshold_of_hilbertSchmidt compactLabel_of_factor)
open PressureFillingOneParticle (momentumAmp physicalAmp)
open PressureFillingPositionReadTrace (gateAnnulus smoothPositionRead_gate_trace)
open PressureFillingRetainedRange (retained)
open PressureFillingRetainedSupport (fillingTT_gate_adjoint)
open PressureFillingSemiclassical (Spatial radialGate radialGate_support
  realMultiplier realMultiplier_ae realMultiplier_inner realMultiplier_norm)
open PressureFillingTensorRead (positionHilbert smoothPositionRead)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators componentOperator
  componentBasis spatial_countable_basis_exists)
open PressureFillingWeylTraceRemainder (fillingTT_gate)
open private average from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct
open private Fourier_component_gate_read from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSharpNorm

/-- All Cartesian entries of the literal gate satisfy the same Fourier law,
almost everywhere in the cycle coordinates of the position chart. -/
theorem componentGate_momentumAmp {b α β δ ε αGate βGate d K : ℝ}
    (W : FillingOperators b α β δ ε αGate βGate d K) (h : ComponentSpace Component) :
    ∀ᵐ p ∂volume, ∀ i : Component,
      momentumAmp (componentOperator W.gate h) p i =
        ∑ j, fillingTT_gate αGate βGate d ((K / (2 * Real.pi))⁻¹ • p) i j * momentumAmp h p j := by
  filter_upwards [ae_all_iff.mpr (Fourier_component_gate_read W.gate_read h)] with p hp i
  have hAvg : average K p 0 = (K / (2 * Real.pi))⁻¹ • p := by
    change (K / (2 * Real.pi))⁻¹ • (p + (1 / 2 : ℝ) • (0 : Space3)) = _
    rw [smul_zero, add_zero]
  change (𝓕 (componentOperator W.gate h i) : Spatial) p =
    ∑ j, fillingTT_gate αGate βGate d ((K / (2 * Real.pi))⁻¹ • p) i j * (𝓕 (h j) : Spatial) p
  rw [← hAvg]
  exact hp i

/-- The original physical Fourier label has the exact scalar-plus-TT
matrix at the scaled physical momentum, including the radial weight. -/
theorem componentGate_physicalAmp {b α β δ ε αGate βGate d K : ℝ}
    (hK : 0 < K) (W : FillingOperators b α β δ ε αGate βGate d K)
    {a : ℝ} (ha : 0 < a) (h : ComponentSpace Component) :
    ∀ᵐ p ∂volume, ∀ i : Component,
      physicalAmp a (componentOperator W.gate h) p i =
        ∑ j, fillingTT_gate αGate βGate d ((a / K) • p) i j * physicalAmp a h p j := by
  have hScale : a / (2 * Real.pi) ≠ 0 := by positivity
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hScale).ae
    (componentGate_momentumAmp W h)] with p hp i
  have hMomentum : (K / (2 * Real.pi))⁻¹ • ((a / (2 * Real.pi)) • p) = (a / K) • p := by
    rw [smul_smul]
    congr 1
    field_simp [hK.ne', Real.pi_ne_zero]
  change ∀ i : Component, momentumAmp (componentOperator W.gate h) ((a / (2 * Real.pi)) • p) i =
    ∑ j, fillingTT_gate αGate βGate d
      ((K / (2 * Real.pi))⁻¹ • ((a / (2 * Real.pi)) • p)) i j *
      momentumAmp h ((a / (2 * Real.pi)) • p) j at hp
  rw [hMomentum] at hp
  simp only [physicalAmp, dilate, hp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The original physical momentum label vanishes outside the rescaled
strict annulus of the gate. -/
theorem componentGate_physicalAmp_support {b α β δ ε αGate βGate d K : ℝ}
    (hK : 0 < K) (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (W : FillingOperators b α β δ ε αGate βGate d K)
    {a : ℝ} (ha : 0 < a) (h : ComponentSpace Component) :
    ∀ᵐ p ∂volume, ¬ (αGate * K / a < ‖p‖ ∧ ‖p‖ < βGate * K / a) →
      physicalAmp a (componentOperator W.gate h) p = 0 := by
  have haK : 0 < a / K := div_pos ha hK
  filter_upwards [componentGate_physicalAmp hK W ha h] with p hp hOff
  have hRadial : radialGate αGate βGate d ‖(a / K) • p‖ = 0 := by
    by_contra h
    obtain ⟨hl, hu⟩ := radialGate_support hβGate hd (norm_nonneg _) h
    rw [norm_smul, Real.norm_of_nonneg haK.le, div_mul_eq_mul_div, lt_div_iff₀ hK] at hl
    rw [norm_smul, Real.norm_of_nonneg haK.le, div_mul_eq_mul_div, div_lt_iff₀ hK] at hu
    apply hOff
    constructor
    · exact (div_lt_iff₀ ha).mpr (by rwa [mul_comm ‖p‖])
    · exact (lt_div_iff₀ ha).mpr (by rwa [mul_comm ‖p‖])
  funext i
  rw [hp i]
  simp [fillingTT_gate, hRadial]

/-- The norm-two adjoint inverse of the tapered read supplies a single
linear input map supported in the chosen collar, whose exact label is
obtained by applying the original gate. -/
theorem compactLabel_taperedGate {b α β δ ε αGate βGate d K : ℝ}
    (W : FillingOperators b α β δ ε αGate βGate d K)
    {t : Set Space3} {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → m x = 0)
    (S : Submodule ℂ positionHilbert.E) (L : S →L[ℂ] positionHilbert.E) (hL : ‖L‖ ≤ 2)
    (hInv : ∀ u, ((smoothPositionRead hm hb).comp (componentOperator W.gate)).adjoint
      (L u) = (u : positionHilbert.E)) :
    ∃ F : S →L[ℂ] positionHilbert.E, ‖F‖ ≤ 2 ∧
      (∀ u, componentOperator W.gate (F u) = (u : positionHilbert.E)) ∧
      (∀ u, F u ∈ Set.range (smoothPositionRead hm hb)) ∧
      ∀ u j, ∀ᵐ x ∂volume, x ∉ t → F u j x = 0 := by
  let χ := smoothPositionRead hm hb
  let G := componentOperator W.gate
  have hχ : ‖χ‖ ≤ 1 := componentRead_norm _ (realMultiplier_norm hm hb)
  have hχsa : IsSelfAdjoint χ := by
    apply LinearMap.IsSymmetric.isSelfAdjoint
    intro v w
    change ⟪χ v, w⟫_ℂ = ⟪v, χ w⟫_ℂ
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => realMultiplier_inner hm hb (v j) (w j)
  obtain ⟨F, hF, hLabel, hRange⟩ :=
    compactLabel_of_factor (H := positionHilbert) G χ hχ hχsa S L hL
      (by simpa only [G, χ, fillingTT_gate_adjoint W] using hInv)
  refine ⟨F, hF, hLabel, hRange, ?_⟩
  intro u j
  obtain ⟨v, hv⟩ := hRange u
  rw [← hv]
  filter_upwards [realMultiplier_ae hm hb (v j), hMask] with x hMul hCut hx
  change realMultiplier hm hb (v j) x = 0
  rw [hMul, hCut hx, Complex.ofReal_zero, zero_mul]

set_option maxHeartbeats 1500000 in
/-- One half-threshold space works for the entire linear family of retained
labels. Its collar input map has norm at most two and gives the exact
physical Fourier label at every positive chart length. -/
theorem taperedGate_halfThreshold_collar {b α β δ ε αGate βGate d K : ℝ} (hK : 0 < K)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (W : FillingOperators b α β δ ε αGate βGate d K)
    {t : Set Space3} (ht : MeasurableSet t) (hν : volume t < ∞)
    {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → m x = 0) :
    let G : Op positionHilbert := componentOperator W.gate
    let A : Op positionHilbert := (smoothPositionRead hm hb).comp G
    let V := (Fintype.card Component : ℝ) *
      ((((2 * Real.pi) ^ 3)⁻¹ * (volume (gateAnnulus αGate βGate K)).toReal) * (volume t).toReal)
    ∃ (ι : Type) (e : HilbertBasis ι ℂ positionHilbert.E) (w : ι → ℝ) (keep : Finset ι),
      (∀ i, (A.adjoint.comp A) (e i) = (w i : ℂ) • e i) ∧
      (∀ i, i ∈ keep ↔ (1 / 2 : ℝ) ≤ w i) ∧
      (Module.finrank ℂ (retained e keep) : ℝ) ≤ 2 * V ∧
      (∀ v : positionHilbert.E, ‖v - (retained e keep).starProjection v‖ ^ 2 ≤
        2 * (‖v‖ ^ 2 - ‖A v‖ ^ 2)) ∧
      ∃ F : retained e keep →L[ℂ] positionHilbert.E, ‖F‖ ≤ 2 ∧
        (∀ u, G (F u) = (u : positionHilbert.E)) ∧
        (∀ (u : retained e keep) (j : Component), ∀ᵐ x ∂volume, x ∉ t → F u j x = 0) ∧
        ∀ (u : retained e keep) {a : ℝ}, 0 < a → ∀ᵐ p ∂volume,
          (∀ i : Component, physicalAmp a (u : positionHilbert.E) p i =
            ∑ j, fillingTT_gate αGate βGate d ((a / K) • p) i j * physicalAmp a (F u) p j) ∧
          (¬ (αGate * K / a < ‖p‖ ∧ ‖p‖ < βGate * K / a) →
            physicalAmp a (u : positionHilbert.E) p = 0) := by
  intro G A V
  obtain ⟨ι, _, ⟨e⟩⟩ := spatial_countable_basis_exists
  let f : HilbertBasis (Component × ι) ℂ positionHilbert.E := componentBasis e
  obtain ⟨hA, hSum, hTrace⟩ :=
    smoothPositionRead_gate_trace f hK hαGate hβGate hd W ht hν hm hb hMask
  obtain ⟨κ, D, w, keep, hE, hKeep, hDim, hErr, L, hL, hInv, _⟩ :=
    halfThreshold_of_hilbertSchmidt (H := positionHilbert) A hA f hSum hTrace
  obtain ⟨F, hF, hLabel, _, hCollar⟩ :=
    compactLabel_taperedGate W hm hb hMask (retained D keep) L hL hInv
  refine ⟨κ, D, w, keep, hE, hKeep, hDim, hErr, F, hF, hLabel, hCollar, ?_⟩
  intro u a ha
  rw [← hLabel u]
  exact (componentGate_physicalAmp hK W ha (F u)).and
    (componentGate_physicalAmp_support hK hβGate hd W ha (F u))

end QG.Scalar.Binding.PressureFillingPhysicalCollarLabels
