import QG.Scalar.Measurements.NullFaces.Operators.FaceSystemInverseForm
import QG.Scalar.Measurements.NullFaces.Operators.FaceSystemDyadicWeight
import QG.Scalar.Fields.Operators.Ordinary

/-! The two ordinary one-leg kernels, with their exact weighted mass and
their signed representation of the Stone generator on the original cut. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition

open private dm_zero_probability one_mode_pair one_mode_norm_sq from QG.Boson.Removal.Linear

def faceOrdinaryCreationKernel (f : Amp) (p : Modes 1 × Modes 0) : ℂ := modeProd f p.1

def faceOrdinaryLoweringKernel (f : Amp) (p : Modes 0 × Modes 1) : ℂ := conj (modeProd f p.2)

private theorem faceOrdinaryCreation_weight (ω : Space3 → ℝ) (f : Amp) :
    faceWickWeightedKernel ω (faceOrdinaryCreationKernel f) =
      modeProd (weightAmp (fun k => 1 + (Real.sqrt (ω k))⁻¹) f) ∘ Prod.fst := by
  funext p
  simp [faceWickWeightedKernel, faceWickWeight, modeProd, faceOrdinaryCreationKernel, weightAmp, smul_eq_mul]

private theorem faceOrdinaryLowering_weight (ω : Space3 → ℝ) (f : Amp) :
    faceWickWeightedKernel ω (faceOrdinaryLoweringKernel f) =
      (fun a => conj (modeProd (weightAmp (fun k => 1 + (Real.sqrt (ω k))⁻¹) f) a)) ∘ Prod.snd := by
  funext p
  simp [faceWickWeightedKernel, faceWickWeight, modeProd, faceOrdinaryLoweringKernel, weightAmp, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_inv]

set_option maxHeartbeats 750000 in
theorem faceOrdinaryCreation_mass (ω : Space3 → ℝ) {f : Amp} (hf : Amplitude f)
    (hW : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (ω k))⁻¹) f)) :
    let K := faceOrdinaryCreationKernel f
    MemLp K 2 ((dm 1).prod (dm 0)) ∧
      MemLp (faceWickWeightedKernel ω K) 2 ((dm 1).prod (dm 0)) ∧
      (∫ p, ‖faceWickWeightedKernel ω K p‖ ^ 2 ∂(dm 1).prod (dm 0)) =
        normAmp (weightAmp (fun k => 1 + (Real.sqrt (ω k))⁻¹) f) ^ 2 := by
  dsimp only
  let _ := dm_zero_probability
  have hfst : MeasurePreserving (Prod.fst : Modes 1 × Modes 0 → Modes 1)
      ((dm 1).prod (dm 0)) (dm 1) := measurePreserving_fst
  rw [faceOrdinaryCreation_weight]
  refine ⟨(modeProd_memLp hf).comp_measurePreserving hfst,
    (modeProd_memLp hW).comp_measurePreserving hfst, ?_⟩
  let g := weightAmp (fun k => 1 + (Real.sqrt (ω k))⁻¹) f
  change (∫ p : Modes 1 × Modes 0, ‖modeProd g p.1‖ ^ 2 ∂(dm 1).prod (dm 0)) = normAmp g ^ 2
  rw [integral_fun_fst (fun p : Modes 1 => ‖modeProd g p‖ ^ 2), measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul]
  exact one_mode_norm_sq hW

set_option maxHeartbeats 750000 in
theorem faceOrdinaryLowering_mass (ω : Space3 → ℝ) {f : Amp} (hf : Amplitude f)
    (hW : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (ω k))⁻¹) f)) :
    let K := faceOrdinaryLoweringKernel f
    MemLp K 2 ((dm 0).prod (dm 1)) ∧
      MemLp (faceWickWeightedKernel ω K) 2 ((dm 0).prod (dm 1)) ∧
      (∫ p, ‖faceWickWeightedKernel ω K p‖ ^ 2 ∂(dm 0).prod (dm 1)) =
        normAmp (weightAmp (fun k => 1 + (Real.sqrt (ω k))⁻¹) f) ^ 2 := by
  dsimp only
  let _ := dm_zero_probability
  have hsnd : MeasurePreserving (Prod.snd : Modes 0 × Modes 1 → Modes 1)
      ((dm 0).prod (dm 1)) (dm 1) := measurePreserving_snd
  rw [faceOrdinaryLowering_weight]
  refine ⟨(modeProd_memLp hf).star.comp_measurePreserving hsnd,
    (modeProd_memLp hW).star.comp_measurePreserving hsnd, ?_⟩
  simp only [Function.comp_apply, RCLike.norm_conj]
  let g := weightAmp (fun k => 1 + (Real.sqrt (ω k))⁻¹) f
  change (∫ p : Modes 0 × Modes 1, ‖modeProd g p.2‖ ^ 2 ∂(dm 0).prod (dm 1)) = normAmp g ^ 2
  rw [integral_fun_snd (fun p : Modes 1 => ‖modeProd g p‖ ^ 2), measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul]
  exact one_mode_norm_sq hW

set_option maxHeartbeats 1200000 in
/-- The signed one-leg pairings identify any ordinary Stone generator on
every vector of the same dyadic cut. -/
theorem faceOrdinaryCut_normal {H : Hilbert} {c : Constants} (F : Fock H c.hbar)
    {R : ℝ} (hR : 0 < R) (D : ℝ) {f : Amp} (hf : Amplitude f)
    (hfW : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) f)) :
    let S := faceFockSectors F
    let P := (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)).P (Iic D)
    ∃ T : Op H, ∀ x, P x = x →
      (∀ X : Spectrum H, Stone X (fun t : ℝ => S.displacement (t • f)) → Graph X.operator x (T x)) ∧
      ∀ z, ⟪z,T x⟫_ℂ = -Complex.I *
        (normal S (faceOrdinaryCreationKernel f) z x - normal S (faceOrdinaryLoweringKernel f) z x) := by
  intro S P
  let _ := dm_zero_probability
  let E := S.jointEnergy c.hbar 0
  let I := graphInverse E
  let h := leg c.hbar 0
  have hE := S.jointScale c.quantum (s := 0) le_rfl
  have hI : InverseWaves S h I := faceJointInverseWaves S c.quantum
  have hm : Measurable h := by
    change Measurable (fun k : Space3 => c.hbar * ‖k‖ + 0)
    fun_prop
  have h₀ (k : Space3) : 0 ≤ h k := by
    simpa only [h, leg, add_zero] using mul_nonneg c.quantum.le (norm_nonneg k)
  have hPos (k : Space3) (hk : k ≠ 0) : 0 < h k := by
    simpa only [h, leg, add_zero] using mul_pos c.quantum (norm_pos_iff.mpr hk)
  have hfH : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (h k))⁻¹) f) := by
    simpa only [h, leg, add_zero] using faceDyadicWeightedAmplitude c hR hf hfW
  obtain ⟨h10, hW10, _⟩ := faceOrdinaryCreation_mass h hf hfH
  obtain ⟨h01, hW01, _⟩ := faceOrdinaryLowering_mass h hf hfH
  obtain ⟨T10, hT10⟩ := faceWickInverse_form S hm h₀ hPos hI (by decide) h10 hW10
  obtain ⟨T01, hT01⟩ := faceWickInverse_form S hm h₀ hPos hI (by decide) h01 hW01
  let U : Op H := -Complex.I • (T10 - T01)
  have hPair (z x : H.E) : ⟪z,U x⟫_ℂ = -Complex.I *
      (normal S (faceOrdinaryCreationKernel f) z (I 1 x) -
        normal S (faceOrdinaryLoweringKernel f) z (I 1 x)) := by
    simp only [U, smul_apply, sub_apply, inner_smul_right, inner_sub_right, hT10, hT01]
  have hs10 (u v : realFrameSpace) : symbol (faceOrdinaryCreationKernel f)
      (configuration u) (configuration v) = pairAmp (configuration u) f := by
    calc
      _ = ∫ p : Modes 1 × Modes 0, conj (modeProd (configuration u) p.1) * modeProd f p.1
              ∂(dm 1).prod (dm 0) := by simp [symbol, faceOrdinaryCreationKernel, modeProd, mul_comm]
      _ = _ := by
        rw [integral_fun_fst (fun x : Modes 1 => conj (modeProd (configuration u) x) * modeProd f x),
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        exact one_mode_pair (config_valid u) hf
  have hs01 (u v : realFrameSpace) : symbol (faceOrdinaryLoweringKernel f)
      (configuration u) (configuration v) = pairAmp f (configuration v) := by
    calc
      _ = ∫ p : Modes 0 × Modes 1, conj (modeProd f p.2) * modeProd (configuration v) p.2
              ∂(dm 0).prod (dm 1) := by simp [symbol, faceOrdinaryLoweringKernel, modeProd]
      _ = _ := by
        rw [integral_fun_snd (fun x : Modes 1 => conj (modeProd f x) * modeProd (configuration v) x),
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        exact one_mode_pair hf (config_valid v)
  have hGraph (X : Spectrum H) (hX : Stone X (fun t : ℝ => S.displacement (t • f))) :
      ∀ x, Graph X.operator (I 1 x) (U x) := by
    apply faceCoherentGraph_extend S c.quantum hE.nonnegative (hE.core zero_le_one) U
    intro v
    obtain ⟨y, hy, hOrd⟩ := QG.Scalar.Fields.ordinary_graph S hf (config_valid v) hX
    refine ⟨y, hy, fun x u hx => ?_⟩
    rw [hPair, hx, normal_coherent S h10 (config_valid u) (config_valid v),
      normal_coherent S h01 (config_valid u) (config_valid v), hOrd (config_valid u)]
    change -Complex.I * (symbol _ _ _ * _ - symbol _ _ _ * _) = _
    rw [hs10, hs01]
    ring
  obtain ⟨W, hW⟩ := faceDyadicCut_graphInverse F c.quantum hR D
  refine ⟨U.comp W, fun x hx => ⟨fun X hX => ?_, fun z => ?_⟩⟩
  · have h := hGraph X hX (W x)
    rwa [hW x hx] at h
  · rw [ContinuousLinearMap.comp_apply, hPair, hW x hx]

end QG.Scalar.Laboratory
