import QG.Scalar.Measurements.NullFaces.Operators.FaceSystemInverseForm
import QG.Scalar.Measurements.NullFaces.Operators.FaceSystemDyadicWeight
import QG.Scalar.Fields.Operators.Ordinary

/-! The ordinary part of the difference between two displacement settings
is the ordinary Stone generator of their difference, on the same cut. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition

private def ordinarySymbol (f : Amp) (u v : realFrameSpace) : ℂ :=
  -Complex.I * (pairAmp (configuration u) f - pairAmp f (configuration v))

private theorem ordinarySymbol_sub {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (u v : realFrameSpace) :
    ordinarySymbol (f-g) u v = ordinarySymbol f u v - ordinarySymbol g u v := by
  have hu := config_valid u
  have hv := config_valid v
  unfold ordinarySymbol
  rw [sub_eq_add_neg f g, pair_add_right hf (amplitude_neg hg) hu,
    pair_add_left hf (amplitude_neg hg) hv, ← neg_one_smul ℂ g, pair_smul_right, pair_smul_left]
  simp only [map_neg, map_one]
  ring

set_option maxHeartbeats 900000 in
/-- The original system dyadic cut supports bounded representatives for the
two ordinary settings. Their difference is the maximal Stone graph of the
directed signed control difference. -/
theorem faceOrdinaryCut_difference {H : Hilbert} {c : Constants} (F : Fock H c.hbar)
    {R : ℝ} (hR : 0 < R) (D : ℝ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfW : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) f))
    (hgW : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) g)) :
    let S := faceFockSectors F
    let P := (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)).P (Iic D)
    ∃ T U : Op H, ∀ x, P x = x →
      (∀ X : Spectrum H, Stone X (fun t : ℝ => S.displacement (t • f)) → Graph X.operator x (T x)) ∧
      (∀ X : Spectrum H, Stone X (fun t : ℝ => S.displacement (t • g)) → Graph X.operator x (U x)) ∧
      (∀ X : Spectrum H, Stone X (fun t : ℝ => S.displacement (t • (f-g))) →
        Graph X.operator x (T x - U x)) := by
  intro S P
  let E := S.jointEnergy c.hbar 0
  let I := graphInverse E
  have hE := S.jointScale c.quantum (s := 0) le_rfl
  have hW : InverseWaves S (leg c.hbar 0) I := faceJointInverseWaves S c.quantum
  have hMeas : Measurable (leg c.hbar 0) := by
    change Measurable (fun k : Space3 => c.hbar * ‖k‖ + 0)
    fun_prop
  have hNonneg (k : Space3) : 0 ≤ leg c.hbar 0 k := by
    simpa only [leg, add_zero] using mul_nonneg c.quantum.le (norm_nonneg k)
  have hPos (k : Space3) (hk : k ≠ 0) : 0 < leg c.hbar 0 k := by
    simpa only [leg, add_zero] using mul_pos c.quantum (norm_pos_iff.mpr hk)
  have hRep {p : Amp} (hp : Amplitude p)
      (hpW : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) p)) :
      ∃ T : Op H, ∀ (u v : realFrameSpace) w, I 1 w = S.expVec (configuration v) →
        ⟪S.expVec (configuration u), T w⟫_ℂ =
          ordinarySymbol p u v * Complex.exp (pairAmp (configuration u) (configuration v)) := by
    apply faceLinearInverse_form S hMeas hNonneg hPos hW hp
    simpa only [leg, add_zero] using faceDyadicWeightedAmplitude c hR hp hpW
  obtain ⟨T, hT⟩ := hRep hf hfW
  obtain ⟨U, hU⟩ := hRep hg hgW
  have hDiff (u v : realFrameSpace) w (hv : I 1 w = S.expVec (configuration v)) :
      ⟪S.expVec (configuration u),(T-U) w⟫_ℂ =
        ordinarySymbol (f-g) u v * Complex.exp (pairAmp (configuration u) (configuration v)) := by
    rw [sub_apply, inner_sub_right, hT u v w hv, hU u v w hv, ordinarySymbol_sub hf hg, sub_mul]
  have hExtend {p : Amp} (hp : Amplitude p) (V : Op H)
      (hV : ∀ (u v : realFrameSpace) w, I 1 w = S.expVec (configuration v) →
        ⟪S.expVec (configuration u),V w⟫_ℂ =
          ordinarySymbol p u v * Complex.exp (pairAmp (configuration u) (configuration v)))
      (X : Spectrum H) (hX : Stone X (fun t : ℝ => S.displacement (t • p))) :
      ∀ w, Graph X.operator (I 1 w) (V w) := by
    apply faceCoherentGraph_extend S c.quantum hE.nonnegative (hE.core zero_le_one) V
    intro v
    obtain ⟨y, hy, hp⟩ := QG.Scalar.Fields.ordinary_graph S hp (config_valid v) hX
    exact ⟨y, hy, fun w u hw => (hV u v w hw).trans (hp (config_valid u)).symm⟩
  obtain ⟨W, hCut⟩ := faceDyadicCut_graphInverse F c.quantum hR D
  refine ⟨T.comp W, U.comp W, fun x hx => ?_⟩
  have hW' : I 1 (W x) = x := hCut x hx
  refine ⟨fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩
  · have hgph := hExtend hf T hT X hX (W x)
    rwa [hW'] at hgph
  · have hgph := hExtend hg U hU X hX (W x)
    rwa [hW'] at hgph
  · have hgph := hExtend (amplitude_sub hf hg) (T-U) hDiff X hX (W x)
    rwa [hW'] at hgph

end QG.Scalar.Laboratory
