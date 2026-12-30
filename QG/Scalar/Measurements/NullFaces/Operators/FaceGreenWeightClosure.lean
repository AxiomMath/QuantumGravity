import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows
import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicGreenWeight

/-! Extension of the real energy weight from a dense core of the screened
Lebesgue-L² space. The pointwise multiplier can be unbounded. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson

attribute [local instance] InnerProductSpace.complexToReal

@[reducible] local instance faceGreenClosureRealNormed : NormedSpace ℝ FaceOneBody :=
  (InnerProductSpace.complexToReal (G := FaceOneBody)).toNormedSpace

@[reducible] local instance faceGreenSubmoduleInner (N : Submodule ℝ FaceOneBody) : InnerProductSpace ℝ N :=
  Submodule.innerProductSpace N

@[reducible] local instance faceGreenSubmoduleNormed (N : Submodule ℝ FaceOneBody) : NormedSpace ℝ N :=
  (faceGreenSubmoduleInner N).toNormedSpace

@[reducible] local instance faceGreenOpNorm (N : Submodule ℝ FaceOneBody) : Norm (N →L[ℝ] FaceOneBody) :=
  @ContinuousLinearMap.hasOpNorm ℝ ℝ N FaceOneBody _ _ _ _
    (faceGreenSubmoduleNormed N) inferInstance (RingHom.id ℝ)

/-- Fatou in the full finite-dimensional screen fibre preserves a norm
bound with a convergent right-hand side. -/
theorem faceGreen_amplitude_of_ae_limit {u : ℕ → Amp} {f : Amp}
    (hu : ∀ n, Amplitude (u n))
    (hf : AEStronglyMeasurable (packFrame f) volume)
    (hs : ∀ᵐ k ∂volume, Screen k (f k))
    (ht : ∀ᵐ k ∂volume, Tendsto (fun n => packFrame (u n) k) atTop (𝓝 (packFrame f k)))
    {b : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hb : Tendsto b atTop (𝓝 B))
    (hBound : ∀ n, normAmp (u n) ≤ b n) :
    Amplitude f ∧ normAmp f ≤ B := by
  have he (n : ℕ) : eLpNorm (packFrame (u n)) 2 volume = ENNReal.ofReal (normAmp (u n)) := by
    rw [← ampLp_norm (hu n), ampLp, dite_eq_left (hu n), Lp.norm_def,
      eLpNorm_congr_ae (packFrame_memLp _ (hu n)).coeFn_toLp,
      ENNReal.ofReal_toReal (packFrame_memLp _ (hu n)).eLpNorm_lt_top.ne]
  have hEnd : eLpNorm (packFrame f) 2 volume ≤ ENNReal.ofReal B := by
    apply (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (packFrame_memLp _ (hu n)).aestronglyMeasurable) _ hf ht).trans
    rw [← (ENNReal.tendsto_ofReal hb).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => (he n).trans_le (ENNReal.ofReal_le_ofReal (hBound n)))
  have hp : MemLp (packFrame f) 2 volume := lt_of_le_of_lt hEnd ENNReal.ofReal_lt_top
  have ha : Amplitude f := by
    refine ⟨fun i => ?_, hs⟩
    exact (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp' hp
  refine ⟨ha, ?_⟩
  rw [← ampLp_norm ha, ampLp, dite_eq_left ha, Lp.norm_def, eLpNorm_congr_ae hp.coeFn_toLp,
    ← ENNReal.toReal_ofReal hB]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hEnd

private theorem weightPack (W : Space3 → ℝ) (f : Amp) (k : Space3) :
    packFrame (weightAmp W f) k = (W k : ℂ) • packFrame f k := rfl

/-- A uniform bound on a core gives the same bound on its screened
Lebesgue-L² closure. -/
theorem faceGreen_weight_of_mem_closure {s : Set FaceOneBody} {v : FaceOneBody}
    (hv : v ∈ closure s) {W : Space3 → ℝ} (hW : Measurable W) {K : ℝ} (hK : 0 ≤ K)
    (hCore : ∀ x ∈ s, Amplitude (weightAmp W (frameRep x)) ∧
      normAmp (weightAmp W (frameRep x)) ≤ K * ‖x‖) :
    Amplitude (weightAmp W (frameRep v)) ∧ normAmp (weightAmp W (frameRep v)) ≤ K * ‖v‖ := by
  obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.mp hv
  have hxt' : Tendsto (fun n => (x n : RealFrameAmbient)) atTop (𝓝 (v : RealFrameAmbient)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hxt
  obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hxt').exists_seq_tendsto_ae
  have hMeas : AEStronglyMeasurable (packFrame (weightAmp W (frameRep v))) volume := by
    simp only [funext (weightPack W (frameRep v))]
    exact (Complex.continuous_ofReal.measurable.comp hW).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable (v : RealFrameAmbient))
  have hScreen : ∀ᵐ k ∂volume, Screen k (weightAmp W (frameRep v) k) :=
    (faceOneBodyBand_valid v).2.mono fun k hk => screen_smul (W k : ℂ) hk
  apply faceGreen_amplitude_of_ae_limit (fun n => (hCore _ (hx (φ n))).1) hMeas hScreen
    _ (mul_nonneg hK (norm_nonneg _)) (((hxt.comp hφ.tendsto_atTop).norm).const_mul K)
    (fun n => (hCore _ (hx (φ n))).2)
  filter_upwards [hae] with k hk
  simp only [weightPack]
  exact hk.const_smul (W k : ℂ)

/-- The continuous energy weight on the full specified real closure. -/
theorem faceGreen_continuousWeight_of_core (N : Submodule ℝ FaceOneBody)
    (s : Set FaceOneBody) (hDense : (N : Set FaceOneBody) ⊆ closure s)
    (hbar : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hCore : ∀ x ∈ s,
      Amplitude (weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) (frameRep x)) ∧
      normAmp (weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) (frameRep x)) ≤ K * ‖x‖) :
    ∃ C : N →L[ℝ] FaceOneBody, ‖C‖ ≤ K ∧ ∀ v : N,
      frameRep (C v : FaceOneBody) =ᵐ[volume]
        weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) (frameRep (v : FaceOneBody)) := by
  apply faceOneBody_realWeight_exists N _ hK
  intro v
  exact faceGreen_weight_of_mem_closure (hDense v.2) (by fun_prop) hK hCore

/-- The weight on the original rounded dyadic cut inherits the
continuous core bound, with the same operator norm constant. -/
theorem faceGreen_dyadicWeight_of_core (N : Submodule ℝ FaceOneBody)
    (s : Set FaceOneBody) (hDense : (N : Set FaceOneBody) ⊆ closure s)
    {hbar R : ℝ} (hh : 0 ≤ hbar) (hR : 0 < R) {K : ℝ} (hK : 0 ≤ K)
    (hCore : ∀ x ∈ s,
      Amplitude (weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) (frameRep x)) ∧
      normAmp (weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) (frameRep x)) ≤ K * ‖x‖) :
    ∃ C : N →L[ℝ] FaceOneBody, ‖C‖ ≤ K ∧ ∀ v : N,
      frameRep (C v : FaceOneBody) =ᵐ[volume]
        weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol hbar R k))⁻¹) (frameRep (v : FaceOneBody)) := by
  apply faceOneBody_realWeight_exists N _ hK
  intro v
  have h := faceGreen_weight_of_mem_closure (hDense v.2) (by fun_prop) hK hCore
  obtain ⟨ha, hb⟩ := faceDyadicWeight_of_continuous hh hR (faceOneBodyBand_valid (v : FaceOneBody)) h.1
  exact ⟨ha, hb.trans h.2⟩

end QG.Scalar.Laboratory
