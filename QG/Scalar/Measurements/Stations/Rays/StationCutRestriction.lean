import QG.Scalar.Measurements.Stations.Rays.StationCutAnnular
import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import Mathlib.Analysis.Normed.Operator.Extend

/-! Bounded weak annular readings determine a restriction on the whole energy space. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Geometry
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open private annularSpace annular_add annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private frame_point_add frame_point_smul from QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem stationRestriction_extend {V F E : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (e : V →ₗ[ℝ] F) (L : V →ₗ[ℝ] E) (hDense : DenseRange e)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ v, ‖L v‖ ≤ M * ‖e v‖) :
    ∃ P : F →L[ℝ] E, (∀ x, ‖P x‖ ≤ M * ‖x‖) ∧ ∀ v, P (e v) = L v := by
  let P : F →L[ℝ] E :=
    LinearMap.extendOfNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ) L e
  have hNorm : ‖P‖ ≤ M :=
    LinearMap.opNorm_extendOfNorm_le (f := L) (e := e) hDense hM hBound
  exact ⟨P, fun x => (P.le_opNorm x).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg x)),
    LinearMap.extendOfNorm_eq (f := L) (e := e) hDense ⟨M, hBound⟩⟩

theorem stationCutRestriction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : Constants) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (W : E → Prop)
    (hSep : ∀ {x y : E}, (∀ w, W w → B x w = B y w) → x = y)
    (X : Amp → E) {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ f, Annular f → ‖X f‖ ≤ M * normAmp (toEnergy c f))
    (hRead : ∀ w, W w → ∃ v : Amp, Amplitude v ∧
      ∀ f, Annular f → B (X f) w = -2 * (pairAmp f v).im) :
    ∃ P : amplitudeSpace →L[ℝ] E, (∀ x, ‖P x‖ ≤ M * ‖x‖) ∧
      ∀ f (hf : Annular f), P (amplitudePoint (stationAnnularEnergy c hf).1) = X f := by
  classical
  have hAdd {f g : Amp} (hf : Annular f) (hg : Annular g) : X (f + g) = X f + X g := by
    apply hSep
    intro w hw
    obtain ⟨v, hv, hr⟩ := hRead w hw
    rw [B.map_add, LinearMap.add_apply, hr _ (annular_add hf hg), hr f hf, hr g hg,
      pair_add_left hf.1 hg.1 hv, Complex.add_im]
    ring
  have hSmul (r : ℝ) {f : Amp} (hf : Annular f) : X ((r : ℂ) • f) = r • X f := by
    apply hSep
    intro w hw
    obtain ⟨v, _, hr⟩ := hRead w hw
    rw [B.map_smul, LinearMap.smul_apply, hr _ (annular_const_smul r hf), hr f hf,
      pair_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul, smul_eq_mul]
    ring
  have hCongr {f g : Amp} (hf : Annular f) (hg : Annular g) (he : f =ᵐ[volume] g) :
      X f = X g := by
    apply hSep
    intro w hw
    obtain ⟨v, _, hr⟩ := hRead w hw
    rw [hr f hf, hr g hg, realFrame_pair_congr he EventuallyEq.rfl]
  let V := annularSpace.comap (amplitudeSpace.subtype.restrictScalars ℝ)
  let point (f : Amp) (hf : Annular f) : V := ⟨amplitudePoint hf.1, ⟨f, hf, rfl⟩⟩
  have hPoint (v : V) : ∃ (f : Amp) (hf : Annular f), point f hf = v := by
    obtain ⟨f, hf, he⟩ := v.property
    exact ⟨f, hf, Subtype.ext (Subtype.ext he)⟩
  have hRepresent := hPoint
  choose rep hRep hRepPoint using hRepresent
  let value (v : V) := X (toAmp c (rep v))
  have hValue (f : Amp) (hf : Annular f) : value (point f hf) = X (toAmp c f) := by
    let v := point f hf
    have he : ampLp (rep v) = ampLp f :=
      congrArg (fun w : V => w.val.val) (hRepPoint v)
    have hRepEq := frameRep_ampLp (hRep v).1
    rw [he] at hRepEq
    have hSame := hRepEq.symm.trans (frameRep_ampLp hf.1)
    apply hCongr (stationAnnularAmp c (hRep v)) (stationAnnularAmp c hf)
    filter_upwards [hSame] with k hk
    simp only [toAmp, weightedAmp, hk]
  let A : Amp →ₗ[ℂ] Amp :=
    { toFun := toAmp c
      map_add' f g := by
        funext k
        exact smul_add _ _ _
      map_smul' r f := by
        funext k
        exact smul_comm (Real.sqrt (c.hbar * ‖k‖))⁻¹ r (f k) }
  let L : V →ₗ[ℝ] E :=
    { toFun := value
      map_add' := by
        intro v w
        obtain ⟨f, hf, rfl⟩ := hPoint v
        obtain ⟨g, hg, rfl⟩ := hPoint w
        have he : point (f + g) (annular_add hf hg) = point f hf + point g hg :=
          Subtype.ext (frame_point_add hf.1 hg.1)
        change value (point f hf + point g hg) = value (point f hf) + value (point g hg)
        rw [← he]
        simp only [hValue]
        change X (A (f + g)) = _
        rw [A.map_add]
        exact hAdd (stationAnnularAmp c hf) (stationAnnularAmp c hg)
      map_smul' := by
        intro r v
        obtain ⟨f, hf, rfl⟩ := hPoint v
        have he : point ((r : ℂ) • f) (annular_const_smul r hf) = r • point f hf :=
          Subtype.ext (frame_point_smul (r : ℂ) hf.1)
        change value (r • point f hf) = r • value (point f hf)
        rw [← he]
        simp only [hValue]
        change X (A ((r : ℂ) • f)) = _
        rw [A.map_smul]
        exact hSmul r (stationAnnularAmp c hf) }
  have hDense : DenseRange V.subtype := by
    apply Metric.denseRange_iff.mpr
    intro x ε hε
    obtain ⟨hf, hFrame⟩ := Fields.flight_frame_rep x
    obtain ⟨g, hg, hNear⟩ := Fields.annular_approx_amp hf hε
    refine ⟨point g hg, ?_⟩
    rw [← hFrame, dist_eq_norm]
    change ‖ampLp (frameRep x.val) - ampLp g‖ < ε
    rw [← ampLp_sub hf hg.1, ampLp_norm (amplitude_sub hf hg.1)]
    exact hNear
  have hBound (v : V) : ‖L v‖ ≤ M * ‖V.subtype v‖ := by
    obtain ⟨f, hf, rfl⟩ := hPoint v
    change ‖value (point f hf)‖ ≤ M * ‖ampLp f‖
    rw [hValue f hf, ampLp_norm hf.1]
    simpa only [stationCutUndo c hf] using hX (toAmp c f) (stationAnnularAmp c hf)
  obtain ⟨P, hPBound, hPEval⟩ :=
    stationRestriction_extend (V := V) (F := amplitudeSpace) (E := E) V.subtype L hDense hM hBound
  refine ⟨P, hPBound, ?_⟩
  intro f hf
  let he := stationAnnularEnergy c hf
  change P (V.subtype (point (toEnergy c f) he)) = X f
  calc
    _ = L (point (toEnergy c f) he) := hPEval _
    _ = X (toAmp c (toEnergy c f)) := hValue _ he
    _ = X f := hCongr (stationAnnularAmp c he) hf (Fields.toAmp_toEnergy c f)


end QG.Scalar.Measurements.Stations
