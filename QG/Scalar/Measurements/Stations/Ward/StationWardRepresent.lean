import QG.Scalar.Measurements.Stations.Ward.StationWardSignals
import QG.Scalar.Measurements.Stations.Ward.StationWardPhysical
import QG.Scalar.Measurements.Stations.Waves.StationWaveConj
import QG.Scalar.Measurements.Stations.Ward.StationWardReflect
import QG.Scalar.Measurements.Area.Modular.AreaInverse
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Choose physical Ward columns and identify their reflected representatives. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ComplexConjugate InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Barriers (modes)
open QG.Scalar.Geometry (boundedReal_congr)
open QG.Scalar.Geometry.DifferenceProof (mapValid mapSub mapZero)

private theorem wardSignal_conj (T : ℝ) (ψ W : QuotientPoint → ℝ) (n : ℤ)
    (y : Lp ℂ 2 (volume : Measure ℝ)) :
    stationWaveSignal T ψ W (-n) (stationWaveConj y) =
      conj (stationWaveSignal T ψ W n y) := by
  have hKernel (t : ℝ) :
      (∫ r : ℝ, (stationWaveLoad ψ W (t,r) : ℂ) *
        ((Real.sqrt T)⁻¹ • (fourier (-n) (t : AddCircle T) • (stationWaveConj y) r))) =
      conj (∫ r : ℝ, (stationWaveLoad ψ W (t,r) : ℂ) *
        ((Real.sqrt T)⁻¹ • (fourier n (t : AddCircle T) • y r))) := by
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards [stationWaveConj_apply y] with r hr
    rw [hr, fourier_neg]
    simp only [Complex.real_smul, smul_eq_mul, map_mul, Complex.conj_ofReal]
  unfold stationWaveSignal
  simp_rw [hKernel]
  simp only [intervalIntegral, integral_conj, map_sub]

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

theorem StationRankCone.wardRepresent (C : StationRankCone D B θ u v H)
    {T : ℝ} {ψ : QuotientPoint → ℝ} (F : Tangent)
    (form : ∀ (i : ModeIndex × ℤ) (y : Lp ℂ 2 (volume : Measure ℝ)), StationWaveAnnular y →
      ∃ a u : Amp, Amplitude a ∧ Amplitude u ∧ SmoothEnergy a ∧ SmoothEnergy u ∧
        ∀ f, Annular f → ∀ Z, C.MasterRead f Z →
          let r := stationWaveSignal T ψ (Z i.1) i.2 y
          r.re = 2 * (pairAmp f a).im ∧ r.im = 2 * (pairAmp f u).im) :
    ∃ K : StationWardColumns, C.WardSignals T ψ F K ∧ StationWardPhysical F K ∧
      ∀ i y, StationWaveAnnular y → ∃ a u : Amp,
        Amplitude a ∧ Amplitude u ∧ SmoothEnergy a ∧ SmoothEnergy u ∧
        K i y = ampLp (F.direct a) + Complex.I • ampLp (F.direct u) := by
  classical
  choose rePart imPart hRe hIm hReSmooth hImSmooth hForm using form
  let K : StationWardColumns := fun i y => if hy : StationWaveAnnular y then
    ampLp (F.direct (rePart i y hy)) + Complex.I • ampLp (F.direct (imPart i y hy))
    else 0
  have hDirect (i : ModeIndex × ℤ) (y : Lp ℂ 2 (volume : Measure ℝ))
      (hy : StationWaveAnnular y) :
      K i y = ampLp (F.direct (rePart i y hy)) + Complex.I • ampLp (F.direct (imPart i y hy)) :=
    dite_eq_left hy
  have hMaster (f : Amp) (hf : Annular f) : ∃ Z, C.MasterRead f Z := by
    obtain ⟨w, hw, J, R, A, hR, hA, hVariation, V, _⟩ := C.ward f hf
    exact ⟨_, ⟨w, hw, J, R, A, hR, hA, hVariation, V, rfl⟩⟩
  have valid {f : Amp} (hf : Amplitude f) : Amplitude (F.direct f) :=
    mapValid F.continuous.1 hf
  have hTransport {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (h : f =ᵐ[volume] g) :
      ampLp (F.direct f) = ampLp (F.direct g) :=
    ampLp_congr (valid hf) (valid hg) (boundedReal_congr F.continuous.1 hf hg h)
  have hNeg {f : Amp} (hf : Amplitude f) : ampLp (F.direct (-f)) = -ampLp (F.direct f) := by
    have h : F.direct (-f) =ᵐ[volume] -F.direct f := by
      filter_upwards [mapSub F.continuous.1 zero_amplitude hf, mapZero F.continuous.1] with k hk hk₀
      simpa only [zero_sub, Pi.sub_apply, hk₀, Pi.zero_apply, Pi.neg_apply] using hk
    rw [ampLp_congr (valid (amplitude_neg hf)) (amplitude_neg (valid hf)) h, ampLp_neg (valid hf)]
  have hPairNeg (f g : Amp) : (pairAmp f (-g)).im = -(pairAmp f g).im := by
    simpa only [neg_one_smul, neg_mul, one_mul, Complex.neg_im] using
      congrArg Complex.im (pair_smul_right (-1 : ℂ) f g)
  have hReflect (i : ModeIndex × ℤ) (y : Lp ℂ 2 (volume : Measure ℝ))
      (hy : StationWaveAnnular y) :
      K (i.1,-i.2) (stationWaveConj y) =
        ampLp (F.direct (rePart i y hy)) - Complex.I • ampLp (F.direct (imPart i y hy)) := by
    let j : ModeIndex × ℤ := (i.1,-i.2)
    let z := stationWaveConj y
    have hz : StationWaveAnnular z := hy.conj
    have hAgreement (f : Amp) (hf : Annular f) :
        (pairAmp f (rePart j z hz)).im = (pairAmp f (rePart i y hy)).im ∧
        (pairAmp f (imPart j z hz)).im = -(pairAmp f (imPart i y hy)).im := by
      obtain ⟨Z, hZ⟩ := hMaster f hf
      have hOriginal := hForm i y hy f hf Z hZ
      have hReflected := hForm j z hz f hf Z hZ
      dsimp only [j, z] at hOriginal hReflected
      rw [wardSignal_conj T ψ (Z i.1) i.2 y, Complex.conj_re, Complex.conj_im] at hReflected
      exact ⟨by linarith only [hOriginal.1, hReflected.1],
        by linarith only [hOriginal.2, hReflected.2]⟩
    have hA := amplitude_eq_of_annular_im (hRe j z hz) (hRe i y hy)
      (fun f hf => (hAgreement f hf).1)
    have hU := amplitude_eq_of_annular_im (hIm j z hz) (amplitude_neg (hIm i y hy)) (by
      intro f hf
      rw [hPairNeg]
      exact (hAgreement f hf).2)
    calc
      _ = ampLp (F.direct (rePart j z hz)) + Complex.I • ampLp (F.direct (imPart j z hz)) :=
        hDirect j z hz
      _ = _ := by
        rw [hTransport (hRe j z hz) (hRe i y hy) hA,
          hTransport (hIm j z hz) (amplitude_neg (hIm i y hy)) hU, hNeg (hIm i y hy), smul_neg, sub_eq_add_neg]
  have hSymp {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      (⟪ampLp (F.direct f), ampLp (F.direct g)⟫_ℂ).im = (pairAmp f g).im := by
    rw [ampLp_inner (valid hf) (valid hg), F.symplectic _ _ hf hg]
  refine ⟨K, ?_, ?_, ?_⟩
  · intro f hf Z hZ i y hy
    dsimp only
    rw [hDirect i y hy, hReflect i y hy]
    have h := hForm i y hy f hf Z hZ
    constructor
    · rw [h.1]
      simp only [inner_add_right, inner_sub_right, Complex.add_im, Complex.sub_im,
        hSymp hf.1 (hRe i y hy)]
      ring
    · rw [h.2]
      simp only [inner_add_right, inner_sub_right, inner_smul_right, Complex.add_re,
        Complex.sub_re, Complex.I_mul_re, hSymp hf.1 (hIm i y hy)]
      ring
  · intro i y hy
    exact ⟨rePart i y hy, imPart i y hy, hRe i y hy, hIm i y hy, hImSmooth i y hy,
      hDirect i y hy, hReflect i y hy⟩
  · intro i y hy
    exact ⟨rePart i y hy, imPart i y hy, hRe i y hy, hIm i y hy, hReSmooth i y hy,
      hImSmooth i y hy, hDirect i y hy⟩

end QG.Scalar.Measurements.Stations
