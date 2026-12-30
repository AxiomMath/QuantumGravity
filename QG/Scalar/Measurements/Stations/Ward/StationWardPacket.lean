import QG.Scalar.Measurements.Stations.Ward.StationWardSignals
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Boson.RealFrame.Space

/-! Recover the direct Ward bound from a packet of two annular readings. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

open QG.Scalar.Geometry (boundedReal_limit)
open QG.Scalar.Geometry.DifferenceProof (mapValid)

theorem StationRankCone.WardSignals.packet {C : StationRankCone D B θ u v H}
    {T : ℝ} {ψ : QuotientPoint → ℝ} {F : Tangent} {K : StationWardColumns}
    (sig : C.WardSignals T ψ F K)
    (i : ModeIndex × ℤ) {y : Lp ℂ 2 (volume : Measure ℝ)} (hy : StationWaveAnnular y)
    {z : Amp} (hz : Annular z) {M : ℝ}
    (approx : ∀ ε > (0:ℝ), ∃ f g : Amp, Annular f ∧ Annular g ∧
      normAmp (f - F.inverse z) ≤ ε ∧ normAmp (g - F.inverse (Complex.I • z)) ≤ ε ∧
      ∃ Z W, C.MasterRead f Z ∧ C.MasterRead g W ∧
        ‖stationWaveSignal T ψ (Z i.1) i.2 y +
          Complex.I * stationWaveSignal T ψ (W i.1) i.2 y‖ ≤ 2*M + ε) :
    |(⟪ampLp z,K i y⟫_ℂ).im| ≤ M := by
  classical
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hApprox (n : ℕ) := approx (ε n) (by dsimp [ε]; positivity)
  choose f g hf hg hfClose hgClose Z W hZ hW hBound using hApprox
  have hTransport {w : Amp} (hw : Amplitude w) {s : ℕ → Amp}
      (hs : ∀ n, Annular (s n)) (hClose : ∀ n, normAmp (s n - F.inverse w) ≤ ε n) :
      Tendsto (fun n => ampLp (F.direct (s n))) atTop (𝓝 (ampLp w)) := by
    have hInverse : Amplitude (F.inverse w) := mapValid F.continuous.2 hw
    have hLimit : L2Limit atTop s (F.inverse w) :=
      ⟨hInverse, Eventually.of_forall (fun n => (hs n).1),
        squeeze_zero (fun _ => Real.sqrt_nonneg _) hClose hε⟩
    have hMapped := boundedReal_limit F.continuous.1 hLimit
    have hLp := (ampLp_tendsto (fun n => mapValid F.continuous.1 (hs n).1)
      hMapped.1).2 hMapped.2.2
    rw [ampLp_congr hMapped.1 hw (F.onto w hw).1] at hLp
    exact hLp
  have hfLimit := hTransport hz.1 hf hfClose
  have hgLimit := hTransport (amplitude_smul Complex.I hz.1) hg hgClose
  rw [ampLp_smul Complex.I hz.1] at hgLimit
  let U := K i y
  let V := K (i.1, -i.2) (stationWaveConj y)
  let reading (s t : RealFrameAmbient) : ℝ :=
    (⟪s,U⟫_ℂ).im + (⟪s,V⟫_ℂ).im - (⟪t,V⟫_ℂ).re + (⟪t,U⟫_ℂ).re
  let combined (n : ℕ) : ℂ :=
    stationWaveSignal T ψ (Z n i.1) i.2 y +
      Complex.I * stationWaveSignal T ψ (W n i.1) i.2 y
  have hReading (n : ℕ) :
      (combined n).re = reading (ampLp (F.direct (f n))) (ampLp (F.direct (g n))) := by
    have hRe := (sig (f n) (hf n) (Z n) (hZ n) i y hy).1
    have hIm := (sig (g n) (hg n) (W n) (hW n) i y hy).2
    simp only [combined, Complex.add_re, Complex.I_mul_re, hRe, hIm, reading, U, V]
    ring
  have hInner {s : ℕ → RealFrameAmbient} {s₀ : RealFrameAmbient}
      (hs : Tendsto s atTop (𝓝 s₀)) (A : RealFrameAmbient) :
      Tendsto (fun n => ⟪s n,A⟫_ℂ) atTop (𝓝 ⟪s₀,A⟫_ℂ) :=
    hs.inner (𝕜 := ℂ) tendsto_const_nhds
  have hCombined : Tendsto (fun n => (combined n).re) atTop
      (𝓝 (reading (ampLp z) (Complex.I • ampLp z))) := by
    have hDirectIm := (Complex.continuous_im.tendsto _).comp (hInner hfLimit U)
    have hReflectedIm := (Complex.continuous_im.tendsto _).comp (hInner hfLimit V)
    have hReflectedRe := (Complex.continuous_re.tendsto _).comp (hInner hgLimit V)
    have hDirectRe := (Complex.continuous_re.tendsto _).comp (hInner hgLimit U)
    exact (((hDirectIm.add hReflectedIm).sub hReflectedRe).add hDirectRe).congr
      (fun n => (hReading n).symm)
  have hCancel : reading (ampLp z) (Complex.I • ampLp z) = 2 * (⟪ampLp z,U⟫_ℂ).im := by
    simp only [reading, inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re]
    ring
  rw [hCancel] at hCombined
  have hUpper : Tendsto (fun n => 2 * M + ε n) atTop (𝓝 (2 * M)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hε
  have hFinal : |2 * (⟪ampLp z,U⟫_ℂ).im| ≤ 2 * M :=
    le_of_tendsto_of_tendsto' hCombined.abs hUpper
      (fun n => (Complex.abs_re_le_norm (combined n)).trans (hBound n))
  rw [abs_mul, abs_of_nonneg (zero_le_two : (0:ℝ) ≤ 2)] at hFinal
  change |(⟪ampLp z,U⟫_ℂ).im| ≤ M
  linarith only [hFinal]

end QG.Scalar.Measurements.Stations
