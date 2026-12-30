import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingExactPath
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair

/-! The forced-trajectory error transfers to the raw spectrum in energy norm. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory Set ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open scoped SchwartzMap

set_option autoImplicit false

open private x_zero_iff from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointVelocitySynthesis
open private spectrumRepair_energy spectrumRepair_energy_add_mate spectrumRepair_mate_memLp
  spectrumRepair_norm_add from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair

theorem pilotGrazingResidualError {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ (q d : ℕ) (L : ℝ) {U : Set 𝓢(Space3, ℂ)}, IsCompact U →
    ∀ᶠ N : ℕ in atTop, ∀ {K : ℝ}, (N:ℝ)^2 ≤ K →
    ∀ {w : Label}, xNorm 6 (energyData c w) < cap →
    let z := energyData c w
    let ε := L*((N:ℝ)⁻¹)^(d+1)
    ∀ {f : Amp}, SmoothEnergy f → ∀ {v b : ℝ → Amp} {D : ℝ}, D ≤ τ →
    (∀ s, |s| < D → SmoothEnergy (v s)) → (∀ s, |s| < D → SmoothEnergy (b s)) →
    (∀ m, ContinuousOn (coordinates m ∘ b) (Ioo (-D) D)) →
    (∀ s, |s| < D → ∀ m, HasDerivAt (coordinates m ∘ v)
      (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
        coordinates m (b s)) s) →
    normAmp (v 0 - f) ≤ ε → (∀ s, |s| < D → normAmp (b s) ≤ ε) →
    ∀ t, |t| < D → ∀ y p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, H s i j ∈ U) →
    let m := fun s => pilotGrazingSpectrum N q K y p (H s)
    let u := toEnergy c (m false + realMate (m true))
    normAmp (v t - u) ≤ ε → normAmp (F.tangent z f t - u) ≤ ((N:ℝ)⁻¹)^d := by
  obtain ⟨cap₁, hcap₁, C, _, hForced⟩ := pilotGrazingForcedEstimate F hτ
  obtain ⟨radius, A, δ, cap₂, W, hδ, hTime, hcap₂, hOrbit⟩ := pilotGrazing_orbitCap F hτ
  refine ⟨min cap₁ cap₂, lt_min hcap₁ hcap₂, ?_⟩
  intro q d L U hU
  obtain ⟨_, _, hEnergy⟩ := spectrumRepair_energy c hU
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max 1 ((C+1)*L))
  filter_upwards [eventually_ge_atTop n₀] with N hN
  intro K hK w hw z ε f hf v b D hD hv hb hc hd hInit hRes t ht y p _hp₁ hp₂ H hH m u hApprox
  have hn : max 1 ((C+1)*L) ≤ (N:ℝ) := hn₀.le.trans (Nat.cast_le.mpr hN)
  have hn₁ : 1 ≤ (N:ℝ) := (le_max_left _ _).trans hn
  have hnPos : 0 < (N:ℝ) := zero_lt_one.trans_le hn₁
  have hGeom : 1 ≤ Real.sqrt K :=
    hn₁.trans ((Real.sqrt_sq hnPos.le).symm.le.trans (Real.sqrt_le_sqrt hK))
  have hε : 0 ≤ ε := (Real.sqrt_nonneg _).trans hInit
  have hCompare : normAmp (F.tangent z f t - v t) ≤ C*ε :=
    hForced (w := w) (hw.trans_le (min_le_left _ _)) hf hD hε hv hb hc hd hInit hRes t ht
  obtain ⟨hz, hzSize, _⟩ := hOrbit w (hw.trans_le (min_le_right _ _))
  have hDate : |t| ≤ F.time/δ := by linarith [abs_nonneg t]
  have hTangent : Amplitude (F.tangent z f t) :=
    (x_zero_iff _).1 (((W.interval hδ hz hzSize).equation f hf t hDate).1 0)
  have hV : Amplitude (v t) := (x_zero_iff _).1 (hv t ht 0)
  have hSlot (s : Bool) (a : Component) : MemLp (fun k => toEnergy c (m s) k a) 2 volume := by
    simpa only [m, one_smul] using (hEnergy N q hGeom y p hp₂ (H s) (hH s) (1:ℂ)).1 a
  have hRaw (a : Component) : MemLp (fun k => u k a) 2 volume := by
    dsimp only [u]
    rw [spectrumRepair_energy_add_mate]
    exact (hSlot false a).add (spectrumRepair_mate_memLp (hSlot true a))
  calc
    normAmp (F.tangent z f t - u) = normAmp ((F.tangent z f t - v t) + (v t - u)) := by
      rw [sub_add_sub_cancel]
    _ ≤ normAmp (F.tangent z f t - v t) + normAmp (v t - u) :=
      spectrumRepair_norm_add (fun a => (hTangent.1 a).sub (hV.1 a)) (fun a => (hV.1 a).sub (hRaw a))
    _ ≤ C*ε + ε := add_le_add hCompare hApprox
    _ = ((C+1)*L)*((N:ℝ)⁻¹)^(d+1) := by dsimp only [ε]; ring
    _ ≤ (N:ℝ)*((N:ℝ)⁻¹)^(d+1) :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hn) (by positivity)
    _ = ((N:ℝ)⁻¹)^d := by rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hnPos.ne', one_mul]

end QG.Scalar.Measurements.Stations
