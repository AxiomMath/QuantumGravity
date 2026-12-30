import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighWeight
import QG.Scalar.Measurements.Stations.Waves.StationWaveCoreUnit
import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! Uniform rapid decay from eventual bounds on normalized annular probes. -/

open Filter MeasureTheory Metric Set QG.ScalarModel QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Fields (flight_frame_time_high_weight)
open private annular_zero annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis

set_option autoImplicit false

theorem stationWardRapidUnit {L : Amp → ℝ}
    (lin : ∀ f, Annular f → ∀ g, Annular g → ∀ t : ℝ,
      L (f + t • g) = L f + t * L g)
    {j : ℕ} {K : ℝ} (hK : 0 ≤ K) (bound : ∀ f, Annular f → |L f| ≤ K * xNorm j f)
    (m : ℕ)
    (rapid : ∃ M ≥ (0:ℝ), ∀ᶠ s : ℝ in atTop, ∀ p : Space3, ‖p‖ = 1 →
      ∀ f : Amp, Annular f → normAmp f = 1 → tsupport f ⊆ ball (s^2 • p) 10 →
        |L f| ≤ M / (1+s^2)^(m+2)) :
    ∃ M ≥ (0:ℝ), ∀ s ≥ (2:ℝ), ∀ p : Space3, ‖p‖ = 1 →
      ∀ f : Amp, Annular f → tsupport f ⊆ ball (s^2 • p) 10 →
        |L f| ≤ M * normAmp f / (1+s^2)^(m+2) := by
  obtain ⟨A, hA, hRapid⟩ := rapid
  obtain ⟨S, hS⟩ := eventually_atTop.mp hRapid
  obtain ⟨D, hD, hWeight, hNorm⟩ := flight_frame_time_high_weight j
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  let B := K * D ^ 2 * (1+S^2)^(j+(m+2))
  let M := max A B
  have hUnit (s : ℝ) (hs : 2 ≤ s) (p : Space3) (hp : ‖p‖ = 1)
      (f : Amp) (hf : Annular f) (hu : normAmp f = 1)
      (hSupport : tsupport f ⊆ ball (s^2 • p) 10) :
      |L f| ≤ M / (1+s^2)^(m+2) := by
    have hBase : 0 < 1+s^2 := by positivity
    have hDen : 0 < (1+s^2)^(m+2) := pow_pos hBase _
    by_cases hLarge : S ≤ s
    · exact (hS s hLarge p hp f hf hu hSupport).trans
        (div_le_div_of_nonneg_right (le_max_left A B) hDen.le)
    · have hBaseLe : 1+s^2 ≤ 1+S^2 := by
        have hs₀ : 0 ≤ s := by linarith only [hs]
        exact add_le_add_right (pow_le_pow_left₀ hs₀ (le_of_not_ge hLarge) 2) 1
      obtain ⟨hw, hwNorm⟩ := hWeight hs hp hf.1 hu hSupport f (by simp)
      have hX : xNorm j f ≤ D * (D * (1+s^2)^j) :=
        (hNorm hw).2.trans (mul_le_mul_of_nonneg_left hwNorm hD₀)
      apply (le_div_iff₀ hDen).2
      calc
        |L f| * (1+s^2)^(m+2) ≤ K * xNorm j f * (1+s^2)^(m+2) :=
          mul_le_mul_of_nonneg_right (bound f hf) hDen.le
        _ ≤ K * (D * (D * (1+s^2)^j)) * (1+s^2)^(m+2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hK) hDen.le
        _ = K * D^2 * (1+s^2)^(j+(m+2)) := by rw [pow_add]; ring
        _ ≤ B := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBase.le hBaseLe _)
          (mul_nonneg hK (sq_nonneg D))
        _ ≤ M := le_max_right A B
  refine ⟨M, hA.trans (le_max_left A B), ?_⟩
  intro s hs p hp f hf hSupport
  let n := normAmp f
  have hn₀ : 0 ≤ n := Real.sqrt_nonneg _
  by_cases hZero : n = 0
  · have hLp : ampLp f = 0 := norm_eq_zero.mp ((ampLp_norm hf.1).trans hZero)
    have hRep := frameRep_ampLp hf.1
    rw [hLp] at hRep
    have hWeighted : xWeight j f =ᵐ[volume] (0 : Amp) := by
      filter_upwards [hRep.symm.trans realFrame_rep_zero] with k hk
      simp [xWeight, weightedAmp, hk]
    have hxZero : xNorm j f = 0 := by
      unfold xNorm normAmp
      rw [realFrame_pair_congr hWeighted hWeighted]
      simp [pairAmp]
    simpa only [hxZero, mul_zero, show normAmp f = 0 from hZero, zero_div] using bound f hf
  · have hn : 0 < n := lt_of_le_of_ne hn₀ (Ne.symm hZero)
    let u : Amp := ((n⁻¹ : ℝ) : ℂ) • f
    have hu : Annular u := annular_const_smul _ hf
    have huNorm : normAmp u = 1 := by
      change normAmp (((n⁻¹ : ℝ) : ℂ) • f) = 1
      rw [← ampLp_norm hu.1, ampLp_smul _ hf.1, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hn₀), ampLp_norm hf.1]
      exact inv_mul_cancel₀ hn.ne'
    have huSupport : tsupport u ⊆ ball (s^2 • p) 10 := fun _ hk =>
      hSupport (tsupport_smul_subset_right (fun _ : Space3 => ((n⁻¹ : ℝ) : ℂ)) f hk)
    have hLzero : L 0 = 0 := by
      have h := lin 0 annular_zero 0 annular_zero 1
      simp only [smul_zero, add_zero, one_mul] at h
      linarith only [h]
    have hScale : L u = n⁻¹ * L f := by
      simpa only [u, Complex.coe_smul, zero_add, hLzero] using lin 0 annular_zero f hf n⁻¹
    have h := hUnit s hs p hp u hu huNorm huSupport
    rw [hScale, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn₀), ← div_eq_inv_mul] at h
    calc
      |L f| ≤ M / (1+s^2)^(m+2) * n := (div_le_iff₀ hn).mp h
      _ = M * normAmp f / (1+s^2)^(m+2) := by rw [div_mul_eq_mul_div]

end QG.Scalar.Measurements.Stations
