import QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingBand

noncomputable section

open Filter MeasureTheory Set Metric

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory.PilotGrazingFrozenSymbol

set_option autoImplicit false

open private packet_bound from QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight
open private normAmp_complex_smul from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian

theorem flight_frame_aperture (c : Constants) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {l lam r ε : ℝ} {p : Space3} {m e : Amp}, 16 ≤ l → 0 ≤ ε →
    Real.sqrt lam ≤ M → (Real.sqrt lam)⁻¹ ≤ M → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    0 < r → 2*r ≤ ‖l^2 • p‖ → Amplitude m → normAmp m ≤ M →
    (∀ a, (∫ k in {k : Space3 | r ≤ ‖k-l^2 • p‖}, ‖m k a‖^2) ≤ ε^2) →
    Amplitude e → normAmp (e - ordinaryPacket lam (-Complex.I • m)) ≤ ε →
    let u := (ball (l^2 • p) r).indicator m
    Amplitude u ∧ normAmp u ≤ M ∧
      (∀ k, u k ≠ 0 → l^2/4 ≤ ‖k‖ ∧ ‖k‖ ≤ 3*l^2) ∧
      normAmp (e - ordinaryPacket lam (-Complex.I • u)) ≤ C*ε := by

  let D := Real.sqrt (Fintype.card Component)
  let C := 1 + 2*M*D
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hDM : 0 ≤ 2*M := mul_nonneg (by norm_num) hM₀
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨C, le_add_of_nonneg_right (mul_nonneg hDM hD), ?_⟩
  intro l lam r ε p m e hl hε hLam hInv hpLo hpHi hr hSep hm hmNorm hTail he hFit u
  obtain ⟨hu, _, _, _, huNorm, hTailNorm, _, _⟩ := flight_grazing_band c hm hr hSep hε hTail
  let ξ : Space3 := l^2 • p
  have hl₀ : 0 ≤ l := by linarith only [hl]
  have hξ : ‖ξ‖ = l^2 * ‖p‖ := by
    change ‖l^2 • p‖ = _
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hl₀ _)]
  have hξLo : l^2 * (1/2) ≤ ‖ξ‖ := by
    rw [hξ]
    exact mul_le_mul_of_nonneg_left hpLo (sq_nonneg _)
  have hξHi : ‖ξ‖ ≤ l^2 * 2 := by
    rw [hξ]
    exact mul_le_mul_of_nonneg_left hpHi (sq_nonneg _)
  have hSep' : 2*r ≤ ‖ξ‖ := hSep
  have hSupport (k : Space3) (hk : u k ≠ 0) : l^2/4 ≤ ‖k‖ ∧ ‖k‖ ≤ 3*l^2 := by
    have hBall : k ∈ ball ξ r := by
      by_contra hOff
      exact hk (indicator_of_notMem hOff m)
    have hDist : ‖k-ξ‖ < r := by simpa only [dist_eq_norm] using mem_ball.mp hBall
    have hSpread := abs_le.mp ((abs_norm_sub_norm_le k ξ).trans hDist.le)
    constructor <;> linarith only [hSpread.1, hSpread.2, hSep', hξLo, hξHi]
  let J : ℂ := -Complex.I
  let a := ordinaryPacket lam (J • m)
  let b := ordinaryPacket lam (J • u)
  have ha : Amplitude a := (packet_bound hLam hInv (amplitude_smul J hm)).1
  have hb : Amplitude b := (packet_bound hLam hInv (amplitude_smul J hu)).1
  have hPacket : a - b = ordinaryPacket lam (J • (m-u)) := by
    rw [smul_sub J]
    funext k i
    simp only [a, b, ordinaryPacket, realMate, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_sub, map_sub]
    abel
  have hRot : normAmp (J • (m-u)) = normAmp (m-u) := by
    rw [normAmp_complex_smul (amplitude_sub hm hu) J]
    dsimp only [J]
    rw [norm_neg, Complex.norm_I, one_mul]
  have hPacketNorm : normAmp (a-b) ≤ (2*M*D)*ε := by
    rw [hPacket]
    calc
      _ ≤ (2*M) * normAmp (J • (m-u)) := (packet_bound hLam hInv
        (amplitude_smul J (amplitude_sub hm hu))).2
      _ = (2*M) * normAmp (m-u) := congrArg ((2*M) * ·) hRot
      _ ≤ (2*M) * (D*ε) := mul_le_mul_of_nonneg_left hTailNorm hDM
      _ = _ := (mul_assoc (2*M) D ε).symm
  refine ⟨hu, huNorm.trans hmNorm, hSupport, ?_⟩
  change normAmp (e-b) ≤ C*ε
  calc
    _ ≤ normAmp (e-a) + normAmp (a-b) := by
      rw [← ampLp_norm (amplitude_sub he hb), ← ampLp_norm (amplitude_sub he ha),
        ← ampLp_norm (amplitude_sub ha hb), ampLp_sub he hb, ampLp_sub he ha, ampLp_sub ha hb]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε + (2*M*D)*ε := add_le_add hFit hPacketNorm
    _ = _ := by dsimp only [C]; ring

end QG.Scalar.Fields
