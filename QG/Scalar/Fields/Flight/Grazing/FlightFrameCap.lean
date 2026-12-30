import QG.Scalar.Fields.Flight.Grazing.FlightFrameOrdinary
import QG.Scalar.Geometry.Flow.Composition

noncomputable section

open Filter MeasureTheory Set Metric

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory.PilotGrazingFrozenSymbol

set_option autoImplicit false

open private packet_bound from QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight
open private norm_congr from QG.Scalar.Geometry.Flow.Composition

theorem flight_frame_cap (c : Constants) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {l lam r ε : ℝ} {p : Space3} {m v : Amp}, 1 ≤ l → 0 ≤ ε →
    Real.sqrt lam ≤ M → (Real.sqrt lam)⁻¹ ≤ M → ‖p‖ ≤ 2 →
    0 < r → 2*r ≤ ‖l^2 • p‖ → Amplitude m → normAmp m ≤ M →
    (∀ a, (∫ k in {k : Space3 | r ≤ ‖k-l^2 • p‖}, ‖m k a‖^2) ≤ ε^2) →
    Amplitude (toAmp c v) → normAmp (toAmp c v - ordinaryPacket lam m) ≤ ε →
    let u := (ball (l^2 • p) r).indicator m
    let f := toEnergy c (ordinaryPacket lam u)
    AmpCore c f ∧ xNorm 1 f ≤ C*l^3 ∧
      normAmp (toAmp c v - toAmp c f) ≤ C*ε := by

  obtain ⟨D, hD, hOrdinary⟩ := flight_frame_ordinary c hM
  let B := 2*M*Real.sqrt (Fintype.card Component)
  let C := max D (1+B)
  have hDC : D ≤ C := le_max_left _ _
  have hBC : 1+B ≤ C := le_max_right _ _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine ⟨C, hD.trans hDC, ?_⟩
  intro l lam r ε p m v hl hε hLam hInv hp hr hSep hm hmNorm hTail hv hFit u f
  obtain ⟨hCore, hfNorm, hRound⟩ := hOrdinary hl hLam hInv hp hr hSep hm hmNorm
  obtain ⟨hu, _, _, _, _, hTailNorm, _, _⟩ := flight_grazing_band c hm hr hSep hε hTail
  have hPacket : ordinaryPacket lam m - ordinaryPacket lam u = ordinaryPacket lam (m-u) := by
    funext k i
    simp only [ordinaryPacket, realMate, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_sub, map_sub]
    abel
  have hPacketNorm : normAmp (ordinaryPacket lam m - ordinaryPacket lam u) ≤ B*ε := by
    rw [hPacket]
    calc
      _ ≤ (2*M) * normAmp (m-u) := (packet_bound hLam hInv (amplitude_sub hm hu)).2
      _ ≤ (2*M) * (Real.sqrt (Fintype.card Component) * ε) :=
        mul_le_mul_of_nonneg_left hTailNorm (mul_nonneg (by norm_num) hM₀)
      _ = B*ε := (mul_assoc (2*M) _ _).symm
  have hmPacket := (packet_bound hLam hInv hm).1
  have huPacket := (packet_bound hLam hInv hu).1
  have hLeft := amplitude_sub hv hmPacket
  have hRight := amplitude_sub hmPacket huPacket
  have hSplit : toAmp c v - ordinaryPacket lam u =
      (toAmp c v - ordinaryPacket lam m) + (ordinaryPacket lam m - ordinaryPacket lam u) := by abel
  refine ⟨hCore, hfNorm.trans (mul_le_mul_of_nonneg_right hDC (pow_nonneg (zero_le_one.trans hl) _)), ?_⟩
  calc
    normAmp (toAmp c v - toAmp c f) = normAmp (toAmp c v - ordinaryPacket lam u) :=
      norm_congr (EventuallyEq.rfl.sub hRound)
    _ ≤ normAmp (toAmp c v - ordinaryPacket lam m) +
        normAmp (ordinaryPacket lam m - ordinaryPacket lam u) := by
      rw [hSplit, ← ampLp_norm (amplitude_add hLeft hRight), ampLp_add hLeft hRight,
        ← ampLp_norm hLeft, ← ampLp_norm hRight]
      exact norm_add_le _ _
    _ ≤ ε + B*ε := add_le_add hFit hPacketNorm
    _ = (1+B)*ε := by ring
    _ ≤ C*ε := mul_le_mul_of_nonneg_right hBC hε

end QG.Scalar.Fields
