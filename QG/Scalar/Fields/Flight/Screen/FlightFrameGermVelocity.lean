import QG.Scalar.Fields.Flight.Screen.FlightFrameGermSymbol
import QG.Scalar.Fields.Flight.Screen.FlightFrameVelocity

/-! The ray extension enters the actual generator test only through
its germ. Restoration loses two powers of the inverse width. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations Filter MeasureTheory
open scoped ContDiff SchwartzMap

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Phase" => Space3 × Space3
local notation "Env" => 𝓢(Space3, ℂ)

open Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem flight_frame_symbol_enlarge {l d : ℝ} (hl : 1 ≤ l)
    {k j n i : ℕ} (hji : j+k ≤ i+n) {m : ℕ → ℕ} {T U : ℕ → ℝ}
    (hT : ∀ s, 0 ≤ T s) (hTU : T ≤ U)
    {F : Phase → ℂ} (hF : PilotGrazingSymbolBounds l d k j m T F) :
    PilotGrazingSymbolBounds l d n i m U F := by
  refine ⟨hF.1,fun s p hp => (hF.2.1 s p hp).trans (hTU s),?_⟩
  intro s p hp
  have h₀ := zero_le_one.trans hl
  exact (hF.2.2 s p hp).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hTU s) (pow_nonneg h₀ _))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.add_le_add_right hji 1))
    (by positivity) (mul_nonneg (pow_nonneg h₀ _) ((hT s).trans (hTU s))))

theorem flight_frame_germ_velocity (c : Constants) {R : ℝ} (hR : 1 ≤ R)
    (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q) (n : ℕ)
    {d : ℝ} (hd : 0 < d) (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ i, 0 ≤ T i) :
    ∃ C ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {y p : Space3}
    {F D : Phase → ℂ} {G : Component → Component → Phase → ℂ},
    PilotGrazingSymbolBounds l d n 2 m T F →
    PilotGrazingSymbolBounds l d n 2 m T D →
    (∀ a b, PilotGrazingSymbolBounds l d n 0 m T (G a b)) →
    F =ᶠ[nhds 0] D → ∀ {v w : amplitudeSpace}, FlightFrameSymbol n S l y p F G v w →
      ∃ u, FlightFrameSymbol n S l y p D G v u ∧
      ∀ {P B : FrameOp}, ‖P‖ ≤ R → ∀ {a : ℂ}, ‖a‖ = 1 → ∀ {H : Amp}, Amplitude H →
      ∀ {r : ℕ}, r < n → ∀ {M : ℝ},
      normAmp (flightFrameVelocity c l P B a v u - H) ≤ M * (l⁻¹)^r →
      normAmp (flightFrameVelocity c l P B a v w - H) ≤ (C+M) * (l⁻¹)^r := by
  obtain ⟨K,hK,h⟩ := flight_frame_germ_symbol S hS n n hd m T hT
  have hR₀ := zero_le_one.trans hR
  refine ⟨Real.sqrt c.hbar * R * K,by positivity,?_⟩
  intro l hl y p F D G hF hD hG he v w hw
  obtain ⟨u,hu,hbound⟩ := h hl hF hD hG he hw
  refine ⟨u,hu,?_⟩
  intro P B hP a ha H hH r hr M hM
  obtain ⟨hSmooth,hPrice,_⟩ := flight_frame_restore c hl
  have hW (z) : Amplitude (flightFrameVelocity c l P B a v z) :=
    X_zero_iff.mp (hSmooth _ 0)
  rw [add_mul]
  refine (flight_frame_triangle (hW w) (hW u) hH).trans (add_le_add ?_ hM)
  dsimp only [flightFrameVelocity]
  refine (hPrice _ _).trans ?_
  have he' : a • (-Complex.I • w) - a • (-Complex.I • u) =
      a • (-Complex.I • (w-u)) := by rw [smul_sub (-Complex.I),smul_sub a]
  rw [add_sub_add_left_eq_sub,← map_sub,he']
  have hl₀ := zero_lt_one.trans_le hl
  calc
    _ ≤ Real.sqrt c.hbar * l^2 * (R * (K*(l⁻¹)^(n+1))) := by
      refine mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans ?_) (by positivity)
      rw [norm_smul,norm_smul,ha,norm_neg,Complex.norm_I,one_mul,one_mul]
      exact mul_le_mul hP hbound (norm_nonneg _) hR₀
    _ = Real.sqrt c.hbar * R * K * (l⁻¹)^(n-1) := by
      rw [show n+1 = n-1+2 by omega,pow_add,inv_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by positivity) (inv_le_one_of_one_le₀ hl) (by omega)) (by positivity)

end QG.Scalar.Fields
