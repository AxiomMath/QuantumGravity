import QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingBand
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenInfrared

noncomputable section

open Filter MeasureTheory Set Metric

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory.PilotGrazingFrozenSymbol

set_option autoImplicit false

open private packet_bound from QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight
open private integral_sq sq_integrable from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition

theorem flight_frame_ordinary (c : Constants) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {l lam r : ℝ} {p : Space3} {m : Amp}, 1 ≤ l →
    Real.sqrt lam ≤ M → (Real.sqrt lam)⁻¹ ≤ M → ‖p‖ ≤ 2 →
    0 < r → 2*r ≤ ‖l^2 • p‖ → Amplitude m → normAmp m ≤ M →
    let u := (ball (l^2 • p) r).indicator m
    let f := toEnergy c (ordinaryPacket lam u)
    AmpCore c f ∧ xNorm 1 f ≤ C*l^3 ∧
      toAmp c f =ᵐ[volume] ordinaryPacket lam u := by

  let A : ℝ := Real.sqrt (3 * c.hbar)
  let C : ℝ := 1 + 8 * A * M ^ 2
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine ⟨C, le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hA) (sq_nonneg _)), ?_⟩
  intro l lam r p m hl hLam hInv hp hr hSep hm hmNorm u f
  have hlPos : 0 < l := zero_lt_one.trans_le hl
  have hlSq : 1 ≤ l ^ 2 := one_le_pow₀ hl
  let ξ : Space3 := l ^ 2 • p
  let z : Amp := ordinaryPacket lam u
  have hTail (a : Component) : (∫ k in {k : Space3 | r ≤ ‖k - ξ‖}, ‖m k a‖ ^ 2) ≤ M ^ 2 := by
    have hInt : Integrable (fun k => ‖m k a‖ ^ 2) := (hm.1 a).integrable_norm_pow (by decide)
    calc
      _ ≤ ∫ k, ‖m k a‖ ^ 2 := setIntegral_le_integral hInt (.of_forall fun _ => sq_nonneg _)
      _ ≤ ∫ k, ScalarModel.sq m k := by
        refine integral_mono hInt (sq_integrable hm) (fun k => ?_)
        exact Finset.single_le_sum (f := fun j => ‖m k j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      _ = normAmp m ^ 2 := integral_sq hm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmNorm 2
  obtain ⟨hu, _, _, _, huNorm, _⟩ := flight_grazing_band c hm hr hSep hM₀ hTail
  obtain ⟨hz, hzNorm⟩ := packet_bound hLam hInv hu
  have hCenter : ‖ξ‖ ≤ 2 * l ^ 2 := by
    change ‖l ^ 2 • p‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l), mul_comm 2]
    exact mul_le_mul_of_nonneg_left hp (sq_nonneg l)
  have hrUpper : r ≤ l ^ 2 := by
    have hSep' : 2 * r ≤ ‖ξ‖ := hSep
    linarith only [hSep', hCenter]
  let S : Set Space3 := {k | ‖k‖ ≤ 3 * l ^ 2}
  have hS : MeasurableSet S := measurableSet_le measurable_norm measurable_const
  have hBall (k : Space3) (hk : k ∈ ball ξ r) : k ∈ S := by
    change ‖k‖ ≤ 3 * l ^ 2
    have hDist : ‖k - ξ‖ < r := by simpa only [dist_eq_norm] using mem_ball.mp hk
    calc
      _ ≤ ‖k - ξ‖ + ‖ξ‖ := by simpa only [sub_add_cancel] using norm_add_le (k - ξ) ξ
      _ ≤ r + 2 * l ^ 2 := add_le_add hDist.le hCenter
      _ ≤ _ := by linarith only [hrUpper]
  have huOff (k : Space3) (hk : k ∉ S) : u k = 0 :=
    indicator_of_notMem (fun h => hk (hBall k h)) m
  have hzOff (k : Space3) (hk : k ∉ S) : z k = 0 := by
    have hn : -k ∉ S := by simpa only [S, mem_ofPred_eq, norm_neg] using hk
    have hMate : realMate u k = 0 := by
      funext a
      simp [realMate, huOff (-k) hn]
    simp [z, ordinaryPacket, Pi.add_apply, Pi.smul_apply, huOff k hk, hMate]
  let W (n : ℕ) (k : Space3) : ℝ := bracket k ^ n * Real.sqrt (c.hbar * ‖k‖)
  let D (n : ℕ) : ℝ := (4 * l ^ 2) ^ n * (A * l)
  have hW (n : ℕ) : Measurable (W n) := by dsimp [W, bracket]; fun_prop
  have hD (n : ℕ) : 0 ≤ D n :=
    mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (sq_nonneg l)) _) (mul_nonneg hA hlPos.le)
  have hWBound (n : ℕ) (k : Space3) : |S.indicator (W n) k| ≤ D n := by
    by_cases hk : k ∈ S
    · have hk' : ‖k‖ ≤ 3 * l ^ 2 := hk
      have hBr : bracket k ≤ 4 * l ^ 2 := by
        calc
          _ ≤ 1 + ‖k‖ := Real.sqrt_le_iff.mpr
            ⟨by positivity, by nlinarith only [norm_nonneg k]⟩
          _ ≤ _ := by linarith only [hlSq, hk']
      have hRoot : Real.sqrt (c.hbar * ‖k‖) ≤ A * l := by
        calc
          _ ≤ Real.sqrt (c.hbar * (3 * l ^ 2)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk' c.quantum.le)
          _ = _ := by
            rw [show c.hbar * (3 * l ^ 2) = (3 * c.hbar) * l ^ 2 by ring,
              Real.sqrt_mul (mul_nonneg (by norm_num) c.quantum.le), Real.sqrt_sq hlPos.le]
      rw [indicator_of_mem hk]
      change |bracket k ^ n * Real.sqrt (c.hbar * ‖k‖)| ≤ D n
      have hBr₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hBr₀ n) (Real.sqrt_nonneg _))]
      exact mul_le_mul (pow_le_pow_left₀ hBr₀ hBr n) hRoot
        (Real.sqrt_nonneg _) (pow_nonneg (mul_nonneg (by norm_num) (sq_nonneg l)) _)
    · simpa only [indicator_of_notMem hk, abs_zero] using hD n
  have hWeighted (n : ℕ) : weightAmp (S.indicator (W n)) z = xWeight n f := by
    funext k
    change ((S.indicator (W n) k : ℝ) : ℂ) • z k =
      bracket k ^ n • (Real.sqrt (c.hbar * ‖k‖) • z k)
    rw [Complex.coe_smul, smul_smul]
    by_cases hk : k ∈ S
    · rw [indicator_of_mem hk]
    · rw [hzOff k hk, smul_zero, smul_zero]
  have hX (n : ℕ) : Amplitude (xWeight n f) ∧ normAmp (xWeight n f) ≤ D n * normAmp z := by
    rw [← hWeighted n]
    exact QG.Scalar.Laboratory.faceGreen_bounded_weight ((hW n).indicator hS) (hD n) (.of_forall (hWBound n)) hz
  have he : toAmp c f =ᵐ[volume] z := toAmp_toEnergy c z
  refine ⟨⟨fun n => (hX n).1, amplitude_congr he.symm hz⟩, ?_, he⟩
  have hzn : normAmp z ≤ (2 * M) * M :=
    hzNorm.trans (mul_le_mul_of_nonneg_left (huNorm.trans hmNorm) (mul_nonneg zero_le_two hM₀))
  calc
    xNorm 1 f ≤ D 1 * normAmp z := (hX 1).2
    _ ≤ D 1 * ((2 * M) * M) := mul_le_mul_of_nonneg_left hzn (hD 1)
    _ = (8 * A * M ^ 2) * l ^ 3 := by dsimp only [D]; ring
    _ ≤ C * l ^ 3 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg hlPos.le _)

end QG.Scalar.Fields
