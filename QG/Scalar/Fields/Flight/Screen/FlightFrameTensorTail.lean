import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSlotTail
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinarySlots

noncomputable section

open Filter MeasureTheory Set
open scoped SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private slotTail_decay slotTail_separation slotTailBranch slotTailBranch_continuous from
  QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSlotTail
open private exteriorDensity exteriorDensity_nonneg exteriorDensity_sq_shift_integrable
  exteriorDensity_sq_integral from QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalExterior
open private phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

theorem flight_frame_tensor_tail {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (r : ℕ) :
    ∃ M ≥ (1:ℝ), ∀ {N : ℕ} {l : ℝ}, 1 ≤ l → (N:ℝ) ≤ l →
    ∀ (y p : Space3), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    let m := pilotGrazingSpectrum N 4 (l^2) y p H
    ∀ a : Component, MemLp (fun k => m k a) 2 volume ∧
      (∫ k, ‖m k a‖^2) ≤ (M*l^4)^2 ∧
      ∀ b : Space3 → ℝ, Measurable b → (∀ k, b k ∈ Icc (0:ℝ) 1) →
      (∀ k, ‖(l^2)⁻¹ • k‖ ∈ Icc (1/4:ℝ) 4 → b k = 0) →
      (∫ k, (b k * ‖m k a‖)^2) ≤ (M*(l⁻¹)^r)^2 := by
  let s := r + 4
  obtain ⟨D₀, hD₀, hDecay₀⟩ := slotTail_decay hU (0 + 2)
  obtain ⟨D, hD, hDecay⟩ := slotTail_decay hU (s + 2)
  let I := ∫ z, exteriorDensity z^2
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  let Q := Real.sqrt I
  have hQ₀ : 0 ≤ Q := Real.sqrt_nonneg _
  have hQsq : Q^2 = I := Real.sq_sqrt hI
  let C := 4^s * D
  have hC : 0 ≤ C := mul_nonneg (by positivity) hD
  let M := 1 + (D₀ * Q + C * Q)
  have hM₀ : D₀ * Q ≤ M := (le_add_of_nonneg_right (mul_nonneg hC hQ₀)).trans
    (le_add_of_nonneg_left zero_le_one)
  have hMC : C * Q ≤ M := (le_add_of_nonneg_left (mul_nonneg hD₀ hQ₀)).trans
    (le_add_of_nonneg_left zero_le_one)
  refine ⟨M, le_add_of_nonneg_right (add_nonneg (mul_nonneg hD₀ hQ₀) (mul_nonneg hC hQ₀)), ?_⟩
  intro N l hl hNl y p hp₁ hp₂ H hH m
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hInv₀ : 0 ≤ l⁻¹ := inv_nonneg.mpr hl₀.le
  have hInv₁ : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  let ξ := l^2 • p
  let z (k : Space3) := l⁻¹ • (k - ξ)
  let ρ (k : Space3) := exteriorDensity (z k)
  have hApply (i j : Axis) (k : Space3) :
      m k (tt i j) = slotTailBranch l N 4 y ξ (H i j) k := by
    simp only [m, pilotGrazingSpectrum, tt, Sum.elim_inl, Real.sqrt_sq hl₀.le, slotTailBranch, ξ]
  have hScalar (k : Space3) : m k sc = 0 := rfl
  have hCont (a : Component) : Continuous (fun k => m k a) := by
    rcases a with ⟨i,j⟩ | ⟨⟩
    · change Continuous (fun k => m k (tt i j))
      simp_rw [hApply]
      exact slotTailBranch_continuous l N 4 y ξ (H i j)
    · change Continuous (fun k => m k sc)
      simp_rw [hScalar]
      exact continuous_const
  have hNL : l⁻¹^3 * (N : ℝ)^4 ≤ l := by
    calc
      _ ≤ l⁻¹^3 * l^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg N) hNl _) (pow_nonneg hInv₀ _)
      _ = _ := by rw [pow_succ l 3, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hl₀.ne', one_pow, one_mul]
  have hN : ‖(N : ℂ)‖ = (N : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg N)]
  have hNorm (i j : Axis) (k : Space3) : ‖m k (tt i j)‖ ≤
      l * ‖faceFlatComplexFourier (H i j) (z k)‖ := by
    rw [hApply]
    simp only [slotTailBranch, norm_mul, norm_pow (N : ℂ), hN, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hInv₀ 3), phase_norm, mul_one]
    exact mul_le_mul_of_nonneg_right hNL (norm_nonneg _)
  have hMajor (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
      (hDecayB : ∀ f ∈ U, ∀ x, (1 + ‖x‖)^(n + 2) * ‖faceFlatComplexFourier f x‖ ≤ B)
      (a : Component) (k : Space3) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
      (hSep : b ≠ 0 → (l/4)^n ≤ (1 + ‖z k‖)^n) :
      b * ‖m k a‖ ≤ (4^n * B) * (l * (l⁻¹)^n) * ρ k := by
    have hRhs : 0 ≤ (4^n * B) * (l * (l⁻¹)^n) * ρ k :=
      mul_nonneg (by positivity) (exteriorDensity_nonneg _)
    by_cases hb₀ : b = 0
    · simpa only [hb₀, zero_mul] using hRhs
    rcases a with ⟨i,j⟩ | ⟨⟩
    · change b * ‖m k (tt i j)‖ ≤ _
      have hSquare : 1 + ‖z k‖^2 ≤ (1 + ‖z k‖)^2 := by
        nlinarith only [norm_nonneg (z k)]
      have hDenom : (l/4)^n * (1 + ‖z k‖^2) ≤ (1 + ‖z k‖)^(n + 2) := by
        rw [pow_add]
        exact mul_le_mul (hSep hb₀) hSquare (by positivity) (by positivity)
      have hPoint : (l/4)^n * (1 + ‖z k‖^2) * (b * ‖m k (tt i j)‖) ≤ l * B := by
        calc
          _ ≤ (1 + ‖z k‖)^(n + 2) * (l * ‖faceFlatComplexFourier (H i j) (z k)‖) :=
            mul_le_mul hDenom ((mul_le_of_le_one_left (norm_nonneg _) hb.2).trans (hNorm i j k))
              (mul_nonneg hb.1 (norm_nonneg _)) (by positivity)
          _ = l * ((1 + ‖z k‖)^(n + 2) * ‖faceFlatComplexFourier (H i j) (z k)‖) :=
            mul_left_comm _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hDecayB _ (hH i j) _) hl₀.le
      calc
        _ ≤ (l * B) / ((l/4)^n * (1 + ‖z k‖^2)) :=
          (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hPoint)
        _ = _ := by
          dsimp only [ρ, exteriorDensity]
          rw [div_pow, inv_pow]
          field_simp
    · change b * ‖m k sc‖ ≤ _
      simpa only [hScalar, norm_zero, mul_zero] using hRhs
  have hIntegrate (e : ℝ) {u : Space3 → ℝ} (hu : AEStronglyMeasurable u volume)
      (hu₀ : ∀ k, 0 ≤ u k) (hDom : ∀ k, u k ≤ e * ρ k) :
      Integrable (fun k => u k^2) ∧ (∫ k, u k^2) ≤ e^2 * (l^3 * I) := by
    let G (k : Space3) := e^2 * ρ k^2
    have hG : Integrable G := (exteriorDensity_sq_shift_integrable ξ (inv_pos.mpr hl₀)).const_mul _
    have hSq (k : Space3) : u k^2 ≤ G k :=
      (pow_le_pow_left₀ (hu₀ k) (hDom k) 2).trans_eq (mul_pow _ _ _)
    have hInt : Integrable (fun k => u k^2) := hG.mono' (hu.pow 2) (.of_forall fun k => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hSq k)
    refine ⟨hInt, (integral_mono hInt hG hSq).trans_eq ?_⟩
    change (∫ k, e^2 * exteriorDensity (l⁻¹ • (k - ξ))^2) = _
    rw [integral_const_mul, exteriorDensity_sq_integral ξ (inv_pos.mpr hl₀), ← inv_pow, inv_inv]
  intro a
  have hOne : (1 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hAllPoint (k : Space3) : ‖m k a‖ ≤ (D₀ * l) * ρ k := by
    have hh := hMajor 0 hD₀ hDecay₀ a k hOne (fun _ => by simp)
    simpa only [pow_zero, one_mul, mul_one] using hh
  have hAll := hIntegrate (D₀ * l) (hCont a).aestronglyMeasurable.norm
    (fun _ => norm_nonneg _) hAllPoint
  refine ⟨(memLp_two_iff_integrable_sq_norm (hCont a).aestronglyMeasurable).mpr hAll.1, ?_, ?_⟩
  · calc
      _ ≤ (D₀ * l)^2 * (l^3 * I) := hAll.2
      _ = (D₀ * Q)^2 * l^5 := by rw [mul_pow D₀ Q, hQsq]; ring
      _ ≤ M^2 * l^5 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hD₀ hQ₀) hM₀ 2) (pow_nonneg hl₀.le _)
      _ ≤ (M * l^4)^2 := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) (sq_nonneg _)
  · intro b hbMeas hb hbZero
    have hSep (k : Space3) (hk : b k ≠ 0) : l/4 ≤ ‖z k‖ := by
      have hh := slotTail_separation (sq_pos_of_pos hl₀) hp₁ hp₂ (fun hh => hk (hbZero k hh))
      simpa only [Real.sqrt_sq hl₀.le, z, ξ] using hh
    have hScale : l * (l⁻¹)^s = (l⁻¹)^r * (l⁻¹)^3 := by
      dsimp only [s]
      rw [pow_add, mul_left_comm l ((l⁻¹)^r), pow_succ' (l⁻¹) 3, ← mul_assoc l,
        mul_inv_cancel₀ hl₀.ne', one_mul]
    let ε := (l⁻¹)^r
    let δ := (l⁻¹)^3
    have hTail := hIntegrate (C * (ε * δ))
      (hbMeas.aestronglyMeasurable.mul (hCont a).aestronglyMeasurable.norm)
      (fun k => mul_nonneg (hb k).1 (norm_nonneg _)) (fun k => by
        have hh := hMajor s hD hDecay a k (hb k) (fun hk => pow_le_pow_left₀
          (by positivity) ((hSep k hk).trans (le_add_of_nonneg_left zero_le_one)) s)
        rw [hScale] at hh
        exact hh)
    have hVol : δ * l^3 = 1 := by dsimp only [δ]; rw [← mul_pow, inv_mul_cancel₀ hl₀.ne', one_pow]
    calc
      _ ≤ (C * (ε * δ))^2 * (l^3 * I) := hTail.2
      _ = (C * Q * ε)^2 * (δ * l^3) * δ := by
        rw [mul_pow (C * Q) ε, mul_pow C Q, hQsq]
        ring
      _ = (C * Q * ε)^2 * δ := by rw [hVol, mul_one]
      _ ≤ (C * Q * ε)^2 := mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hInv₀ hInv₁)
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC hQ₀) (pow_nonneg hInv₀ _))
        (mul_le_mul_of_nonneg_right hMC (pow_nonneg hInv₀ _)) 2

end QG.Scalar.Fields
