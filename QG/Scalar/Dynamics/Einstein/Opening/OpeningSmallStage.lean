import QG.Scalar.Integration.Splitting.RegisteredOuterSpacing
import QG.Scalar.Scattering.UpperClock.Calibration.PaidTrialMesh
import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcRotation

/-! On the small opening branch, the meeting and cutoff scales have comparable stages. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

/-- Above the opening radius, the small-stage test bounds the squared opening size
at the stage of the cutoff scale. -/
theorem opening_small_stage_of_exponent (c : Constants) {W : Windows} (hW : TrialOnsets W)
    {L b : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ n, openingRadius W ρ (L n) < b n)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hSmall : ∀ᶠ n in atTop,
      (W.stage (L n * (b n)^2 / (16 * c.mass)) : ℝ)^p * (b n)^2 < 1) :
    ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n ^ (5 : ℕ)) : ℝ)^(-p) := by
  obtain ⟨d, hScale, hSep, hIndex⟩ := hW.levels
  let B (n : ℕ) := L n ^ (1/2 : ℝ)
  have hB : Tendsto B atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hL
  have hLarge :
      Tendsto (fun n => L n ^ (4999/10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4999/10000)).comp hL
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hDenom : 0 < 16 * c.mass := by positivity
  filter_upwards [hL.eventually_ge_atTop 1,
    hB.eventually (QG.Scalar.Integration.RegisteredOuterSpacing.eventually_stage_close_pow W d hScale hSep hIndex),
    (W.unbounded.comp hB).eventually_ge_atTop 1, hLarge.eventually_ge_atTop (16 * c.mass),
    (opening_meeting_scale W hL hb hρ hr).2, hSmall]
    with n hL₁ hClose hBaseStage hMassScale hMeeting hSmallStage
  have hL₀ : 0 ≤ L n := zero_le_one.trans hL₁
  have hB₀ : 0 ≤ B n := Real.rpow_nonneg hL₀ _
  have hB₁ : 1 ≤ B n := Real.one_le_rpow hL₁ (by norm_num)
  have hBaseToCutoff : B n ≤ L n ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hCutoff : L n ^ (5 : ℕ) ∈ Icc (B n ^ (2/3 : ℝ)) (B n ^ (20 : ℕ)) := by
    refine ⟨(Real.rpow_le_self_of_one_le hB₁ (by norm_num)).trans hBaseToCutoff, ?_⟩
    rw [← Real.rpow_natCast (B n)]
    change L n ^ (5 : ℕ) ≤ (L n ^ (1/2 : ℝ)) ^ ((20 : ℕ) : ℝ)
    rw [← Real.rpow_mul hL₀, ← Real.rpow_natCast (L n)]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hBaseToMeeting : B n ≤ L n * (b n)^2 / (16 * c.mass) := by
    apply (le_div_iff₀ hDenom).2
    calc
      B n * (16 * c.mass) ≤ B n * L n ^ (4999/10000 : ℝ) :=
        mul_le_mul_of_nonneg_left hMassScale hB₀
      _ = L n ^ (9999/10000 : ℝ) := by
        dsimp only [B]
        rw [← Real.rpow_add (zero_lt_one.trans_le hL₁)]
        norm_num
      _ ≤ _ := hMeeting.1
  let R : ℕ := W.stage (L n ^ (5 : ℕ))
  let S : ℕ := W.stage (L n * (b n)^2 / (16 * c.mass))
  have hR₁ : 1 ≤ R := hBaseStage.trans (W.increasing hBaseToCutoff)
  have hS₁ : 1 ≤ S := hBaseStage.trans (W.increasing hBaseToMeeting)
  have hRS : R ≤ 2 * S := calc
    R ≤ W.stage (B n) + 1 := (hClose _ hCutoff).1
    _ ≤ S + 1 := Nat.add_le_add_right (W.increasing hBaseToMeeting) 1
    _ ≤ 2 * S := by omega
  have hPow : (R : ℝ)^p ≤ 2 * (S : ℝ)^p := calc
    _ ≤ (2 * (S : ℝ))^p :=
      Real.rpow_le_rpow (Nat.cast_nonneg R) (by exact_mod_cast hRS) hp
    _ = (2 : ℝ)^p * (S : ℝ)^p :=
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg S)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) hp')
      (Real.rpow_nonneg (Nat.cast_nonneg S) _)
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hR₁)
  change (b n)^2 ≤ 2 * (R : ℝ)^(-p)
  rw [Real.rpow_neg hRpos.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hRpos _)).2
  calc
    (b n)^2 * (R : ℝ)^p ≤ 2 * ((S : ℝ)^p * (b n)^2) := by
      rw [mul_comm ((b n)^2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hPow (sq_nonneg _)
    _ ≤ 2 := by linarith only [hSmallStage]

/-- Specialize the stage comparison to the opening exponent `5/8`. -/
theorem opening_small_stage (c : Constants) {W : Windows} (hW : TrialOnsets W)
    {L b : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ n, openingRadius W ρ (L n) < b n)
    (hSmall : ∀ᶠ n in atTop,
      (W.stage (L n * (b n)^2 / (16 * c.mass)) : ℝ)^(5/8 : ℝ) * (b n)^2 < 1) :
    ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n ^ (5 : ℕ)) : ℝ)^(-(5/8 : ℝ)) :=
  opening_small_stage_of_exponent c hW hL hb hρ hr (by norm_num) (by norm_num) hSmall

/-- The two meeting-stage tests cover every subsequence after further extraction. -/
theorem opening_stage_split (c : Constants) {W : Windows} (hW : TrialOnsets W)
    {L b : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ n, openingRadius W ρ (L n) < b n)
    (good : ℕ → Prop)
    (large : ∀ φ : ℕ → ℕ, StrictMono φ →
      (∀ᶠ n in atTop,
        1 ≤ (W.stage (L (φ n) * (b (φ n))^2 / (16 * c.mass)) : ℝ)^(23/32 : ℝ) * (b (φ n))^2) →
      ((∀ᶠ n in atTop,
        1 ≤ (W.stage (L (φ n) * (b (φ n))^2 / (16 * c.mass)) : ℝ)^(5/8 : ℝ) * (b (φ n))^2) ∨
        (∀ᶠ n in atTop, (b (φ n))^2 ≤ 2 * (W.stage (L (φ n)^5) : ℝ)^(-(5/8 : ℝ)))) →
      ∀ᶠ n in atTop, good (φ n))
    (small : ∀ φ : ℕ → ℕ, StrictMono φ →
      (∀ᶠ n in atTop, (b (φ n))^2 ≤ 2 * (W.stage (L (φ n)^5) : ℝ)^(-(23/32 : ℝ))) →
      ∀ᶠ n in atTop, good (φ n)) :
    ∀ᶠ n in atTop, good n := by
  classical
  let high (p : ℝ) (n : ℕ) :=
    1 ≤ (W.stage (L n * (b n)^2 / (16 * c.mass)) : ℝ)^p * (b n)^2
  have bound {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {φ : ℕ → ℕ} (hφ : StrictMono φ)
      (hLow : ∀ n, ¬ high p (φ n)) :
      ∀ᶠ n in atTop, (b (φ n))^2 ≤ 2 * (W.stage (L (φ n)^5) : ℝ)^(-p) :=
    opening_small_stage_of_exponent c hW (hL.comp hφ.tendsto_atTop) (hb.comp hφ.tendsto_atTop)
      hρ (fun n => hr (φ n)) hp hp' (.of_forall fun n => lt_of_not_ge (hLow n))
  by_contra h
  obtain ⟨φ, hφ, fail⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  by_cases hWide : ∀ᶠ n in atTop, high (23/32) (φ n)
  · by_cases hHigh : ∀ᶠ n in atTop, high (5/8) (φ n)
    · obtain ⟨n, hn⟩ := (large φ hφ hWide (Or.inl hHigh)).exists
      exact fail n hn
    · obtain ⟨ψ, hψ, hLow⟩ := extraction_of_frequently_atTop (not_eventually.mp hHigh)
      have hφψ := hφ.comp hψ
      have hCap := bound (p := 5/8) (by norm_num) (by norm_num) hφψ hLow
      obtain ⟨n, hn⟩ :=
        (large (φ ∘ ψ) hφψ (hψ.tendsto_atTop.eventually hWide) (Or.inr hCap)).exists
      exact fail (ψ n) hn
  · obtain ⟨ψ, hψ, hLow⟩ := extraction_of_frequently_atTop (not_eventually.mp hWide)
    have hφψ := hφ.comp hψ
    have hCap := bound (p := 23/32) (by norm_num) (by norm_num) hφψ hLow
    obtain ⟨n, hn⟩ := (small (φ ∘ ψ) hφψ hCap).exists
    exact fail (ψ n) hn

end QG.Scalar.Dynamics.Einstein
