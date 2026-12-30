import QG.Scalar.Fields.Newton.Evolution.HighSolvedGrowth
import QG.Scalar.Laboratory.Newton.Flow.NewtonInversePath
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput

/-! Uniform size bounds on the extended solved interval of a shrinking family. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Dynamics.Einstein (MiddleInput)
open QG.Scalar.Geometry (xNorm_add_le xNorm_nonneg)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- The order-`m` size and the inverse-frequency norm are linear in the
incident strength. The residual of the physical gradient is quadratic. -/
theorem high_solved_size {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {τ : ℝ} {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hb₀ : ∀ᶠ n in atTop, 0 < b n) (hx : MiddleInput b x) (hτ : 0 ≤ τ)
    (hClock : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) τ (y n) (z n) (grad n))
    {m : ℕ} (hm : 6 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ s, |s| ≤ τ + 1 →
      xNorm m (y n s) ≤ C * b n ∧ xNorm m (grad n (y n s) - y n s) ≤ C * (b n)^2 ∧
      Amplitude (weightAmp newtonInverseFrequency (y n s)) ∧
      normAmp (weightAmp newtonInverseFrequency (y n s)) ≤ C * b n := by
  obtain ⟨G, δ, hG, hδ, hGrowth⟩ := high_solved_growth S trial ha hWide hAngular hm
  obtain ⟨D, hD, hLabel⟩ := hx.size (m + 1)
  obtain ⟨D₀, hD₀, hLabel₀⟩ := hx.size 0
  let K := Real.sqrt c.hbar * D
  let R := Real.sqrt c.hbar * D₀
  let P := G * K
  let Q := G * K ^ 2
  let M := P + Q
  let C := max 1 (max P (max Q (R + M * (τ + 1))))
  have hT : 0 ≤ τ + 1 := by positivity
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hD
  have hP : 0 ≤ P := mul_nonneg hG.le hK
  have hQ : 0 ≤ Q := mul_nonneg hG.le (sq_nonneg _)
  have hM : 0 ≤ M := add_nonneg hP hQ
  have hCut : ∀ᶠ n in atTop, (1 + (τ + 1)) * (K * b n) ≤ δ := by
    have ht : Tendsto (fun n => (1 + (τ + 1)) * (K * b n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hb.const_mul K).const_mul (1 + (τ + 1))
    exact ht.eventually_le_const hδ
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hL.eventually hGrowth, hClock, hLive, hArc, hb₀, hb.eventually_le_const zero_lt_one,
    hLabel, hLabel₀, hCut] with n hGrowthₙ hClockₙ hLiveₙ hArcₙ hbₙ hb₁ hLabelₙ hLabel₀ₙ hCutₙ
  obtain ⟨hl, h⟩ := hArcₙ
  have hData : xNorm m (toEnergy c (x n)) ≤ K * b n := calc
    _ ≤ Real.sqrt c.hbar * normAmp (weightAmp (labelWeight (m + 1)) (x n)) :=
      (newton_energy_label c m (hx.valid n) (hx.weighted n (m + 1))).2
    _ ≤ Real.sqrt c.hbar * (D * b n) :=
      mul_le_mul_of_nonneg_left hLabelₙ (Real.sqrt_nonneg _)
    _ = _ := by rw [← mul_assoc]
  have hSmall : (1 + (τ + 1)) * xNorm m (toEnergy c (x n)) ≤ δ :=
    (mul_le_mul_of_nonneg_left hData (by positivity)).trans hCutₙ
  have hSizes := (hGrowthₙ h hτ hClockₙ hLiveₙ hSmall).2.2
  have hPath (s : ℝ) (hs : |s| ≤ τ + 1) :
      xNorm m (y n s) ≤ P * b n ∧ xNorm m (grad n (y n s) - y n s) ≤ Q * (b n)^2 := by
    have hTop := (hSizes s hs).1
    have hResidual := (hSizes s hs).2.1
    refine ⟨hTop.trans ?_, hResidual.trans ?_⟩
    · simpa only [P, mul_assoc] using mul_le_mul_of_nonneg_left hData hG.le
    · simpa only [Q, mul_pow, mul_assoc] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hData 2) hG.le
  have hbSq : (b n)^2 ≤ b n := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hb₁ hbₙ.le
  have hGradient (s : ℝ) (hs : |s| ≤ τ + 1) :
      X 2 (grad n (y n s)) ∧ normAmp (grad n (y n s)) ≤ M * b n := by
    have hg := (h.gradient s).1
    have hy := h.smooth s
    have hDiff := x_sub (hg m) (hy m)
    refine ⟨hg 2, ?_⟩
    calc
      _ ≤ xNorm m (grad n (y n s)) := (amplitude_norm_of_order (hg m)).2
      _ = xNorm m ((grad n (y n s) - y n s) + y n s) := by rw [sub_add_cancel]
      _ ≤ xNorm m (grad n (y n s) - y n s) + xNorm m (y n s) := xNorm_add_le hDiff (hy m)
      _ ≤ Q * (b n)^2 + P * b n := add_le_add (hPath s hs).2 (hPath s hs).1
      _ ≤ Q * b n + P * b n := add_le_add (mul_le_mul_of_nonneg_left hbSq hQ) le_rfl
      _ = _ := by rw [add_comm, ← add_mul]
  obtain ⟨hInverse, hInverseNorm⟩ := newton_inverse_frequency c (hx.valid n) (hx.weighted n 0)
  have hEntry : normAmp (weightAmp newtonInverseFrequency (toEnergy c (x n))) ≤ R * b n := calc
    _ ≤ Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 0) (x n)) := hInverseNorm
    _ ≤ Real.sqrt c.hbar * (D₀ * b n) :=
      mul_le_mul_of_nonneg_left hLabel₀ₙ (Real.sqrt_nonneg _)
    _ = _ := by rw [← mul_assoc]
  have hInvPath := newton_inverse_path h.solution hT (mul_nonneg hM hbₙ.le)
    (newton_energy_label c 2 (hx.valid n) (hx.weighted n 3)).1 hInverse hEntry hGradient
  have hPC : P ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hQC : Q ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRC : R + M * (τ + 1) ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  intro s hs
  obtain ⟨hInv, hInvNorm⟩ := hInvPath s hs
  refine ⟨(hPath s hs).1.trans (mul_le_mul_of_nonneg_right hPC hbₙ.le),
    (hPath s hs).2.trans (mul_le_mul_of_nonneg_right hQC (sq_nonneg _)), hInv, ?_⟩
  calc
    _ ≤ R * b n + (M * b n) * |s| := hInvNorm
    _ ≤ R * b n + (M * b n) * (τ + 1) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (mul_nonneg hM hbₙ.le))
    _ = (R + M * (τ + 1)) * b n := by ring
    _ ≤ C * b n := mul_le_mul_of_nonneg_right hRC hbₙ.le

end QG.Scalar.Fields
