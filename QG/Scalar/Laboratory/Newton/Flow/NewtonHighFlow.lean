import QG.Scalar.Laboratory.Newton.Flow.NewtonSobolevGrowth
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyCoercive
import QG.Scalar.Geometry.Flow.CutStability

/-! Propagation of higher physical energy orders on a signed time interval. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open QG.Scalar.Geometry (lower_X xNorm_nonneg)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

private abbrev E := ↥freeSpace

private theorem newton_high_flow_step {m : ℕ} (hm : 6 ≤ m) {D P U τ : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hU : 0 ≤ U) (hτ : 0 ≤ τ) :
    ∃ B > (0 : ℝ), ∀ {f : E → ℝ} {r : ℝ}, NewtonInteraction f r D m →
      ∀ {ρ T : ℝ} {y : ℝ → Amp} {z : Amp} {grad : Amp → Amp}, solves ρ grad z y T →
      T ≤ τ → xNorm m (y 0) ≤ U →
      (∀ t, |t| ≤ T → ‖newtonPoint (y t)‖ ≤ r ∧ xNorm (m - 1) (y t) ≤ P ∧
        X 2 (grad (y t)) ∧ newtonPoint (grad (y t)) =
          newtonPoint (y t) + newtonGradient f (newtonPoint (y t))) →
      ∀ t, |t| ≤ T → xNorm m (y t) ≤ B := by
  obtain ⟨Q, hQ, hGrowth⟩ := newton_sobolev_growth hm hD hP
  obtain ⟨A, hA, hCoerce⟩ := newton_sobolev_coercive m
  have hApos : 0 < A := zero_lt_one.trans_le hA
  let Λ := Q * A
  have hΛ : 0 ≤ Λ := mul_nonneg hQ.le hApos.le
  let F := Real.exp (((1 + Λ) * τ) / 2)
  have hF₀ : 0 ≤ F := zero_le_one.trans (Real.one_le_exp_iff.mpr
    (div_nonneg (mul_nonneg (add_nonneg zero_le_one hΛ) hτ) zero_le_two))
  have hF₂ : F ^ 2 = Real.exp ((1 + Λ) * τ) := by
    rw [show F = Real.exp (((1 + Λ) * τ) / 2) from rfl, pow_two, ← Real.exp_add]
    congr 1
    ring
  let B := 1 + A * U * F
  have hAUF : 0 ≤ A * U * F := mul_nonneg (mul_nonneg hApos.le hU) hF₀
  refine ⟨B, add_pos_of_pos_of_nonneg zero_lt_one hAUF, ?_⟩
  intro f r hInteraction ρ T y z grad hSol hTime hInit hData t ht
  let energy (s : ℝ) := newtonSobolevEnergy f m (y s)
  have hEcmp (s : ℝ) (hs : s ∈ Set.Icc (-T) T) :
      xNorm m (y s) ^ 2 ≤ A * energy s ∧ energy s ≤ A * xNorm m (y s) ^ 2 :=
    hCoerce (hSol.2 s hs).2.1 (hInteraction.jets _ (hData s (abs_le.mpr hs)).1).1
  have hE₀ (s : ℝ) (hs : s ∈ Set.Icc (-T) T) : 0 ≤ energy s :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hEcmp s hs).1) hApos
  have hDer (s : ℝ) (hs : s ∈ Set.Icc (-T) T) :
      HasDerivAt energy (deriv energy s) s ∧ |deriv energy s| ≤ Λ * energy s := by
    obtain ⟨hb, hp, hx, hg⟩ := hData s (abs_le.mpr hs)
    obtain ⟨d, hd, hdBound⟩ := hGrowth hInteraction hSol hs hb hp hx hg
    have hEq : deriv energy s = d := hd.deriv
    refine ⟨hEq.symm ▸ hd, ?_⟩
    rw [hEq]
    exact hdBound.trans ((mul_le_mul_of_nonneg_left (hEcmp s hs).1 hQ.le).trans_eq
      (mul_assoc Q A (energy s)).symm)
  have hGr := gronwall_with_error_two_sided hΛ (le_refl (0 : ℝ)) hE₀
    (fun s hs => (hDer s hs).1) (fun s hs => by simpa only [add_zero] using (hDer s hs).2) ht
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hzero : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hInitE : energy 0 ≤ A * U ^ 2 :=
    (hEcmp 0 hzero).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (xNorm_nonneg _ _) hInit 2) hApos.le)
  have hExp : Real.exp ((1 + Λ) * |t|) ≤ F ^ 2 := by
    rw [hF₂]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.trans hTime) (by positivity))
  have hEt : energy t ≤ A * U ^ 2 * F ^ 2 :=
    (by simpa only [add_zero] using hGr :
      energy t ≤ energy 0 * Real.exp ((1 + Λ) * |t|)).trans
      (mul_le_mul hInitE hExp (Real.exp_pos _).le (mul_nonneg hApos.le (sq_nonneg _)))
  have hSquare : xNorm m (y t) ^ 2 ≤ (A * U * F) ^ 2 := calc
    _ ≤ A * energy t := (hEcmp t (abs_le.mp ht)).1
    _ ≤ A * (A * U ^ 2 * F ^ 2) := mul_le_mul_of_nonneg_left hEt hApos.le
    _ = _ := by ring
  exact ((sq_le_sq₀ (xNorm_nonneg _ _) hAUF).mp hSquare).trans
    (le_add_of_nonneg_left zero_le_one)

/-- The time ceiling, the initial order-`m` norm, and the order-five
bound determine a uniform order-`m` bound on the signed interval. -/
theorem newton_high_flow {m : ℕ} (hm : 6 ≤ m) {D R U τ : ℝ}
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hU : 0 ≤ U) (hτ : 0 ≤ τ) :
    ∃ B > (0 : ℝ), ∀ {f : E → ℝ} {r : ℝ}, NewtonInteraction f r D m →
      ∀ {ρ T : ℝ} {y : ℝ → Amp} {z : Amp} {grad : Amp → Amp}, solves ρ grad z y T →
      T ≤ τ → xNorm m (y 0) ≤ U →
      (∀ t, |t| ≤ T → ‖newtonPoint (y t)‖ ≤ r ∧ xNorm 5 (y t) ≤ R ∧
        X 2 (grad (y t)) ∧ newtonPoint (grad (y t)) =
          newtonPoint (y t) + newtonGradient f (newtonPoint (y t))) →
      ∀ t, |t| ≤ T → xNorm m (y t) ≤ B := by
  induction m, hm using Nat.le_induction with
  | base => exact newton_high_flow_step (m := 6) le_rfl hD hR hU hτ
  | succ m hm ih =>
    obtain ⟨P, hP, hLower⟩ := ih
    obtain ⟨B, hB, hHigh⟩ :=
      newton_high_flow_step (m := m + 1) (by omega) hD hP.le hU hτ
    refine ⟨B, hB, ?_⟩
    intro f r hInteraction ρ T y z grad hSol hTime hInit hData t ht
    have hT : 0 ≤ T := (abs_nonneg t).trans ht
    have hzero : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
    have hInitLower : xNorm m (y 0) ≤ U :=
      ((lower_X (Nat.le_succ m) ((hSol.2 0 hzero).2.1 (m + 1))).2).trans hInit
    have hPrev := hLower (hInteraction.lower (Nat.le_succ m)) hSol hTime hInitLower hData
    refine hHigh hInteraction hSol hTime hInit (fun s hs => ?_) t ht
    obtain ⟨hb, _, hx, hg⟩ := hData s hs
    exact ⟨hb, hPrev s hs, hx, hg⟩

end QG.Scalar.Laboratory
