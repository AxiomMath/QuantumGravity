import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRemainder
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingTaylor

/-! Uniform weighted Fourier bounds after subtraction of the phase-space Taylor polynomial. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff SchwartzMap

set_option autoImplicit false

local notation "Phase" => Space3 × Space3

private theorem grazingTaylorBound_derivatives (P : Phase → ℂ) (hP : ContDiff ℝ ∞ P)
    (r : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hOrigin : ∀ n ≤ r, ‖iteratedFDeriv ℝ n P 0‖ ≤ A)
    (hHigh : ∀ n > r, ∀ p, iteratedFDeriv ℝ n P p = 0) :
    ∀ n p, ‖iteratedFDeriv ℝ n P p‖ ≤ A * (r+1 : ℝ) * (1+‖p‖)^(r+1) := by
  let d := r + 1
  have hDown : ∀ n ≤ d, ∀ p : Phase, ‖iteratedFDeriv ℝ n P p‖ ≤
      A * ((d-n : ℕ) : ℝ) * (1+‖p‖)^(d-n) := by
    intro n hn
    induction hn using Nat.decreasingInduction with
    | self =>
      intro p
      rw [hHigh d (Nat.lt_succ_self r) p]
      simp
    | of_succ n hn ih =>
      intro p
      have hWeight : 1 ≤ 1+‖p‖ := le_add_of_nonneg_right (norm_nonneg _)
      have hBound (v : Phase) (hv : v ∈ segment ℝ (0 : Phase) p) :
          ‖fderiv ℝ (iteratedFDeriv ℝ n P) v‖ ≤
            A * ((d-(n+1) : ℕ) : ℝ) * (1+‖p‖)^(d-(n+1)) := by
        rw [norm_fderiv_iteratedFDeriv]
        have hpv : ‖v‖ ≤ ‖p‖ := by
          simpa only [sub_zero] using norm_sub_le_of_mem_segment hv
        exact (ih v).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (add_le_add_right hpv 1) _) (by positivity))
      have hMean := (convex_segment (0 : Phase) p).norm_image_sub_le_of_norm_fderiv_le
        (fun v _ => hP.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n) v)
        hBound (left_mem_segment ℝ (0 : Phase) p) (right_mem_segment ℝ (0 : Phase) p)
      rw [sub_zero] at hMean
      have hCount : d-(n+1)+1 = d-n := by omega
      have hCountCast : ((d-n : ℕ) : ℝ) = ((d-(n+1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hCount.symm
      have hDifference :
          ‖iteratedFDeriv ℝ n P p - iteratedFDeriv ℝ n P 0‖ ≤
            A * ((d-(n+1) : ℕ) : ℝ) * (1+‖p‖)^(d-n) := by
        calc
          _ ≤ _ := hMean
          _ ≤ A * ((d-(n+1) : ℕ) : ℝ) * (1+‖p‖)^(d-(n+1)) * (1+‖p‖) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
          _ = _ := by rw [mul_assoc (A * ((d-(n+1) : ℕ) : ℝ)), ← pow_succ, hCount]
      have hAtZero : ‖iteratedFDeriv ℝ n P 0‖ ≤ A * (1+‖p‖)^(d-n) :=
        (hOrigin n (by dsimp only [d] at hn; omega)).trans
          (le_mul_of_one_le_right hA (one_le_pow₀ hWeight))
      calc
        _ = ‖(iteratedFDeriv ℝ n P p - iteratedFDeriv ℝ n P 0) +
              iteratedFDeriv ℝ n P 0‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add hDifference hAtZero
        _ = _ := by rw [hCountCast]; ring
  intro n p
  by_cases hn : n ≤ d
  · have hCount : ((d-n : ℕ) : ℝ) ≤ (r+1 : ℝ) := by
      exact_mod_cast Nat.sub_le d n
    have hWeight : (1+‖p‖)^(d-n) ≤ (1+‖p‖)^(r+1) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.sub_le d n)
    exact (hDown n hn p).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hCount hA) hWeight (by positivity) (by positivity))
  · rw [hHigh n (lt_of_le_of_lt (Nat.le_succ r) (lt_of_not_ge hn)) p, norm_zero]
    positivity

theorem pilotGrazingTaylor_bound (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (r k j : ℕ) {c : ℝ} (hc : 0 < c) (m : ℕ → ℕ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ K ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (g : 𝓢(Space3, ℂ)),
    (∀ q, schwartzSeminormFamily ℝ Space3 ℂ q g ≤ S q) →
    ∀ (F : Phase → ℂ), ContDiff ℝ ∞ F →
    (∀ n ≤ r, ‖iteratedFDeriv ℝ n F 0‖ ≤ l^2 * T n) →
    (∀ n > r, ∀ p : Phase, ‖p.2‖ ≤ c*l →
      ‖iteratedFDeriv ℝ n F p‖ ≤ (l⁻¹)^k * T n) →
    (∀ n, ∀ p : Phase, c*l ≤ ‖p.2‖ →
      ‖iteratedFDeriv ℝ n F p‖ ≤ l^(m n) * T n * (1+‖p‖)^(r+1)) →
    ∀ X : Space3, let R := fun z : Space3 => F (X,z) - pilotGrazingTaylor F r (X,z)
      Function.HasTemperateGrowth R ∧
      (1+‖X‖)^j * ‖faceFlatComplexFourier
        (SchwartzMap.smulLeftCLM ℂ R (faceFlatComplexFourier g)) (-X)‖ ≤ K * (l⁻¹)^k := by
  let M := ∑ i ∈ Finset.range (r+1), T i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hT i
  let Z := M * (r+1 : ℝ)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  let U (n : ℕ) := T n + Z
  let a (n : ℕ) := max (m n) 2
  obtain ⟨K, hK, hFourier⟩ := pilotGrazingSymbol_remainder S hS r k j hc a U
    (fun n => add_nonneg (hT n) hZ)
  refine ⟨K, hK, ?_⟩
  intro l hl g hg F hF hOrigin hNear hFar
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  let P := pilotGrazingTaylor F r
  obtain ⟨hP, hZero, hHigh⟩ := pilotGrazingTaylor_jets F hF r
  have hSub (n : ℕ) (p : Phase) :
      iteratedFDeriv ℝ n (F - P) p = iteratedFDeriv ℝ n F p - iteratedFDeriv ℝ n P p :=
    iteratedFDeriv_sub_apply (hF.of_le (by simp)).contDiffAt (hP.of_le (by simp)).contDiffAt
  have hPolyOrigin (n : ℕ) (hn : n ≤ r) : ‖iteratedFDeriv ℝ n P 0‖ ≤ l^2 * M := by
    have hJet : iteratedFDeriv ℝ n (F - P) 0 = 0 := hZero n hn
    rw [hSub n 0] at hJet
    rw [← sub_eq_zero.mp hJet]
    exact (hOrigin n hn).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => hT i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
      (sq_nonneg l))
  have hPoly (n : ℕ) (p : Phase) :
      ‖iteratedFDeriv ℝ n P p‖ ≤ l^2 * Z * (1+‖p‖)^(r+1) := by
    simpa only [Z, mul_assoc] using
      grazingTaylorBound_derivatives P hP r (mul_nonneg (sq_nonneg l) hM) hPolyOrigin hHigh n p
  have hNearRes (n : ℕ) (hn : n > r) (p : Phase) (hp : ‖p.2‖ ≤ c*l) :
      ‖iteratedFDeriv ℝ n (F - P) p‖ ≤ (l⁻¹)^k * U n := by
    rw [hSub, hHigh n hn p, sub_zero]
    exact (hNear n hn p hp).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hZ) (pow_nonneg (inv_nonneg.mpr hl₀) k))
  have hFarRes (n : ℕ) (p : Phase) (hp : c*l ≤ ‖p.2‖) :
      ‖iteratedFDeriv ℝ n (F - P) p‖ ≤ l^(a n) * U n * (1+‖p‖)^(r+1) := by
    have hFT : l^(m n) ≤ l^(a n) := pow_le_pow_right₀ hl (le_max_left _ _)
    have hPT : l^2 ≤ l^(a n) := pow_le_pow_right₀ hl (le_max_right _ _)
    have hW : 0 ≤ (1+‖p‖)^(r+1) := by positivity
    rw [hSub]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ l^(m n) * T n * (1+‖p‖)^(r+1) + l^2 * Z * (1+‖p‖)^(r+1) :=
        add_le_add (hFar n p hp) (hPoly n p)
      _ ≤ l^(a n) * T n * (1+‖p‖)^(r+1) + l^(a n) * Z * (1+‖p‖)^(r+1) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFT (hT n)) hW)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPT hZ) hW)
      _ = _ := by dsimp only [U]; rw [mul_add, add_mul]
  exact hFourier hl g hg (F - P) (hF.sub hP) hZero hNearRes hFarRes

end QG.Scalar.Measurements.Stations
