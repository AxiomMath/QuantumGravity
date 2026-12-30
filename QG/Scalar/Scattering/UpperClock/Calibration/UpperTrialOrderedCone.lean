import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! The scalar two-copy cone argument for the ordered soft polynomial. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering

/-- The commuting value of the ordered sine, step and biased slack operation. -/
def trialOrderedGate (J K U H : ℝ) : ℝ := J ^ 2 + K * U * H * U * K

/-- The correction between the two occurrences of the measured gate. -/
def trialOrderedCorrection (bias beta P E Eν A : ℝ) : ℝ :=
  bias * P - beta * E - A * Eν * A

/-- The classical value of one copy with its own mass and gate. -/
def trialOrderedCopy (γ P W correction : ℝ) : ℝ :=
  P - γ * ((1 - W) * P * (1 - W)) + W * correction * W

/-- The exterior sine comes from copy one. -/
def trialOrderedTwo (J first second : ℝ) : ℝ :=
  first + (1 / 7 : ℝ) * (J * (first - second) * J)

/-- The biased slack uses the regularized length of the clipped momentum. -/
def trialOrderedSlack (a h P V momentumNorm : ℝ) : ℝ :=
  P + V ^ 2 * (V - Real.sqrt (momentumNorm ^ 2 + a ^ 2 / h ^ 4))

theorem trialOrderedGate_mem_Icc {J K U H : ℝ} (hTrig : J ^ 2 + K ^ 2 = 1)
    (hU : U ∈ Icc (0 : ℝ) 1) (hH : H ∈ Icc (0 : ℝ) 1) :
    trialOrderedGate J K U H ∈ Icc (0 : ℝ) 1 := by
  have hUV : U ^ 2 * H ≤ 1 := by
    have hU₂ : U ^ 2 ≤ 1 := by nlinarith [mul_nonneg hU.1 (sub_nonneg.mpr hU.2)]
    calc
      _ ≤ U ^ 2 * 1 := mul_le_mul_of_nonneg_left hH.2 (sq_nonneg _)
      _ ≤ 1 := by simpa only [mul_one] using hU₂
  have he : trialOrderedGate J K U H = J ^ 2 + K ^ 2 * (U ^ 2 * H) := by
    unfold trialOrderedGate
    ring
  rw [he]
  refine ⟨by positivity [hH.1], ?_⟩
  calc
    _ ≤ J ^ 2 + K ^ 2 * 1 :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hUV (sq_nonneg _))
    _ = 1 := by rwa [mul_one]

theorem trialOrderedGate_small {J K U H ε : ℝ} (hJ : J = 0)
    (hTrig : J ^ 2 + K ^ 2 = 1) (hU : U ∈ Icc (0 : ℝ) 1)
    (hH : H ∈ Icc (0 : ℝ) ε) : trialOrderedGate J K U H ≤ ε := by
  have hK : K ^ 2 = 1 := by simpa [hJ] using hTrig
  have hU₂ : U ^ 2 ≤ 1 := by nlinarith [mul_nonneg hU.1 (sub_nonneg.mpr hU.2)]
  calc
    trialOrderedGate J K U H = K ^ 2 * (U ^ 2 * H) := by
      rw [hJ, trialOrderedGate]
      ring
    _ = U ^ 2 * H := by rw [hK, one_mul]
    _ ≤ 1 * H := mul_le_mul_of_nonneg_right hU₂ hH.1
    _ ≤ ε := by simpa only [one_mul] using hH.2

theorem trialOrderedCopy_abs_le {γ P W correction pBound rBound : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) (hW : W ∈ Icc (0 : ℝ) 1)
    (hP : |P| ≤ pBound) (hR : |correction| ≤ rBound) :
    |trialOrderedCopy γ P W correction| ≤ pBound + rBound := by
  have hQ : (1 - W) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hW.1 (sub_nonneg.mpr hW.2)]
  have hW₂ : W ^ 2 ≤ 1 := by nlinarith [mul_nonneg hW.1 (sub_nonneg.mpr hW.2)]
  let F := 1 - γ * (1 - W) ^ 2
  have hF₀ : 0 ≤ F := by
    have h := mul_le_mul_of_nonneg_left hQ hγ.1
    dsimp [F]
    linarith [hγ.2]
  have hF₁ : F ≤ 1 := sub_le_self _ (mul_nonneg hγ.1 (sq_nonneg _))
  have he : trialOrderedCopy γ P W correction = F * P + W ^ 2 * correction := by
    unfold trialOrderedCopy F
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hF₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hF₁).trans hP
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hW₂).trans hR

theorem trialOrderedCopy_change_abs_le {γ P W correction pBound rBound : ℝ}
    (hγ : 0 ≤ γ) (hW : W ∈ Icc (0 : ℝ) 1)
    (hP : |P| ≤ pBound) (hR : |correction| ≤ rBound) :
    |trialOrderedCopy γ P W correction - P| ≤ γ * pBound + rBound := by
  have hQ : (1 - W) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hW.1 (sub_nonneg.mpr hW.2)]
  have hW₂ : W ^ 2 ≤ 1 := by nlinarith [mul_nonneg hW.1 (sub_nonneg.mpr hW.2)]
  have he : trialOrderedCopy γ P W correction - P =
      -(γ * ((1 - W) ^ 2 * P)) + W ^ 2 * correction := by
    unfold trialOrderedCopy
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hγ, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hQ).trans hP) hγ
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hW₂).trans hR

theorem trialOrderedCopy_small_gate_abs_le {γ P W correction pBound rBound ε : ℝ}
    (hγ : 0 ≤ γ) (hW : W ∈ Icc (0 : ℝ) 1) (hWε : W ≤ ε)
    (hP : |P| ≤ pBound) (hR : |correction| ≤ rBound) :
    |trialOrderedCopy γ P W correction - (1 - γ) * P| ≤
      (2 * γ * ε) * pBound + ε ^ 2 * rBound := by
  have hW₂ := pow_le_pow_left₀ hW.1 hWε 2
  have hF₀ : 0 ≤ γ * (W * (2 - W)) := by
    exact mul_nonneg hγ (mul_nonneg hW.1 (by linarith [hW.2]))
  have hF₁ : γ * (W * (2 - W)) ≤ 2 * γ * ε := by
    calc
      _ ≤ γ * (W * 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self 2 hW.1) hW.1) hγ
      _ ≤ _ := by
        rw [show 2 * γ * ε = γ * (ε * 2) by ring]
        gcongr
  have he : trialOrderedCopy γ P W correction - (1 - γ) * P =
      (γ * (W * (2 - W))) * P + W ^ 2 * correction := by
    unfold trialOrderedCopy
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hF₀]
    exact (mul_le_mul_of_nonneg_right hF₁ (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hP (hF₀.trans hF₁))
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right hW₂ (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hR (sq_nonneg _))

theorem trialOrderedTwo_abs_le {J first second B : ℝ} (hJ : J ^ 2 ≤ 1)
    (h₁ : |first| ≤ B) (h₂ : |second| ≤ B) :
    |trialOrderedTwo J first second| ≤ (9 / 7 : ℝ) * B := by
  have he : trialOrderedTwo J first second = first + (J ^ 2 / 7) * (first - second) := by
    unfold trialOrderedTwo
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ J ^ 2 / 7)]
  have hb := (abs_sub_le first 0 second).trans
    (add_le_add (by simpa only [sub_zero] using h₁) (by simpa only [zero_sub, abs_neg] using h₂))
  have hJ' : J ^ 2 / 7 ≤ 1 / 7 := by linarith
  have hB : 0 ≤ B := (abs_nonneg _).trans h₁
  calc
    _ ≤ B + (1 / 7) * (B + B) := add_le_add h₁ (mul_le_mul hJ' hb
      (abs_nonneg _) (by norm_num))
    _ = _ := by ring

theorem trialOrderedSlack_le {a h P V momentumNorm v d : ℝ}
    (hV : V ∈ Icc (0 : ℝ) v) (hM : 0 ≤ momentumNorm) (hd : 0 ≤ d)
    (hdefect : V - momentumNorm ≤ d) :
    trialOrderedSlack a h P V momentumNorm ≤ P + v ^ 2 * d := by
  have hs : momentumNorm ≤ Real.sqrt (momentumNorm ^ 2 + a ^ 2 / h ^ 4) := by
    apply Real.le_sqrt hM (by positivity) |>.mpr
    exact le_add_of_nonneg_right (by positivity)
  have hV₂ : V ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hV.1 hV.2 2
  exact add_le_add (le_refl P) ((mul_le_mul_of_nonneg_left (by linarith : V -
    Real.sqrt (momentumNorm ^ 2 + a ^ 2 / h ^ 4) ≤ d) (sq_nonneg V)).trans
    (mul_le_mul_of_nonneg_right hV₂ hd))

/-- On the exterior sine, the proof uses only the pointwise absolute bound.
Off that sine all thresholds and polynomials are from copy one. The three
budget inequalities are dimensionless after removing the common factor a³. -/
theorem trialOrderedTwo_cone {a v d D h γ J U L ε : ℝ}
    {P₁ P₂ W₁ W₂ R₁ R₂ pCap rCap : ℝ}
    (ha : 0 < a) (hv : v ∈ Icc (a / 2) (2 * a)) (hd : d ∈ Icc (0 : ℝ) v)
    (hh : 0 < h) (hγ : γ ∈ Icc (0 : ℝ) 1) (hJ : J ^ 2 ≤ 1)
    (hD : D ≤ 2 * v * d) (hJdefect : J ≠ 0 → a ^ 2 / 16 ≤ D)
    (hUdefect : U ≠ 0 → a ^ 2 / h ≤ D)
    (hW₁ : W₁ ∈ Icc (0 : ℝ) 1) (hW₂ : W₂ ∈ Icc (0 : ℝ) 1)
    (hWZero : J = 0 → U = 0 → W₁ = 0)
    (hWSmall : J = 0 → L < a ^ 3 / h → W₁ ≤ ε)
    (hP : -(v ^ 2 * d) ≤ P₁) (hL : L ≤ P₁ + v ^ 2 * d)
    (hP₁ : |P₁| ≤ pCap * a ^ 3) (hP₂ : |P₂| ≤ pCap * a ^ 3)
    (hR₁ : |R₁| ≤ rCap * a ^ 3) (hR₂ : |R₂| ≤ rCap * a ^ 3)
    (hExterior : pCap + rCap ≤ 7 / 18432)
    (hFar : γ * pCap + rCap + 4 * γ ≤ 1 / h)
    (hNear : 2 * γ * ε * pCap + ε ^ 2 * rCap ≤ γ / (8 * h)) :
    -(1 - γ / 2) * (v ^ 2 * d) ≤
      trialOrderedTwo J (trialOrderedCopy γ P₁ W₁ R₁) (trialOrderedCopy γ P₂ W₂ R₂) := by
  let B := v ^ 2 * d
  let first := trialOrderedCopy γ P₁ W₁ R₁
  let second := trialOrderedCopy γ P₂ W₂ R₂
  have hv₀ : 0 < v := (by positivity : 0 < a / 2).trans_le hv.1
  have hB₀ : 0 ≤ B := mul_nonneg (sq_nonneg _) hd.1
  change -(1 - γ / 2) * B ≤ trialOrderedTwo J first second
  by_cases hJ0 : J = 0
  · have he : trialOrderedTwo J first second = first := by simp [trialOrderedTwo, hJ0]
    rw [he]
    by_cases hU0 : U = 0
    · have hw := hWZero hJ0 hU0
      have he₁ : first = (1 - γ) * P₁ := by simp only [first, trialOrderedCopy, hw]; ring
      rw [he₁]
      have hP' := mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hγ.2)
      change -B ≤ P₁ at hP
      nlinarith [mul_nonneg hγ.1 hB₀]
    · have hBmin : a ^ 3 / (4 * h) ≤ B := by
        have hsmall : a ^ 2 / h ≤ 2 * v * d := (hUdefect hU0).trans hD
        have hmul := mul_le_mul_of_nonneg_right hsmall hv₀.le
        calc
          _ = (a ^ 2 / h) * (a / 2) / 2 := by ring
          _ ≤ ((a ^ 2 / h) * v) / 2 := by gcongr; exact hv.1
          _ ≤ _ := by dsimp [B]; nlinarith
      by_cases hLfar : a ^ 3 / h ≤ L
      · have hBmax : B ≤ 8 * a ^ 3 := by
          calc
            B ≤ v ^ 3 := by
              dsimp [B]
              nlinarith [mul_le_mul_of_nonneg_left hd.2 (sq_nonneg v)]
            _ ≤ (2 * a) ^ 3 := pow_le_pow_left₀ hv₀.le hv.2 3
            _ = _ := by ring
        have hChange := (abs_le.mp (trialOrderedCopy_change_abs_le hγ.1 hW₁ hP₁ hR₁)).1
        have hBudget := mul_le_mul_of_nonneg_right hFar (pow_nonneg ha.le 3)
        have hPay := mul_le_mul_of_nonneg_left hBmax (show 0 ≤ γ / 2 by positivity [hγ.1])
        change L ≤ P₁ + B at hL
        change -(γ * (pCap * a ^ 3) + rCap * a ^ 3) ≤ first - P₁ at hChange
        nlinarith [hLfar, hL, hChange, hPay, hBudget,
          show 1 / h * a ^ 3 = a ^ 3 / h by ring]
      · have hChange := (abs_le.mp (trialOrderedCopy_small_gate_abs_le hγ.1 hW₁
          (hWSmall hJ0 (lt_of_not_ge hLfar)) hP₁ hR₁)).1
        have hBudget := mul_le_mul_of_nonneg_right hNear (pow_nonneg ha.le 3)
        have hPay := mul_le_mul_of_nonneg_left hBmin (show 0 ≤ γ / 2 by positivity [hγ.1])
        change -B ≤ P₁ at hP
        have hP' := mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hγ.2)
        change -((2 * γ * ε) * (pCap * a ^ 3) + ε ^ 2 * (rCap * a ^ 3)) ≤
          first - (1 - γ) * P₁ at hChange
        nlinarith [hPay, hBudget, hP', hChange,
          show γ / (8 * h) * a ^ 3 = (γ / 2) * (a ^ 3 / (4 * h)) by ring]
  · have hdmin : v / 128 ≤ d := by
      have h₁ : a ^ 2 / 16 ≤ 2 * v * d := (hJdefect hJ0).trans hD
      have h₂ := pow_le_pow_left₀ hv₀.le hv.2 2
      apply (le_of_mul_le_mul_left _ hv₀)
      nlinarith
    have hBmin : a ^ 3 / 1024 ≤ B := by
      have hv₃ := pow_le_pow_left₀ (show 0 ≤ a / 2 by positivity) hv.1 3
      have hd' := mul_le_mul_of_nonneg_left hdmin (sq_nonneg v)
      dsimp [B]
      nlinarith
    have hMargin := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - γ / 2 by
      linarith [hγ.2]) hB₀
    have hAbs := (abs_le.mp (trialOrderedTwo_abs_le hJ
      (trialOrderedCopy_abs_le hγ hW₁ hP₁ hR₁)
      (trialOrderedCopy_abs_le hγ hW₂ hP₂ hR₂))).1
    have hBudget := mul_le_mul_of_nonneg_right hExterior (pow_nonneg ha.le 3)
    change -((9 / 7 : ℝ) * (pCap * a ^ 3 + rCap * a ^ 3)) ≤
      trialOrderedTwo J first second at hAbs
    nlinarith [hAbs, hMargin, hBmin, hBudget]

end QG.Scalar.Scattering
