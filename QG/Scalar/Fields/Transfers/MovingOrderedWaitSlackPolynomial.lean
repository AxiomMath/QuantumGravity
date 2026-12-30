import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSaturation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Finite-order approximation of the flat slack step with its range preserved. -/

noncomputable section

open Set
open scoped Polynomial ENat

namespace QG.Scalar.Fields

open private exists_trialPolynomialJets from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSaturation

/-- One real polynomial approximates the entire finite derivative list
on the spectral interval and stays in the original closed range. -/
theorem movingOrderedWait_exists_range_polynomial (n : ℕ) {C η : ℝ}
    (hC : 0 ≤ C) (hη : 0 < η) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf01 : ∀ x ∈ Icc (-C) C, f x ∈ Icc (0 : ℝ) 1) :
    ∃ p : ℝ[X], (∀ x ∈ Icc (-C) C, p.eval x ∈ Icc (0 : ℝ) 1) ∧
      ∀ i ≤ n, ∀ x ∈ Icc (-C) C, |iteratedDeriv i p.eval x - iteratedDeriv i f x| ≤ η := by
  classical
  have hBdd (i : ℕ) : ∃ K : ℝ, ∀ x ∈ Icc (-C) C, |iteratedDeriv i f x| ≤ K := by
    have hci := (hf.continuous_iteratedDeriv i (by simp)).abs
    obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image hci.continuousOn
    exact ⟨K,fun x hx => hK (mem_image_of_mem _ hx)⟩
  choose K hK using hBdd
  let B := 1 + ∑ i ∈ Finset.range (n+1), |K i|
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hBi (i : ℕ) (hi : i ≤ n) (x : ℝ) (hx : x ∈ Icc (-C) C) :
      |iteratedDeriv i f x| ≤ B := by
    exact (hK i x hx).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (fun j _ => abs_nonneg (K j)) (Finset.mem_range.mpr
        (Nat.lt_succ_of_le hi))).trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))))
  let δ := min (1/4 : ℝ) (η/(1+2*B))
  have hden : 0 < 1+2*B := by linarith
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hη hden)
  have hδ₁ : δ ≤ 1/4 := min_le_left _ _
  have hδ₂ : δ*(1+2*B) ≤ η := (le_div_iff₀ hden).mp (min_le_right _ _)
  let g (x : ℝ) := δ + (1-2*δ)*f x
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_const.add (contDiff_const.mul hf)
  obtain ⟨p,hp⟩ := exists_trialPolynomialJets n C hC g hg δ hδ
  refine ⟨p,?_,?_⟩
  · intro x hx
    have he := (hp 0 (Nat.zero_le n)).2 x hx
    simp only [iteratedDeriv_zero] at he
    have hfx := hf01 x hx
    have hg₀ : δ ≤ g x := by
      exact le_add_of_nonneg_right (mul_nonneg (by linarith) hfx.1)
    have hg₁ : g x ≤ 1-δ := by
      have hh := mul_le_mul_of_nonneg_left hfx.2 (show 0 ≤ 1-2*δ by linarith)
      dsimp [g]
      linarith
    exact ⟨by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩
  · intro i hi x hx
    have hgErr : |iteratedDeriv i g x - iteratedDeriv i f x| ≤ 2*δ*B := by
      cases i with
      | zero =>
        simp only [iteratedDeriv_zero]
        have hz : |g x-f x| ≤ δ := by
          rw [abs_le]
          have hh := hf01 x hx
          have ha := mul_le_mul_of_nonneg_left hh.2 hδ.le
          have hb := mul_nonneg hδ.le hh.1
          dsimp [g]
          constructor <;> linarith
        exact hz.trans (by nlinarith only [hδ.le,hB,mul_nonneg hδ.le (sub_nonneg.mpr hB)])
      | succ i =>
        unfold g
        rw [iteratedDeriv_const_add (Nat.succ_pos i),iteratedDeriv_const_mul_field,
          show (1-2*δ)*iteratedDeriv (i+1) f x - iteratedDeriv (i+1) f x =
            (-2*δ)*iteratedDeriv (i+1) f x by ring,abs_mul,
          abs_of_nonpos (show -2*δ ≤ 0 by linarith),show -(-2*δ) = 2*δ by ring]
        exact mul_le_mul_of_nonneg_left (hBi _ hi x hx) (by positivity)
    calc
      _ ≤ |iteratedDeriv i p.eval x - iteratedDeriv i g x| +
          |iteratedDeriv i g x - iteratedDeriv i f x| := by
        rw [show iteratedDeriv i p.eval x - iteratedDeriv i f x =
          (iteratedDeriv i p.eval x - iteratedDeriv i g x) +
            (iteratedDeriv i g x - iteratedDeriv i f x) by ring]
        exact abs_add_le _ _
      _ ≤ δ + 2*δ*B := add_le_add ((hp i hi).2 x hx) hgErr
      _ = δ*(1+2*B) := by ring
      _ ≤ _ := hδ₂

/-- The ordered polynomial can use the literal flat step of the biased slack score, to
arbitrary fixed derivative accuracy. -/
theorem movingOrderedWait_exists_slack_polynomial (n : ℕ) {C η a height : ℝ}
    (hC : 0 ≤ C) (hη : 0 < η) :
    let f := fun x : ℝ => Real.smoothTransition (height*x/a^3 - 1)
    ∃ p : ℝ[X], (∀ x ∈ Icc (-C) C, p.eval x ∈ Icc (0 : ℝ) 1) ∧
      ∀ i ≤ n, ∀ x ∈ Icc (-C) C, |iteratedDeriv i p.eval x - iteratedDeriv i f x| ≤ η :=
  movingOrderedWait_exists_range_polynomial n hC hη _ (Real.smoothTransition.contDiff.comp (by fun_prop))
    (fun _ _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)

end QG.Scalar.Fields
