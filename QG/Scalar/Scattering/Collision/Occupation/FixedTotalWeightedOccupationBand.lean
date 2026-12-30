import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeights

/-! A finite-band generator with a linear bound on each incoming occupation
acts between strictly decreasing exponential occupation weights. -/

noncomputable section
open Filter Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {P : Four} {hP : P ∈ futureCone}
local notation "Fibre" => FixedTotalOccupationSum P hP

theorem norm_fixedTotalWeightCut_apply_le_of_support (β : ℝ) (hβ : 0 ≤ β)
    (N k : ℕ) (u : Fibre) (hu : ∀ m > k, u m = 0) :
    ‖fixedTotalWeightCut β hβ N u‖ ≤ Real.exp (β*k) * ‖u‖ := by
  have heq : fixedTotalWeightCut β hβ N u = fixedTotalWeightCut β hβ (min N k) u := by
    ext m
    simp only [fixedTotalWeightCut_apply, le_min_iff]
    by_cases hm : m ≤ k
    · simp only [hm, and_true]
    · rw [hu m (lt_of_not_ge hm)]
      simp only [hm, and_false, smul_zero, ite_self]
  rw [heq]
  apply (norm_fixedTotalWeightCut_apply_le _ _ _ _).trans
  exact mul_le_mul_of_nonneg_right
    (Real.exp_monotone (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right N k) hβ))
    (norm_nonneg _)

private theorem fixedTotalWeightDecode_single (α : ℝ) (hα : 0 ≤ α) (u : Fibre) (n : ℕ) :
    fixedTotalWeightDecode α hα (lp.single 2 n (u n) : Fibre) =
      (Real.exp (-α*n) : ℂ) • (lp.single 2 n (u n) : Fibre) := by
  ext m
  rw [fixedTotalWeightDecode_apply]
  change (Real.exp (-α*m) : ℂ) • (lp.single 2 n (u n) : Fibre) m =
    (Real.exp (-α*n) : ℂ) • (lp.single 2 n (u n) : Fibre) m
  rcases eq_or_ne m n with rfl | hmn
  · rfl
  · rw [lp.single_apply_ne _ _ _ hmn, smul_zero, smul_zero]

/-- Bound a compression between exponential weights by its bounds on each
incoming occupation and a one-sided limit on how far that occupation can rise.
The output weight can be cut at any count. -/
theorem norm_fixedTotal_weighted_band (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (d N : ℕ) (T : Fibre →L[ℂ] Fibre) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (haSum : Summable (fun n : ℕ => Real.exp ((β-α)*n) * a n))
    (hbound : ∀ n (u : Fibre), ‖T (lp.single 2 n (u n))‖ ≤ a n * ‖u n‖)
    (hprop : ∀ n (u : Fibre) m, n+d < m → T (lp.single 2 n (u n)) m = 0) :
    ‖(fixedTotalWeightCut β hβ N).comp (T.comp (fixedTotalWeightDecode α hα))‖ ≤
      Real.exp (β*d) * ∑' n : ℕ, Real.exp ((β-α)*n) * a n := by
  let S := (fixedTotalWeightCut β hβ N).comp (T.comp (fixedTotalWeightDecode α hα))
  let R := Real.exp (β*d)
  let b (n : ℕ) := Real.exp ((β-α)*n) * a n
  have hb (n : ℕ) : 0 ≤ b n := mul_nonneg (Real.exp_nonneg _) (ha n)
  change ‖S‖ ≤ R * ∑' n, b n
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.exp_nonneg _) (tsum_nonneg hb))
  intro u
  have hspec (n : ℕ) : ‖S (lp.single 2 n (u n))‖ ≤ (R * ‖u‖) * b n := by
    change ‖fixedTotalWeightCut β hβ N
      (T (fixedTotalWeightDecode α hα (lp.single 2 n (u n))))‖ ≤ _
    rw [fixedTotalWeightDecode_single, map_smul, map_smul, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-α*n) * (Real.exp (β*((n+d : ℕ) : ℝ)) * ‖T (lp.single 2 n (u n))‖) :=
        mul_le_mul_of_nonneg_left
          (norm_fixedTotalWeightCut_apply_le_of_support _ _ _ _ _ fun m hm => hprop n u m hm)
          (Real.exp_nonneg _)
      _ ≤ Real.exp (-α*n) * (Real.exp (β*((n+d : ℕ) : ℝ)) * (a n * ‖u‖)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact (hbound n u).trans (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) u n) (ha n))
      _ = _ := by
        dsimp only [R, b]
        rw [show (β-α) * (n : ℝ) = -α*n + β*n by ring, Real.exp_add, Nat.cast_add,
          mul_add, Real.exp_add]
        ring
  have hsum := S.hasSum (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) u)
  have hdom := haSum.mul_left (R * ‖u‖)
  have hnorm := hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hspec
  rw [← hsum.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hspec hdom).trans_eq ?_)
  rw [tsum_mul_left]
  ring

private theorem summable_exp_gap_mul_count {α β : ℝ} (hgap : β < α) :
    Summable (fun n : ℕ => Real.exp ((β-α)*n) * ((n : ℝ)+1)) := by
  let δ := (α-β) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hs : Summable (fun n : ℕ => Real.exp (-δ*n)) := by
    simp_rw [mul_comm (-δ), Real.exp_nat_mul]
    exact summable_geometric_of_lt_one (Real.exp_nonneg _) (by rw [← Real.exp_zero]; gcongr; linarith)
  refine (hs.mul_left (1 + δ⁻¹)).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
  have hn : (n : ℝ)+1 ≤ (1 + δ⁻¹) * Real.exp (δ*n) := by
    have h₁ : (n : ℝ) ≤ δ⁻¹ * Real.exp (δ*n) := by
      apply (le_inv_mul_iff₀ hδ).mpr
      linarith only [Real.add_one_le_exp (δ*n)]
    have h₂ : 1 ≤ Real.exp (δ*n) := Real.one_le_exp (by positivity)
    rw [add_mul, one_mul]
    simpa only [add_comm (n : ℝ) 1] using add_le_add h₂ h₁
  calc
    _ ≤ Real.exp ((β-α)*n) * ((1 + δ⁻¹) * Real.exp (δ*n)) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      dsimp only [δ]
      ring

/-- A uniform core estimate linear in occupation passes to all occupation
compressions in the weighted operator norm. The constant is independent of
the occupation cutoffs, the generator, and the physical total. -/
theorem exists_fixedTotal_weighted_band_bound {α β : ℝ} (hβ : 0 ≤ β) (hgap : β < α)
    (d : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {P : Four} {hP : P ∈ futureCone} (N : ℕ)
      (T : FixedTotalOccupationSum P hP →L[ℂ] FixedTotalOccupationSum P hP)
      {K : ℝ}, 0 ≤ K →
      (∀ n (u : FixedTotalOccupationSum P hP),
        ‖T (lp.single 2 n (u n))‖ ≤ K * ((n : ℝ)+1) * ‖u n‖) →
      (∀ n (u : FixedTotalOccupationSum P hP) m,
        n+d < m → T (lp.single 2 n (u n)) m = 0) →
      ‖(fixedTotalWeightCut β hβ N).comp (T.comp (fixedTotalWeightDecode α
        (hβ.trans hgap.le)))‖ ≤ C * K := by
  let b (n : ℕ) := Real.exp ((β-α)*n) * ((n : ℝ)+1)
  refine ⟨Real.exp (β*d) * ∑' n, b n, mul_nonneg (Real.exp_nonneg _) (tsum_nonneg (fun _ => by
    dsimp only [b]; positivity)), ?_⟩
  intro P hP N T K hK hbound hprop
  have hs := summable_exp_gap_mul_count hgap
  have hs' : Summable (fun n : ℕ => Real.exp ((β-α)*n) * (K * ((n : ℝ)+1))) := by
    simpa only [mul_left_comm K] using hs.mul_left K
  refine (norm_fixedTotal_weighted_band α β (hβ.trans hgap.le) hβ d N T
    (fun n => K * ((n : ℝ)+1)) (fun _ => by positivity) hs' hbound hprop).trans_eq ?_
  simp_rw [mul_left_comm (Real.exp ((β-α) * (_ : ℕ))) K]
  rw [tsum_mul_left]
  dsimp only [b]
  ring

end QG.Scalar.Scattering
