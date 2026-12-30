import QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOccupationBand
import QG.Scalar.Scattering.UpperClock.Operators.FiniteCountGroup
import QG.Scalar.Scattering.Collision.Occupation.DysonWeights

/-! Exponential occupation propagation for one-step symmetric count
compressions whose norm grows at most linearly in the cutoff. -/

noncomputable section
open Filter NormedSpace Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {P : Four} {hP : P ∈ futureCone}
local notation "H" => fixedTotalOccupationSumHilbert P hP
local notation "Fibre" => FixedTotalOccupationSum P hP
local notation "CountAction" => FiniteCount.Action H

private theorem countPower_mem (A : CountAction)
    (hcut : ∀ N (u : Fibre), A.compression N u ∈ A.core N)
    {n : ℕ} {u : Fibre} (hu : u ∈ A.core n) (N : ℕ) :
    ∀ j, (A.compression N ^ j) u ∈ A.core (n+j) := by
  intro j
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.add_succ]
    by_cases hN : n+j+1 ≤ N
    · exact A.propagate hN ih
    · exact A.mono (Nat.le_of_lt (Nat.lt_of_not_ge hN)) (hcut _ _)

private theorem countPower_norm_le (A : CountAction)
    (hcut : ∀ N (u : Fibre), A.compression N u ∈ A.core N)
    {n : ℕ} {u : Fibre} (hu : u ∈ A.core n) (N : ℕ) :
    ∀ j, ‖(A.compression N ^ j) u‖ ≤
      A.C ^ j * ((n+j+1).factorial : ℝ) / (n+1).factorial * ‖u‖ := by
  intro j
  induction j with
  | zero =>
    simp [one_apply_eq_self, Nat.factorial_ne_zero]
  | succ j ih =>
    let v := (A.compression N ^ j) u
    have hstep : ‖A.compression N v‖ ≤ A.C * ((n+j+2 : ℕ) : ℝ) * ‖v‖ := by
      by_cases hN : n+j+1 ≤ N
      · rw [A.consistent hN (countPower_mem A hcut hu N j)]
        have h := (A.compression (n+j+1)).le_opNorm v
        have hb := A.norm_le (n+j+1)
        rw [show (((n+j+1 : ℕ) : ℝ) + 1) = ((n+j+2 : ℕ) : ℝ) by push_cast; ring] at hb
        exact h.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      · have hn : ((N : ℝ) + 1) ≤ ((n+j+2 : ℕ) : ℝ) := by
          exact_mod_cast (show N+1 ≤ n+j+2 by omega)
        refine ((A.compression N).le_opNorm v).trans ?_
        exact mul_le_mul_of_nonneg_right ((A.norm_le N).trans
          (mul_le_mul_of_nonneg_left hn A.C_pos.le)) (norm_nonneg _)
    rw [pow_succ', mul_apply_eq_comp]
    refine hstep.trans ((mul_le_mul_of_nonneg_left ih (by positivity [A.C_pos])).trans_eq ?_)
    rw [show n+(j+1)+1 = (n+j+1)+1 by omega, Nat.factorial_succ (n+j+1), Nat.cast_mul, pow_succ]
    rw [show n+j+1+1 = n+j+2 by omega]
    ring

private def countTermOperator (A : CountAction) (N j : ℕ) (s : ℝ) : Fibre →L[ℂ] Fibre :=
  (((s : ℂ) * Complex.I)^j / (j.factorial : ℂ)) • (A.compression N ^ j)

private theorem evolve_hasSum_countTermOperator (A : CountAction) (N : ℕ) (s : ℝ) (u : Fibre) :
    HasSum (fun j => countTermOperator A N j s u) (A.evolve N s u) := by
  let ev : Op H →L[ℂ] Fibre := ContinuousLinearMap.apply ℂ Fibre u
  have hs : s • (Complex.I • A.compression N) = ((s : ℂ) * Complex.I) • A.compression N := by
    calc
      _ = (s : ℂ) • (Complex.I • A.compression N) := (Complex.coe_smul s _).symm
      _ = _ := smul_smul _ _ _
  have he := ev.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) (s • (Complex.I • A.compression N)))
  have hterm (j : ℕ) :
      ev ((j.factorial : ℂ)⁻¹ • (s • Complex.I • A.compression N)^j) =
        countTermOperator A N j s u := by
    simp only [ev, ContinuousLinearMap.apply_apply, hs, smul_pow, smul_smul,
      countTermOperator, div_eq_mul_inv]
    rw [mul_comm ((j.factorial : ℂ)⁻¹)]
  simp_rw [hterm] at he
  exact he

private theorem countTerm_norm_le (A : CountAction)
    (hcut : ∀ N (u : Fibre), A.compression N u ∈ A.core N)
    {n : ℕ} {u : Fibre} (hu : u ∈ A.core n) (N j : ℕ) (s : ℝ) :
    ‖countTermOperator A N j s u‖ ≤ (|s| * A.C)^j * ((n+1+j).choose j : ℝ) * ‖u‖ := by
  have hchoose : ((n+1+j).choose j : ℝ) * (j.factorial : ℝ) * (n+1).factorial =
      ((n+1+j).factorial : ℝ) := by
    exact_mod_cast (show (n+1+j).choose j * j.factorial * (n+1).factorial = (n+1+j).factorial by
      rw [Nat.mul_right_comm, Nat.add_choose_mul_factorial_mul_factorial])
  rw [countTermOperator, smul_apply, norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (countPower_norm_le A hcut hu N j) (by positivity)).trans_eq ?_
  rw [show n+j+1 = n+1+j by omega, ← hchoose, mul_pow]
  field_simp [show (j.factorial : ℝ) ≠ 0 by positivity,
    show ((n+1).factorial : ℝ) ≠ 0 by positivity]

/-- For fixed positive loss of exponential weight, the whole finite-count
propagator is uniformly bounded as long as time times the linear
generator bound is sufficiently small. No cutoff enters the constants. -/
theorem exists_norm_fixedTotal_weighted_count_evolve {α β : ℝ} (hβ : 0 ≤ β) (hgap : β < α) :
    ∃ η > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ {P : Four} {hP : P ∈ futureCone}
      (A : FiniteCount.Action (fixedTotalOccupationSumHilbert P hP)),
      (∀ n (u : FixedTotalOccupationSum P hP),
        u ∈ A.core n ↔ ∀ m > n, u m = 0) →
      (∀ N (u : FixedTotalOccupationSum P hP), A.compression N u ∈ A.core N) →
      ∀ (N M : ℕ) (s : ℝ), |s| * A.C ≤ η →
        ‖(fixedTotalWeightCut β hβ M).comp ((A.evolve N s).comp
          (fixedTotalWeightDecode α (hβ.trans hgap.le)))‖ ≤ B := by
  let ε := Real.exp ((α-β)/2) - 1
  have hε : 0 < ε := by
    dsimp only [ε]
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  let r := Real.exp ((β-α)/2)
  have hr : r < 1 := by
    dsimp only [r]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one (Real.exp_nonneg _) hr
  have hr_eq (n : ℕ) : Real.exp ((β-α)*n) * (1+ε)^n = r^n := by
    rw [show 1+ε = Real.exp ((α-β)/2) by dsimp only [ε]; ring,
      ← Real.exp_nat_mul, ← Real.exp_add]
    dsimp only [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  let D := (1+ε) * ∑' n, r^n
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let F := (1+ε⁻¹) * Real.exp β
  have hF : 0 < F := by dsimp only [F]; positivity
  let η := (1/2) / F
  refine ⟨η, by dsimp only [η]; positivity, D * 2, by positivity, ?_⟩
  intro P hP A hcore hcut N M s hs
  let W := fixedTotalWeightCut (P := P) (hP := hP) β hβ M
  let J := fixedTotalWeightDecode (P := P) (hP := hP) α (hβ.trans hgap.le)
  let Q (j : ℕ) := W.comp ((countTermOperator A N j s).comp J)
  have hQ (j : ℕ) : ‖Q j‖ ≤ D * (1/2 : ℝ)^j := by
    let a (n : ℕ) := (|s| * A.C)^j * ((n+1+j).choose j : ℝ)
    let k := (1+ε) * ((|s| * A.C) * (1+ε⁻¹))^j
    have hk : 0 ≤ k := by dsimp only [k]; positivity [A.C_pos]
    have ha (n : ℕ) : 0 ≤ a n := by dsimp only [a]; positivity [A.C_pos]
    have hcomp (n : ℕ) : Real.exp ((β-α)*n) * a n ≤ k * r^n := by
      calc
        _ ≤ Real.exp ((β-α)*n) * ((|s| * A.C)^j * ((1+ε) ^ (n+1) * (1+ε⁻¹)^j)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_left (dyson_binomial_le (n+1) j hε) (by positivity [A.C_pos])
        _ = _ := by
          dsimp only [k]
          rw [← hr_eq, pow_succ]
          simp only [mul_pow]
          ring
    have hsum := (hgeom.mul_left k).of_nonneg_of_le
      (fun n => mul_nonneg (Real.exp_nonneg _) (ha n)) hcomp
    have hbound (n : ℕ) (u : FixedTotalOccupationSum P hP) :
        ‖countTermOperator A N j s (lp.single 2 n (u n))‖ ≤ a n * ‖u n‖ := by
      have hu : (lp.single 2 n (u n) : FixedTotalOccupationSum P hP) ∈ A.core n :=
        (hcore n _).mpr fun m hm => lp.single_apply_ne _ _ _ hm.ne'
      simpa only [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using countTerm_norm_le A hcut hu N j s
    have hprop (n : ℕ) (u : FixedTotalOccupationSum P hP) (m : ℕ) (hm : n+j < m) :
        countTermOperator A N j s (lp.single 2 n (u n)) m = 0 := by
      have hu : (lp.single 2 n (u n) : FixedTotalOccupationSum P hP) ∈ A.core n :=
        (hcore n _).mpr fun i hi => lp.single_apply_ne _ _ _ hi.ne'
      change (((s : ℂ) * Complex.I)^j / (j.factorial : ℂ)) •
        ((A.compression N ^ j) (lp.single 2 n (u n))) m = 0
      rw [(hcore (n+j) _).mp (countPower_mem A hcut hu N j) m hm, smul_zero]
    have hterm := norm_fixedTotal_weighted_band α β (hβ.trans hgap.le) hβ j M
      (countTermOperator A N j s) a ha hsum hbound hprop
    change ‖Q j‖ ≤ _ at hterm
    refine hterm.trans ?_
    calc
      _ ≤ Real.exp (β*j) * (∑' n, k * r^n) := mul_le_mul_of_nonneg_left
        (hsum.tsum_le_tsum hcomp (hgeom.mul_left k)) (Real.exp_nonneg _)
      _ = D * (|s| * A.C*F)^j := by
        rw [mul_comm β (j : ℝ), Real.exp_nat_mul, tsum_mul_left]
        dsimp only [k, D, F]
        simp only [mul_pow]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hD
        apply pow_le_pow_left₀ (by positivity [A.C_pos])
        exact (le_div_iff₀ hF).mp hs
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hsum := W.hasSum (evolve_hasSum_countTermOperator A N s (J u))
  have hterm (j : ℕ) : ‖W (countTermOperator A N j s (J u))‖ ≤ (D * ‖u‖) * (1/2 : ℝ)^j := by
    change ‖Q j u‖ ≤ _
    exact ((Q j).le_opNorm u).trans ((mul_le_mul_of_nonneg_right (hQ j) (norm_nonneg u)).trans_eq
      (by ring))
  have hdom := summable_geometric_two.mul_left (D * ‖u‖)
  have hnorm := hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  change ‖W (A.evolve N s (J u))‖ ≤ D*2*‖u‖
  rw [← hsum.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hterm hdom).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)]
  ring

end QG.Scalar.Scattering
