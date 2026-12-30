import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayShortCount

/-! Count tails for a bounded Stone flight obtained by subdivision. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false

/-- One enlargement factor controls the number tail for all flight times
in the prescribed interval and all starting count cutoffs. -/
theorem newton_ray_count_flight (c : Constants) {G : Spectrum completedHilbert}
    {U : ℝ → Unitary completedHilbert completedHilbert} (hU : Stone G U)
    {C T : ℝ} (hC : 0 ≤ C) (hT : 0 < T) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ,
      (∀ n ≥ N, ∀ v : completedHilbert.E, finiteCount (base c) n v →
        ∃ w, Graph G.operator v w ∧ finiteCount (base c) (n+1) w ∧
          ‖w‖ ≤ C * ((n : ℝ) + 1) * ‖v‖) →
      ∀ {t : ℝ}, |t| ≤ T → ∀ {u : completedHilbert.E}, finiteCount (base c) N u →
        let A : Spectrum completedHilbert := (base c).F.number
        ‖U t u - A.P (Iic ((K*N : ℕ) : ℝ)) (U t u)‖ ≤
          (K : ℝ) * (1/2 : ℝ)^N * ‖u‖ := by
  let M : ℕ := ⌈8*T*C + 1⌉₊
  have hM : 1 ≤ M := by
    have h : (1 : ℝ) ≤ (M : ℝ) :=
      (le_add_of_nonneg_left (show 0 ≤ 8*T*C by positivity)).trans (Nat.le_ceil _)
    exact_mod_cast h
  have hMPos : (0 : ℝ) < M := by exact_mod_cast (Nat.succ_le_iff.mp hM)
  have hLarge : 8*T*C ≤ (M : ℝ) :=
    (le_add_of_nonneg_right zero_le_one).trans (Nat.le_ceil _)
  refine ⟨2^M, Nat.one_le_two_pow, ?_⟩
  intro N hstep t ht u hu A
  let s := t / (M : ℝ)
  have hs : |s| * C ≤ 1/8 := by
    dsimp only [s]
    rw [abs_div, abs_of_pos hMPos, div_mul_eq_mul_div]
    apply (div_le_iff₀ hMPos).mpr
    exact (mul_le_mul_of_nonneg_right ht hC).trans (by nlinarith only [hLarge])
  have hAdd (a b : ℝ) (w : completedHilbert.E) : U a (U b w) = U (a+b) w := by
    simp_rw [hU.1]
    change G.bounded (wave a) (G.bounded (wave b) w) = G.bounded (wave (a+b)) w
    rw [boundedMul _ (waveBB a) (waveBB b), waveAdd]
  have hZero (w : completedHilbert.E) : U 0 w = w := by
    rw [hU.1]
    change G.bounded (wave 0) w = w
    rw [waveZero, boundedOne]
  let n (k : ℕ) := 2^k * N
  let B (k : ℕ) := Iic (n k : ℝ)
  let P (k : ℕ) := A.P (B k)
  let Q (k : ℕ) := A.P (B k)ᶜ
  let v (k : ℕ) := U ((k : ℝ)*s) u
  let ε := (1/2 : ℝ)^N * ‖u‖
  have hB (k : ℕ) : MeasurableSet (B k) := measurableSet_Iic
  have hTail (k : ℕ) (w : completedHilbert.E) : w - P k w = Q k w := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (outer_projection_compl A (hB k) w).symm
  have hNext (k : ℕ) : v (k+1) = U s (v k) := by
    change U (((k+1 : ℕ) : ℝ)*s) u = U s (U ((k : ℝ)*s) u)
    rw [hAdd, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm s]
  have hShort (k : ℕ) : ‖Q (k+1) (U s (P k (v k)))‖ ≤ ε := by
    have hGrade : N ≤ n k := by
      simpa only [n, one_mul] using Nat.mul_le_mul_right N (Nat.one_le_two_pow (n := k))
    have hCut : finiteCount (base c) (n k) (P k (v k)) := by
      change P k (P k (v k)) = P k (v k)
      have hId := A.inter (B k) (B k) (hB k) (hB k)
      rw [inter_self] at hId
      exact (DFunLike.congr_fun hId (v k)).symm
    have hDouble : n (k+1) = 2 * n k := by
      dsimp only [n]
      rw [pow_succ', mul_assoc]
    have h := newton_ray_short_count c hU hC (n k)
      (fun m hm => hstep m (hGrade.trans hm)) hs hCut
    calc
      _ = ‖U s (P k (v k)) - P (k+1) (U s (P k (v k)))‖ := by rw [hTail]
      _ ≤ (1/2 : ℝ)^(n k) * ‖P k (v k)‖ := by simpa only [P, B, hDouble] using h
      _ ≤ ε := mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hGrade)
        (((fromSpectral A).toEvents.contract (hB k) (v k)).trans_eq ((U ((k : ℝ)*s)).norm_map u))
        (norm_nonneg _) (by positivity)
  have hError (k : ℕ) : ‖Q k (v k)‖ ≤ (k : ℝ)*ε := by
    induction k with
    | zero =>
      have hv₀ : v 0 = u := by simp only [v, Nat.cast_zero, zero_mul, hZero]
      have hP₀ : P 0 u = u := by
        simpa only [P, B, n, pow_zero, one_mul] using (show A.P (Iic (N : ℝ)) u = u from hu)
      rw [← hTail, hv₀, hP₀, sub_self, norm_zero, Nat.cast_zero, zero_mul]
    | succ k ih =>
      let w := v k - P k (v k)
      have hSplit : Q (k+1) (v (k+1)) =
          Q (k+1) (U s w) + Q (k+1) (U s (P k (v k))) := by
        rw [hNext, ← map_add, ← map_add, show w + P k (v k) = v k from sub_add_cancel _ _]
      have hContract : ‖Q (k+1) (U s w)‖ ≤ ‖Q k (v k)‖ := calc
        _ ≤ ‖U s w‖ := (fromSpectral A).toEvents.contract (hB (k+1)).compl _
        _ = ‖Q k (v k)‖ := by rw [(U s).norm_map]; exact congrArg norm (hTail k (v k))
      rw [hSplit]
      calc
        _ ≤ ‖Q k (v k)‖ + ε := (norm_add_le _ _).trans (add_le_add hContract (hShort k))
        _ ≤ (k : ℝ)*ε + ε := add_le_add ih le_rfl
        _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hFinal : v M = U t u := by
    dsimp only [v, s]
    rw [mul_div_cancel₀ t hMPos.ne']
  have hSteps : (M : ℝ) ≤ ((2^M : ℕ) : ℝ) := by exact_mod_cast M.lt_two_pow_self.le
  rw [← hFinal]
  change ‖v M - P M (v M)‖ ≤ ((2^M : ℕ) : ℝ) * (1/2 : ℝ)^N * ‖u‖
  rw [hTail, mul_assoc]
  exact (hError M).trans (mul_le_mul_of_nonneg_right hSteps (by positivity))

end QG.Scalar.Laboratory
