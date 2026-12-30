import QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicColourSeparation

/-! Two nested momentum cuts in the gaps between square blocks. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private wickVertexDyadic_blockLength wickVertexDyadic_dyadicStageLength
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicColourSeparation
open private splitting_stagePrice_bound from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

/-- The two retained families start at the even block and its odd
predecessor. Both dyadic radii grow at least as (L^{1/16}) and at
most as (L^{1/4}). -/
theorem rareReturn_closing_colour_choose_blocks :
    ∀ᶠ L : ℝ in atTop, ∃ K₀ K₁ : ℕ, K₀ % 2 = 0 ∧ K₁ % 2 = 1 ∧ K₁ ≤ K₀ ∧
      L^(1/16 : ℝ) ≤ (2 : ℝ)^(K₁*K₁) ∧ (2 : ℝ)^(K₀*K₀) ≤ L^(1/4 : ℝ) := by
  have hGrow : Tendsto (fun L : ℝ => L^(1/4 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hGrow.eventually_ge_atTop ((2 : ℝ)^64)] with L hL hLarge
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near
    (show 1 ≤ L^(1/4 : ℝ) from Real.one_le_rpow hL (by norm_num))
    (by norm_num : (1 : ℝ) < 2)
  have hn₆₄ : 64 ≤ n := by
    by_contra! h
    exact (hn'.trans_le (pow_le_pow_right₀ (by norm_num) (show n+1 ≤ 64 by omega))).not_ge hLarge
  let k := Nat.sqrt n
  let K₀ := k - k % 2
  let K₁ := K₀ - 1
  have hk : 8 ≤ k := Nat.le_sqrt'.mpr (by simpa using hn₆₄)
  have hEven : K₀ % 2 = 0 := by dsimp only [K₀]; omega
  have hOdd : K₁ % 2 = 1 := by dsimp only [K₀,K₁] at *; omega
  have hK₁ : k+1 ≤ 2*K₁ := by dsimp only [K₀,K₁] at *; omega
  have hK₀ : K₀ ≤ k := Nat.sub_le _ _
  have hUpper : K₀*K₀ ≤ n :=
    (Nat.mul_le_mul hK₀ hK₀).trans (by simpa only [pow_two] using Nat.sqrt_le' n)
  have hLower : n+1 ≤ (K₁*K₁)*4 := by
    calc
      n+1 ≤ (k+1)*(k+1) := by
        simpa only [k, pow_two, Nat.succ_eq_add_one] using Nat.succ_le_of_lt (Nat.lt_succ_sqrt' n)
      _ ≤ (2*K₁)*(2*K₁) := Nat.mul_le_mul hK₁ hK₁
      _ = _ := by ring
  refine ⟨K₀,K₁,hEven,hOdd,Nat.sub_le _ _, ?_, (pow_le_pow_right₀ (by norm_num) hUpper).trans hn⟩
  have hPow : (L^(1/16 : ℝ))^4 = L^(1/4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ L)]
    norm_num
  have h : (L^(1/16 : ℝ))^4 ≤ ((2 : ℝ)^(K₁*K₁))^4 := by
    rw [hPow, ← pow_mul]
    exact hn'.le.trans (pow_le_pow_right₀ (by norm_num) hLower)
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h

/-- The strict upper momentum band at the first retained radius
contains every omitted annulus of the same colour. Every retained
annulus lies in its complement, including the shared endpoint. -/
theorem rareReturn_closing_colour_radial_gap {c : Constants} {N : ℕ}
    (w : SplittingWindows N c) (hd : 25 ≤ w.d) (i : Fin 2) (K : ℕ)
    (hParity : K % 2 = i.val) :
    let h := 6/(2 : ℝ)^(K*K)
    let band := {k : Space3 | ‖k‖ ∈ Ioi h}
    let ann n := {k : Space3 | ‖k‖ ∈
      Icc (1/(24*(2 : ℝ)^(w.d+n)*wickVertexDyadicStageLength (w.J n))) (6/(2 : ℝ)^(w.d+n))}
    (∀ n, Nat.sqrt (w.d+n) % 2 = i.val → Nat.sqrt (w.d+n) < K → ann n ⊆ band) ∧
    (∀ n, Nat.sqrt (w.d+n) % 2 = i.val → K ≤ Nat.sqrt (w.d+n) → Disjoint (ann n) band) := by
  intro h band ann
  refine ⟨?_, ?_⟩
  · intro n hi hK k hk
    let u := w.d+n
    let m := Nat.sqrt u
    have hm : 5 ≤ m := Nat.le_sqrt'.mpr (hd.trans (Nat.le_add_right w.d n))
    have hLen := wickVertexDyadic_dyadicStageLength u (w.stage n).1 (w.stage n).2
    have hu : u < (m+1)^2 := Nat.lt_succ_sqrt' u
    have hmK : m+2 ≤ K := by
      change m % 2 = i.val at hi
      change m < K at hK
      omega
    have hNext : (m+2)^2 ≤ K*K := by
      simpa only [pow_two] using Nat.pow_le_pow_left hmK 2
    have hRadius : u+(2*m+4) ≤ K*K := by
      have he : (m+1)^2+(2*m+3) = (m+2)^2 := by ring
      omega
    have huR : (u : ℝ) < ((m : ℝ)+1)^2 := by exact_mod_cast hu
    have hScale : 144*wickVertexDyadicStageLength (w.J n)*(2 : ℝ)^u < (2 : ℝ)^(K*K) := by
      calc
        _ ≤ (144*(4+((m : ℝ)+1)^2)) * (2 : ℝ)^u :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < (2 : ℝ)^u * (2 : ℝ)^(2*m+4) := by
          rw [mul_comm ((2 : ℝ)^u)]
          exact mul_lt_mul_of_pos_right (wickVertexDyadic_blockLength m hm) (by positivity)
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hRadius
    have hℓ : 0 < wickVertexDyadicStageLength (w.J n) := zero_lt_one.trans_le
      (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage n).1 (w.stage n).2).1
    have hGap : h < 1/(24*(2 : ℝ)^u*wickVertexDyadicStageLength (w.J n)) := by
      dsimp only [h]
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [hScale]
    exact hGap.trans_le hk.1
  · intro n _ hK
    rw [Set.disjoint_left]
    intro k hk hk'
    have hK' : K*K ≤ w.d+n := by simpa only [pow_two] using Nat.le_sqrt'.mp hK
    have hUp : 6/(2 : ℝ)^(w.d+n) ≤ h :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) hK')
    exact (hk.2.trans hUp).not_gt hk'

/-- The original installed cap bounds the shell prices uniformly in
both colours and in the choice of the first retained block. -/
theorem rareReturn_closing_colour_uniform_price {c : Constants} {N : ℕ}
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊) :
    ∃ B > (0 : ℝ), ∀ n, wickVertexDyadicStageLength (w.J n)^122 *
      Real.sqrt ((w.cap n : ℝ)+1)/(2 : ℝ)^(w.d+n) ≤ B := by
  obtain ⟨B,hB,hPrice⟩ := splitting_stagePrice_bound 122
  refine ⟨B,hB,fun n => ?_⟩
  let r := (2 : ℝ)^(w.d+n)
  have hr : 2 ≤ r := by
    simpa only [r,pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : 1 ≤ w.d+n)
  have hLen : 1 ≤ wickVertexDyadicStageLength (w.J n) :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage n).1 (w.stage n).2).1
  have hc := Nat.cast_le (α := ℝ).mpr (hcap n)
  push_cast at hc
  have hc' : (w.cap n : ℝ) ≤ 2*r^2*(w.J n)^(-1/8 : ℝ) := by
    refine hc.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le
      (mul_nonneg (sq_nonneg r) (Real.rpow_nonneg (by linarith [(w.stage n).1]) _))) (by norm_num)
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left
    (wickVertexDyadic_capStageBound hr (w.stage n).1 (w.stage n).2 hc')
    (pow_nonneg (zero_le_one.trans hLen) _)).trans (hPrice _ (w.stage n).1)

end QG.Scalar.Fields
