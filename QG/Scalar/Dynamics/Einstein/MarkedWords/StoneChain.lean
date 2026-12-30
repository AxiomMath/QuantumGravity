import QG.Scalar.Scattering.DatedPackets.DatedColourTaylor

/-! Norm-controlled Taylor approximation on a finite Stone graph chain. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Spectral QG.Scalar.Scattering
open scoped BigOperators

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

private theorem stoneChain_exp_two_lt : Real.exp 2 < 8 := by
  have h := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) le_rfl (n := 4) (by decide)
  have hOne : Real.exp 1 ≤ 11/4 := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    linarith only [h]
  calc
    Real.exp 2 = (Real.exp 1)^2 := by rw [pow_two, ← Real.exp_add]; norm_num
    _ ≤ (11/4 : ℝ)^2 := pow_le_pow_left₀ (Real.exp_nonneg _) hOne 2
    _ < 8 := by norm_num

/-- A finite graph chain in nested subspaces gives a capped approximation
to the Stone orbit with exponentially small error. -/
theorem stone_chain_cap {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (hs : Stone G U) (P : ℕ → Submodule ℂ H.E) (hP : Monotone P)
    {n : ℕ} (hn : 0 < n) {t B : ℝ} (hB : 0 ≤ B) (hSize : 8*|t| * B ≤ (n : ℝ))
    (hStep : ∀ k < n, ∀ v ∈ P k, ∃ y,
      Graph G.operator v y ∧ y ∈ P (k+1) ∧ ‖y‖ ≤ B*‖v‖)
    {v : H.E} (hv : v ∈ P 0) :
    ∃ u ∈ P n, ‖u‖ ≤ ‖v‖ ∧ ‖U t v-u‖ ≤ 2*Real.exp (-(n : ℝ))*‖v‖ := by
  have hNext (k : ℕ) (x : P k) :
      ∃ y : P (k+1), (k < n → Graph G.operator (x : H.E) (y : H.E)) ∧
        ‖(y : H.E)‖ ≤ B * ‖(x : H.E)‖ := by
    by_cases hk : k < n
    · obtain ⟨y, hy, hY, hYn⟩ := hStep k hk x x.property
      exact ⟨⟨y, hY⟩, fun _ => hy, hYn⟩
    · refine ⟨0, fun h => (hk h).elim, ?_⟩
      simpa only [Submodule.coe_zero, norm_zero] using mul_nonneg hB (norm_nonneg (x : H.E))
  choose next hNextGraph hNextNorm using hNext
  let chain : (k : ℕ) → P k := Nat.rec ⟨v,hv⟩ next
  let w (k : ℕ) : H.E := (chain k).val
  have hGraph (k : ℕ) (hk : k < n) : Graph G.operator (w k) (w (k+1)) :=
    hNextGraph k (chain k) hk
  have hNorm (k : ℕ) : ‖w k‖ ≤ B^k * ‖v‖ := by
    induction k with
    | zero => exact (one_mul ‖v‖).symm.le
    | succ k ih =>
      calc
        _ ≤ B * ‖w k‖ := hNextNorm k (chain k)
        _ ≤ B * (B^k * ‖v‖) := mul_le_mul_of_nonneg_left ih hB
        _ = _ := by rw [pow_succ]; ring
  let u₀ := ∑ k ∈ Finset.range n, (((t : ℂ)*Complex.I)^k / (k.factorial : ℂ)) • w k
  have hu₀ : u₀ ∈ P n := by
    refine (P n).sum_mem fun k hk => (P n).smul_mem _ ?_
    exact hP (Finset.mem_range.mp hk).le (chain k).property
  have hDegree : n-1+1 = n := by omega
  have hTaylor := datedColour_taylor hs t w (n-1) (fun k hk => hGraph k (by omega))
  rw [hDegree] at hTaylor
  change ‖U t v-u₀‖ ≤ _ at hTaylor
  have hFactorial : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hSmall : |t| * B ≤ (n : ℝ)/8 := by linarith only [hSize]
  have hInverse : (1/8 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) stoneChain_exp_two_lt.le
  have hRate : (|t| * B)^n / (n.factorial : ℝ) ≤ Real.exp (-(n : ℝ)) := calc
    _ ≤ ((n : ℝ)/8)^n / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hB) hSmall _)
        hFactorial.le
    _ = (1/8 : ℝ)^n * ((n : ℝ)^n / (n.factorial : ℝ)) := by
      rw [div_pow, one_div, inv_pow]
      ring
    _ ≤ (1/8 : ℝ)^n * Real.exp (n : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) n) (by positivity)
    _ ≤ Real.exp (-2)^n * Real.exp (n : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hInverse _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hApprox : ‖U t v-u₀‖ ≤ Real.exp (-(n : ℝ)) * ‖v‖ := calc
    _ ≤ |t|^n * ‖w n‖ / (n.factorial : ℝ) := hTaylor
    _ ≤ |t|^n * (B^n * ‖v‖) / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hNorm n) (by positivity)) hFactorial.le
    _ = ((|t| * B)^n / (n.factorial : ℝ)) * ‖v‖ := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hRate (norm_nonneg _)
  by_cases hc : ‖u₀‖ ≤ ‖v‖
  · refine ⟨u₀, hu₀, hc, hApprox.trans ?_⟩
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · have huPos := (norm_nonneg v).trans_lt (lt_of_not_ge hc)
    let r := ‖v‖ / ‖u₀‖
    have hr : 0 ≤ r := div_nonneg (norm_nonneg _) huPos.le
    have hr₁ : r ≤ 1 := (div_le_one huPos).mpr (lt_of_not_ge hc).le
    have hrNorm : r * ‖u₀‖ = ‖v‖ := div_mul_cancel₀ _ huPos.ne'
    let u := (r : ℂ) • u₀
    have huNorm : ‖u‖ = ‖v‖ := by
      rw [show u = (r : ℂ) • u₀ from rfl, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr, hrNorm]
    have hRescale : ‖u₀-u‖ ≤ ‖U t v-u₀‖ := calc
      _ = ‖((1 : ℂ) - (r : ℂ)) • u₀‖ := by rw [sub_smul, one_smul]
      _ = (1-r) * ‖u₀‖ := by
        rw [norm_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hr₁)]
      _ = ‖u₀‖ - ‖U t v‖ := by rw [sub_mul, one_mul, hrNorm, (U t).norm_map]
      _ ≤ ‖u₀-U t v‖ := norm_sub_norm_le _ _
      _ = _ := norm_sub_rev _ _
    refine ⟨u, (P n).smul_mem _ hu₀, huNorm.le, ?_⟩
    calc
      _ ≤ ‖U t v-u₀‖ + ‖u₀-u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Real.exp (-(n : ℝ)) * ‖v‖ + Real.exp (-(n : ℝ)) * ‖v‖ :=
        add_le_add hApprox (hRescale.trans hApprox)
      _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
