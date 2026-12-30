import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellReturnEnergy
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryTT

/-! Ordinary-energy caps and finite sums on the exact retained rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open private returnRowPrice returnRow_energy
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellReturnEnergy
open private retained_impulse_test_exists
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryTT
open private tt_retained_support from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTTRetained

private theorem leakage_row_test {c : Constants} {C R₀ : ℝ} (hC : 1 ≤ C)
    {patch : SpinShellObservable (ResponseRetainedRow → Prop)} {i : ResponseRetainedRow}
    {n : ℕ} {k : Shell n} {σ : Spins n} (ht : responseRetainedTest c C R₀ patch i k σ) :
    let d : ℝ := 2^i.2.2
    r i.2.1 ≤ C * max 1 d ∧ d ≤ C^(5/3:ℝ) * (r i.2.1)^(5/3:ℝ) ∧
      (i.1 ≠ 2 → (r i.2.1)^(5/3:ℝ) ≤ C*d) ∧ 1 ≤ C^2*d := by
  intro d
  let R := r i.2.1
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hd : 0 < d := by dsimp [d]; positivity
  have hRpow : R ≤ R^(5/3:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1:ℝ) ≤ 5/3)
  by_cases hi : i.1 = 2
  · simp only [responseRetainedTest, hi, ite_true] at ht
    have hUp : R ≤ C*d^(2/3:ℝ) := ht.2.2.2.1
    have hLo : d^(3/5:ℝ) ≤ C*R := ht.2.2.1
    have hMax : d^(2/3:ℝ) ≤ max 1 d := by
      have hOne : 1 ≤ max 1 d := le_max_left _ _
      calc
        _ ≤ (max 1 d)^(2/3:ℝ) := Real.rpow_le_rpow hd.le (le_max_right _ _) (by norm_num)
        _ ≤ _ := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hOne (by norm_num : (2/3:ℝ) ≤ 1)
    refine ⟨hUp.trans (mul_le_mul_of_nonneg_left hMax hC₀), ?_, fun h => (h hi).elim, ?_⟩
    · calc
        d = (d^(3/5:ℝ))^(5/3:ℝ) := by rw [← Real.rpow_mul hd.le]; norm_num
        _ ≤ (C*R)^(5/3:ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hd.le _) hLo (by norm_num)
        _ = _ := Real.mul_rpow hC₀ hR₀
    · by_cases hd₁ : 1 ≤ d
      · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hd₁
      · have hSmall : d^(2/3:ℝ) ≤ Real.sqrt d := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_ge hd (le_of_not_ge hd₁) (by norm_num)
        have hOne : 1 ≤ C*Real.sqrt d := hR.trans (hUp.trans (mul_le_mul_of_nonneg_left hSmall hC₀))
        have hSq := pow_le_pow_left₀ (zero_le_one : (0:ℝ) ≤ 1) hOne 2
        simpa only [one_pow, mul_pow, Real.sq_sqrt hd.le] using hSq
  · simp only [responseRetainedTest, hi, ite_false] at ht
    have hUp : R^(5/3:ℝ) ≤ C*d := ht.2.2.1
    have hLo : d ≤ C * R^(5/3:ℝ) := by
      have h := (div_le_iff₀ (zero_lt_one.trans_le hC)).mp ht.2.1
      rwa [mul_comm] at h
    have hCPow : C ≤ C^(5/3:ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hC (by norm_num : (1:ℝ) ≤ 5/3)
    refine ⟨hRpow.trans (hUp.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hC₀)),
      hLo.trans (mul_le_mul_of_nonneg_right hCPow (Real.rpow_nonneg hR₀ _)),
      fun _ => hUp, ?_⟩
    have hDom := hR.trans (hRpow.trans hUp)
    calc
      1 ≤ C*d := hDom
      _ ≤ C^2*d := by
        exact mul_le_mul_of_nonneg_right
          (by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hC hC₀) hd.le

/-- The clock price and ordinary dyad bound one another at their indicated
orders, and the dyad gives a closed physical energy cap on the row. -/
theorem sharp_shift_rows_price (c : Constants) {C R₀ : ℝ}
    (hC : 1 ≤ C) (hR : Real.exp 1 ≤ R₀) :
    ∃ D ≥ (1:ℝ), ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (top : ℝ)
      (order : ResponseRetainedRow ≃ ℕ) (v : completedHilbert.E) (i : ResponseRetainedRow),
      let col := responseRetainedVector (x := base c) completedSectors C R₀ patch top order
      let d : ℝ := 2^i.2.2
      col v i ≠ 0 → r i.2.1 ≤ C * max 1 d ∧ d ≤ D * (r i.2.1)^(5/3:ℝ) ∧
        (i.1 ≠ 2 → (r i.2.1)^(5/3:ℝ) ≤ C*d) ∧
        (base c).F.energy.P (Iic (D*d)) (col v i) = col v i := by
  let D := max 1 (max (C^(5/3:ℝ)) (c.mass * returnRowPrice C))
  have hMass : 0 ≤ c.mass := Real.sqrt_nonneg _
  have hFock : (base c).F = completedSectors.fock c.hbar := rfl
  refine ⟨D, le_max_left _ _, ?_⟩
  intro patch top order v i col d hcol
  obtain ⟨n, k, σ, ht⟩ :=
    retained_impulse_test_exists (x := base c) completedSectors C R₀ patch top order v i hcol
  obtain ⟨hRadius, hDyad, hOld, _⟩ := leakage_row_test hC ht
  have hRD : C^(5/3:ℝ) ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDD : c.mass * returnRowPrice C ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hr₀ : 0 ≤ r i.2.1 := by unfold r; positivity
  refine ⟨hRadius, hDyad.trans (mul_le_mul_of_nonneg_right hRD (Real.rpow_nonneg hr₀ _)),
    hOld, ?_⟩
  apply (shell_impulse_mask_fixed (x := base c) completedSectors hFock
    ((base c).F.energy.P (Iic (D*d))) (fun _ k => c.mass * Body.energy c k ∈ Iic (D*d))
    (col v i) (shell_impulse_total_mask measurableSet_Iic _)).mpr
  intro m
  filter_upwards [tt_retained_support (x := base c) completedSectors hFock
      C R₀ patch top order v i m] with l hl
  intro τ hτ
  have he := (returnRow_energy hC hR (hl τ hτ)).2
  change c.mass * Body.energy c l ≤ D*d
  calc
    _ ≤ c.mass * (returnRowPrice C*d) := mul_le_mul_of_nonneg_left he hMass
    _ = (c.mass * returnRowPrice C)*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hDD (by dsimp [d]; positivity)

/-- A cap on the retained radius leaves only finitely many nonzero rows,
including at dyads below one. -/
theorem sharp_shift_rows_finite (c : Constants) {C R₀ : ℝ}
    (hC : 1 ≤ C) (hR : Real.exp 1 ≤ R₀)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (top : ℝ)
    (order : ResponseRetainedRow ≃ ℕ) (v : completedHilbert.E) (A : ℝ) :
    let col := responseRetainedVector (x := base c) completedSectors C R₀ patch top order
    (∀ i, col v i ≠ 0 → r i.2.1 ≤ A) → {i | col v i ≠ 0}.Finite := by
  intro col hA
  obtain ⟨D, hD, hPrice⟩ := sharp_shift_rows_price c hC hR
  have hTwo : (1:ℝ) < 2 := by norm_num
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt A hTwo
  obtain ⟨U, hU⟩ := pow_unbounded_of_one_lt (D * (max 1 A)^(5/3:ℝ)) hTwo
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (C^2) hTwo
  have hFinite := (Set.toFinite (univ : Set (Fin 3))).prod
    ((finite_Iic J).prod (finite_Icc (-(L:ℤ)) (U:ℤ)))
  refine hFinite.subset ?_
  intro i hi
  change col v i ≠ 0 at hi
  have hRi := hA i hi
  have hRBound : i.2.1 ≤ J := by
    by_contra h
    exact (not_lt_of_ge (hRi.trans hJ.le))
      (pow_lt_pow_right₀ hTwo (Nat.lt_of_not_ge h))
  have hr₀ : 0 ≤ r i.2.1 := by unfold r; positivity
  have hdUp : (2:ℝ)^i.2.2 ≤ D * (max 1 A)^(5/3:ℝ) := (hPrice patch top order v i hi).2.1.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr₀ (hRi.trans (le_max_right _ _)) (by norm_num))
      (zero_le_one.trans hD))
  have hUpper : i.2.2 ≤ (U:ℤ) := by
    by_contra hn
    have hlt := zpow_lt_zpow_right₀ hTwo (lt_of_not_ge hn)
    rw [zpow_natCast] at hlt
    exact (not_lt_of_ge (hdUp.trans hU.le)) hlt
  obtain ⟨n, k, σ, ht⟩ :=
    retained_impulse_test_exists (x := base c) completedSectors C R₀ patch top order v i hi
  have hdLo := (leakage_row_test hC ht).2.2.2
  have hLower : -(L:ℤ) ≤ i.2.2 := by
    by_contra hn
    have hlt := zpow_lt_zpow_right₀ hTwo (lt_of_not_ge hn)
    rw [zpow_neg, zpow_natCast] at hlt
    have hLPos : 0 < (2:ℝ)^L := by positivity
    have hSmall : C^2 * ((2:ℝ)^L)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hLPos]
      exact hL
    exact (not_lt_of_ge hdLo)
      ((mul_le_mul_of_nonneg_left hlt.le (sq_nonneg C)).trans_lt hSmall)
  exact ⟨mem_univ _, hRBound, hLower, hUpper⟩

private theorem leakage_row_geometric_sum (J : Finset ResponseRetainedRow)
    (hJ : ∀ i ∈ J, 0 ≤ i.2.2) :
    ∑ i ∈ J, (r i.2.1)⁻¹ * (2:ℝ)^(-i.2.2) ≤ 12 := by
  let code (i : ResponseRetainedRow) : Fin 3 × ℕ × ℕ := (i.1, i.2.1, i.2.2.toNat)
  let P := (Finset.univ : Finset (Fin 3)).product
    ((Finset.range (J.sup (fun i => i.2.1)+1)).product
      (Finset.range (J.sup (fun i => i.2.2.toNat)+1)))
  let geom (i : Fin 3 × ℕ × ℕ) := (2:ℝ)⁻¹ ^ i.2.1 * (2:ℝ)⁻¹ ^ i.2.2
  have hInject : Set.InjOn code (↑J : Set ResponseRetainedRow) := by
    intro i hi j hj hij
    have h₁ := congrArg Prod.fst hij
    have h₂ := congrArg (fun a : Fin 3 × ℕ × ℕ => a.2.1) hij
    have h₃ := congrArg (fun a : Fin 3 × ℕ × ℕ => (a.2.2:ℤ)) hij
    change (i.2.2.toNat:ℤ) = (j.2.2.toNat:ℤ) at h₃
    rw [Int.toNat_of_nonneg (hJ i hi), Int.toNat_of_nonneg (hJ j hj)] at h₃
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  have hSub : J.image code ⊆ P := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun i => i.2.1) hi)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun i => i.2.2.toNat) hi))⟩⟩
  have hGeom (n : ℕ) : ∑ j ∈ Finset.range n, ((2:ℝ)⁻¹)^j ≤ 2 := by
    have h0 : 0 ≤ (2:ℝ)⁻¹ := by norm_num
    have h1 : (2:ℝ)⁻¹ < 1 := by norm_num
    calc
      _ ≤ ∑' j : ℕ, ((2:ℝ)⁻¹)^j :=
        (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun j _ => pow_nonneg h0 j)
      _ = _ := by rw [tsum_geometric_of_lt_one h0 h1]; norm_num
  calc
    _ = ∑ i ∈ J, geom (code i) := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [geom, code]
      have hNat : (2:ℝ)^i.2.2 = (2:ℝ)^i.2.2.toNat := by
        conv_lhs => rw [← Int.toNat_of_nonneg (hJ i hi), zpow_natCast]
      rw [r, ← inv_pow, zpow_neg, hNat, ← inv_pow]
    _ = ∑ i ∈ J.image code, geom i := (Finset.sum_image hInject).symm
    _ ≤ ∑ i ∈ P, geom i := Finset.sum_le_sum_of_subset_of_nonneg hSub (by
      intro i _ _
      dsimp [geom]
      positivity)
    _ ≤ _ := by
      dsimp [P, geom]
      simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      have h := mul_le_mul (hGeom (J.sup (fun i => i.2.1)+1))
        (hGeom (J.sup (fun i => i.2.2.toNat)+1))
        (Finset.sum_nonneg (fun j _ => pow_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹) j))
        (by norm_num : (0:ℝ) ≤ 2)
      linarith

/-- Decay beyond the ordinary dyad `Y` is summable over the two row indices
and all three retained branches. -/
theorem sharp_shift_rows_sum (c : Constants) {C R₀ : ℝ}
    (hC : 1 ≤ C) (hR : Real.exp 1 ≤ R₀) :
    ∃ B ≥ (1:ℝ), ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (top : ℝ)
      (order : ResponseRetainedRow ≃ ℕ) (v : completedHilbert.E) (I : Finset ResponseRetainedRow)
      {Y N : ℝ}, 1 ≤ Y → 0 ≤ N →
      let col := responseRetainedVector (x := base c) completedSectors C R₀ patch top order
      let d (i : ResponseRetainedRow) : ℝ := 2^i.2.2
      (∀ i ∈ I, col v i ≠ 0 → Y ≤ d i) →
      ∑ i ∈ I, (d i)^(-(N+2))*‖col v i‖ ≤ B*Y^(-N)*‖v‖ := by
  obtain ⟨D, hD, hPrice⟩ := sharp_shift_rows_price c hC hR
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨12*C, one_le_mul_of_one_le_of_one_le (by norm_num) hC, ?_⟩
  intro patch top order v I Y N hY hN col d hYd
  let J := I.filter (fun i => col v i ≠ 0)
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hDyad (i : ResponseRetainedRow) (hi : i ∈ J) : Y ≤ d i :=
    hYd i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have hJ (i : ResponseRetainedRow) (hi : i ∈ J) : 0 ≤ i.2.2 :=
    (one_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (hY.trans (hDyad i hi))
  have hContract (i : ResponseRetainedRow) : ‖col v i‖ ≤ ‖v‖ :=
    (responseRetainedObservable c C R₀ patch).contract completedSectors
      (responseRetainedEvent_measurable top order i) v
  have hBound (i : ResponseRetainedRow) (hi : i ∈ J) :
      (d i)^(-(N+2))*‖col v i‖ ≤ (C*Y^(-N)*‖v‖) * ((r i.2.1)⁻¹ * (2:ℝ)^(-i.2.2)) := by
    have hd₁ := hY.trans (hDyad i hi)
    have hd₀ := zero_lt_one.trans_le hd₁
    have hr₀ : 0 < r i.2.1 := by unfold r; positivity
    have hRadius : r i.2.1 ≤ C*d i := by
      have h : r i.2.1 ≤ C * max 1 (d i) :=
        (hPrice patch top order v i (Finset.mem_filter.mp hi).2).1
      rwa [max_eq_right hd₁] at h
    have hInv : (d i)⁻¹ ≤ C*(r i.2.1)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hd₀ hr₀, one_mul]
      exact hRadius
    have hDecay := Real.rpow_le_rpow_of_nonpos hY₀ (hDyad i hi) (neg_nonpos.mpr hN)
    calc
      _ = (d i)^(-N) * (d i)⁻¹ * (d i)⁻¹ * ‖col v i‖ := by
        rw [neg_add, Real.rpow_add hd₀, Real.rpow_neg hd₀.le (2:ℝ), Real.rpow_two, pow_two, mul_inv]
        ring
      _ ≤ Y^(-N) * (C*(r i.2.1)⁻¹) * (d i)⁻¹ * ‖v‖ :=
        mul_le_mul
          (mul_le_mul (mul_le_mul hDecay hInv (by positivity) (Real.rpow_nonneg hY₀.le _))
            le_rfl (by positivity) (by positivity))
          (hContract i) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [d]; rw [zpow_neg]; ring
  have hFactor : 0 ≤ C*Y^(-N)*‖v‖ :=
    mul_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg hY₀.le _)) (norm_nonneg _)
  calc
    _ = ∑ i ∈ J, (d i)^(-(N+2))*‖col v i‖ := by
      rw [show J = I.filter (fun i => col v i ≠ 0) from rfl, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : col v i = 0 <;> simp [h]
    _ ≤ ∑ i ∈ J, (C*Y^(-N)*‖v‖) * ((r i.2.1)⁻¹ * (2:ℝ)^(-i.2.2)) := Finset.sum_le_sum hBound
    _ ≤ (C*Y^(-N)*‖v‖) * 12 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (leakage_row_geometric_sum J hJ) hFactor
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
