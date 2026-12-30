import QG.Scalar.Measurements.Stations.Pulses.StationMomentCancel
import QG.Scalar.Measurements.Stations.Pulses.StationMomentLocal

open QG.ScalarModel QG.ScalarModel.Shares
open scoped BigOperators Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationMomentSlots_length {β ι : Type} (l : List β)
    (x : β × Bool → ι) (s : β × Bool → Bool) (m : β → Bool) :
    (stationMomentSlots l x s m).length ≤ 2 * l.length := by
  induction l with
  | nil => simp [stationMomentSlots]
  | cons b l ih =>
    have hblock : (if m b then
        [(x (b,false),s (b,false)),(x (b,true),s (b,true))] else []).length ≤ 2 := by
      cases m b <;> simp
    change (((if m b then
        [(x (b,false),s (b,false)),(x (b,true),s (b,true))] else []) ++
        stationMomentSlots l x s m).length) ≤ 2 * (l.length + 1)
    rw [List.length_append, Nat.mul_succ, Nat.add_comm (2 * l.length)]
    exact Nat.add_le_add hblock ih

private theorem stationMomentAt_length_sum {ι : Type} [Fintype ι] (w : List (ι × Bool)) :
    (∑ i, (stationMomentAt i w).length) = w.length := by
  induction w with
  | nil => simp [stationMomentAt]
  | cons p w ih =>
    have hstep (i : ι) : (stationMomentAt i (p :: w)).length =
        (if p.1 = i then 1 else 0) + (stationMomentAt i w).length := by
      by_cases h : p.1 = i <;> simp [stationMomentAt, h, Nat.add_comm]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ih]
    simp [Nat.add_comm]

/-- A uniform bound for the centered chronological moments with at most six factors. -/
theorem stationMomentBound {a : ℕ} (ha : 14 ≤ a) :
    ∃ D ≥ (0:ℝ), ∀ {β ι : Type} [Fintype β] [Fintype ι], Fintype.card β ≤ 6 →
    ∀ (l : List β), l.Nodup → (∀ j, j ∈ l) →
    ∀ (x : β × Bool → ι) (s : β × Bool → Bool) (b d : ι → Option Bit),
      (∀ i, (b i).isSome = (d i).isSome) →
      let μ := stationMomentMean (fun i => stationMomentEntry a (b i) (b i)) x s
      let z := stationMomentCentered l x s μ (fun i => stationMomentEntry a (b i) (d i))
      ‖z‖ ≤ D ∧ (b ≠ d → z = 0) ∧ (¬ stationMomentPaired x → z = 0) := by
  obtain ⟨C, hC, hLocal⟩ := stationMomentEntry_bound ha
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hpow : 0 ≤ C^12 := pow_nonneg hC₀ _
  let D := 64 * (C^12 * C^12)
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (mul_nonneg hpow hpow)
  refine ⟨D, hD, ?_⟩
  intro β ι _ _ hcard l hl hc x s b d hletters
  have hlength : l.length = Fintype.card β := by
    have huniv : l.toFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun j => List.mem_toFinset.mpr (hc j)
    rw [← List.toFinset_card_of_nodup hl, huniv, Finset.card_univ]
  have hslots (m : β → Bool) : (stationMomentSlots l x s m).length ≤ 12 :=
    (stationMomentSlots_length l x s m).trans (by rw [hlength]; omega)
  have hat (m : β → Bool) (i : ι) :
      (stationMomentAt i (stationMomentSlots l x s m)).length ≤ 12 :=
    (List.length_filterMap_le _ _).trans (hslots m)
  let τ (i : ι) := stationMomentEntry a (b i) (b i)
  let μ := stationMomentMean τ x s
  change ‖stationMomentCentered l x s μ (fun i => stationMomentEntry a (b i) (d i))‖ ≤ D ∧
    (b ≠ d → stationMomentCentered l x s μ (fun i => stationMomentEntry a (b i) (d i)) = 0) ∧
    (¬ stationMomentPaired x →
      stationMomentCentered l x s μ (fun i => stationMomentEntry a (b i) (d i)) = 0)
  by_cases heq : b = d
  · subst d
    have h₀ (i : ι) : τ i [] = 1 := (stationMomentEntry_low ha (b i)).1
    have h₁ (i : ι) (t : Bool) : τ i [t] = 0 := (stationMomentEntry_low ha (b i)).2.1 t
    refine ⟨?_, fun hne => (hne rfl).elim, stationMomentCancel l hl hc x s τ h₀ h₁⟩
    have hμ (j : β) : ‖μ j‖ ≤ C^2 := by
      by_cases hs : x (j,false) = x (j,true)
      · simpa [μ, stationMomentMean, hs, τ] using
          hLocal (b (x (j,false))) [s (j,false), s (j,true)] (by change 2 ≤ 12; decide)
      · simp [μ, stationMomentMean, hs, pow_nonneg hC₀]
    let weight (m : β → Bool) (j : β) : ℂ := if m j then 1 else -μ j
    let path (m : β → Bool) (i : ι) := τ i (stationMomentAt i (stationMomentSlots l x s m))
    have hweight (m : β → Bool) : ‖∏ j, weight m j‖ ≤ C^12 := by
      rw [Complex.norm_prod]
      calc
        _ ≤ ∏ _ : β, C^2 := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
          intro j _
          cases hm : m j with
          | false => simpa [weight, hm] using hμ j
          | true => simpa [weight, hm] using (one_le_pow₀ hC : 1 ≤ C^2)
        _ = C^(2 * Fintype.card β) := by rw [Finset.prod_const, Finset.card_univ, pow_mul]
        _ ≤ C^12 := pow_le_pow_right₀ hC (by omega)
    have hpath (m : β → Bool) : ‖∏ i, path m i‖ ≤ C^12 := by
      rw [Complex.norm_prod]
      calc
        _ ≤ ∏ i, C^(stationMomentAt i (stationMomentSlots l x s m)).length :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hLocal (b i) _ (hat m i))
        _ = C^(stationMomentSlots l x s m).length := by
          rw [Finset.prod_pow_eq_pow_sum, stationMomentAt_length_sum]
        _ ≤ C^12 := pow_le_pow_right₀ hC (hslots m)
    have hmask : Fintype.card (β → Bool) ≤ 64 := by
      rw [Fintype.card_fun, Fintype.card_bool]
      exact Nat.pow_le_pow_right Nat.zero_lt_two hcard
    have hmaskCast : (Fintype.card (β → Bool) : ℝ) ≤ 64 := by exact_mod_cast hmask
    change ‖∑ m : β → Bool, (∏ j, weight m j) * (∏ i, path m i)‖ ≤ D
    calc
      _ ≤ ∑ m : β → Bool, ‖(∏ j, weight m j) * (∏ i, path m i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : β → Bool, C^12 * C^12 := by
        refine Finset.sum_le_sum ?_
        intro m _
        rw [norm_mul]
        exact mul_le_mul (hweight m) (hpath m) (norm_nonneg _) hpow
      _ = (Fintype.card (β → Bool) : ℝ) * (C^12 * C^12) := by simp [nsmul_eq_mul]
      _ ≤ D := mul_le_mul_of_nonneg_right hmaskCast (mul_nonneg hpow hpow)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
    have hzero : stationMomentCentered l x s μ (fun j => stationMomentEntry a (b j) (d j)) = 0 := by
      unfold stationMomentCentered
      refine Finset.sum_eq_zero ?_
      intro m _
      let path (j : ι) := stationMomentEntry a (b j) (d j)
        (stationMomentAt j (stationMomentSlots l x s m))
      have hz : path i = 0 := stationMomentEntry_off ha (hletters i) hi (hat m i)
      change (∏ j, if m j then 1 else -μ j) * (∏ j, path j) = 0
      rw [← Finset.mul_prod_erase _ path (Finset.mem_univ i), hz, zero_mul, mul_zero]
    exact ⟨by rw [hzero, norm_zero]; exact hD, fun _ => hzero, fun _ => hzero⟩

end QG.Scalar.Measurements.Stations
