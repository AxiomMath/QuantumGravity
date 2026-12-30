import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum

/-! The common momentum supports of the binding heads and assigned strips. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.BH Set MeasureTheory
open QG.Canonical.BindingRanges (scale stripWindow)
open scoped Classical

namespace QG.Scalar.Binding.BindingHeadSupport

/-- The first copies keep the ordinary kinetic scale. -/
def firstStrip (m : ℕ) : ℕ := ⌈(scale m) ^ (5/3 : ℝ)⌉₊

theorem firstWeight :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ m ≥ 1,
      lo * (scale m)^(5/3:ℝ) ≤ firstStrip m ∧
        (firstStrip m : ℝ) + 1 ≤ hi * (scale m)^(5/3:ℝ) := by
  refine ⟨1, 3, one_pos, by norm_num, fun m hm => ?_⟩
  have ha : 1 ≤ scale m := one_le_pow₀ (by exact_mod_cast hm)
  have ht : 1 ≤ (scale m)^(5/3:ℝ) := Real.one_le_rpow ha (by norm_num)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (scale m)^(5/3:ℝ) from zero_le_one.trans ht)
  refine ⟨by simpa only [one_mul] using (show (scale m)^(5/3:ℝ) ≤ (firstStrip m : ℝ) from Nat.le_ceil _), ?_⟩
  change (⌈(scale m)^(5/3:ℝ)⌉₊ : ℝ) + 1 ≤ 3 * (scale m)^(5/3:ℝ)
  linarith only [hceil, ht]

theorem rowRadius_le {m : ℕ} (hm : 1024 ≤ m) (copy : Bool) :
    RowMomentum.radius m copy ≤ scale m / 50 := by
  cases copy with
  | true => exact le_rfl
  | false =>
    have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
    have hₘ : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have ha : 1 ≤ scale m := one_le_pow₀ (by linarith)
    change (scale m)^(1/16:ℝ) ≤ scale m / 50
    calc
      _ ≤ (scale m)^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
      _ = (m : ℝ)^2 := by
        rw [scale, ← Real.rpow_natCast_mul hₘ 4]
        norm_num [Real.rpow_natCast]
      _ ≤ _ := by
        have h50 : (50 : ℝ) ≤ (m : ℝ)^2 := by nlinarith only [hm', sq_nonneg ((m : ℝ)-1024)]
        rw [scale, show (m : ℝ)^4 = ((m : ℝ)^2)^2 by ring]
        nlinarith only [mul_le_mul_of_nonneg_right h50 (sq_nonneg (m : ℝ))]

theorem firstStrip_recoil {m : ℕ} (hm : 1024 ≤ m) {d : ℝ} (hd : d ∈ stripWindow (firstStrip m))
    {q : Space3} (hq : ‖q‖ ≤ scale m / 50) : ‖q‖ < d / 10 := by
  have hₘ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from (by decide : 1 ≤ 1024).trans hm)
  have ha : 1 ≤ scale m := one_le_pow₀ hₘ
  have hd' : scale m ≤ d := by
    calc
      _ = (scale m)^(1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (scale m)^(5/3:ℝ) := Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
      _ ≤ (firstStrip m : ℝ) := Nat.le_ceil _
      _ ≤ d := hd.1
  linarith only [ha, hd', hq]

private theorem block_lower_ge {m : ℕ} (hm : 1024 ≤ m) :
    scale m / 2 ≤ scale m - 8 * (scale m) ^ (3/4:ℝ) := by
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have hₘ : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hpow : (scale m)^(3/4:ℝ) = (m : ℝ)^3 := by
    rw [scale, ← Real.rpow_natCast_mul hₘ 4]
    norm_num [Real.rpow_natCast]
  rw [hpow, scale]
  have h := mul_nonneg (show 0 ≤ (m : ℝ) - 16 from by linarith) (pow_nonneg hₘ 3)
  nlinarith only [h]

theorem assignedStrip_recoil {m i : ℕ} (hm : 1024 ≤ m)
    (hi : (stripWindow i ∩ RowTableBlocks.window m).Nonempty)
    {d : ℝ} (hd : d ∈ stripWindow i)
    {q : Space3} (hq : ‖q‖ ≤ scale m / 50) : ‖q‖ < d / 10 := by
  obtain ⟨e, he, hw⟩ := hi
  have hle : scale m / 2 ≤ e := (block_lower_ge hm).trans hw.1
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 4 ≤ scale m := by
    unfold scale
    have hb : (4 : ℝ) ≤ m := by linarith
    exact hb.trans (le_self_pow₀ (by linarith) (by norm_num : 4 ≠ 0))
  have hhi : e < (i : ℝ) + 1 := he.2
  have hlo : (i : ℝ) ≤ d := hd.1
  linarith only [hle, hhi, hlo, hq, ha]

variable {c : Constants} {b : Radius} {p : Body.Calibration b} {x : Realized c}
  {j : ℕ} (G : FixedCompression.Inputs p x j)

/-- The source fixed row, including an arbitrary internal moving projection,
is localized to the common physical momentum ball. -/
theorem fixedRow_cut {m : ℕ} {S : Set Space3} (hS : MeasurableSet S)
    (hball : {q : Space3 | ‖q‖ ≤ scale m / 50} ⊆ S) :
    RowMomentum.cut x S * G.fixedRow m = G.fixedRow m := by
  let first := GlobalTableSpectrum.floor j
  by_cases hm : first ≤ m
  · have hlarge : 1024 ≤ m := (le_max_left 1024 j).trans hm
    have hrow (copy : Bool) (v : x.H.E) :
        RowMomentum.cut x S (RowProjections.row x p first m copy v) =
          RowProjections.row x p first m copy v := by
      apply RowMomentum.rowSpan_fixed p x hS (m := m) (copy := copy) (V := univ)
        (fun q hq => hball (hq.trans (rowRadius_le hlarge copy)))
      rw [← RowProjections.rowRange x p first m hm copy]
      exact ⟨v, rfl⟩
    apply ContinuousLinearMap.ext
    intro v
    change RowMomentum.cut x S (G.fixedRow m v) = G.fixedRow m v
    have hrow' (copy : Bool) (w : x.H.E) := hrow copy w
    dsimp only [first] at hrow'
    simp only [FixedCompression.Inputs.fixedRow, FixedRowProjections.fixed, add_apply,
      sub_apply, mul_apply_eq_comp, map_add, map_sub, hrow']
  · have hz : G.fixedRow m = 0 :=
      FixedRowProjections.fixedBeforeStart p x first G.moving m (lt_of_not_ge hm)
    rw [hz, mul_zero]

/-- At every destination energy in an assigned strip the entire corresponding
compressed source head fits the exact recoil cone. Empty source strips give zero. -/
theorem assignedHead_cut {m i : ℕ} (hm : 1024 ≤ m) {d : ℝ}
    (hd : d ∈ stripWindow i) (v : x.H.E) :
    let Q := (FixedCompression.spectrum G).P (stripWindow i)
    RowMomentum.cut x {q | ‖q‖ < d / 10} (Q (G.fixedRow m v)) = Q (G.fixedRow m v) := by
  let A := FixedCompression.spectrum G
  let Q := A.P (stripWindow i)
  let E := G.fixedRow m
  let K := RowTableBlocks.window m
  change RowMomentum.cut x {q | ‖q‖ < d / 10} ((Q * E) v) = (Q * E) v
  have hI : MeasurableSet (stripWindow i) := measurableSet_Ico
  by_cases hn : (stripWindow i ∩ K).Nonempty
  · have hb : {q : Space3 | ‖q‖ ≤ scale m / 50} ⊆ {q | ‖q‖ < d / 10} :=
      fun _ hq => assignedStrip_recoil hm hn hd hq
    have hR := fixedRow_cut G (measurableSet_lt measurable_norm measurable_const) hb (m := m)
    have hcomm : Q * E = E * Q := (FixedCompression.blockSpectral G m hI).eq.symm
    rw [hcomm]
    exact congrArg (fun T : Op x.H => T (Q v)) hR
  · have hnull : stripWindow i ∩ K = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hzero : Q * E = 0 := by
      calc
        _ = Q * (A.P K * E) := by rw [FixedCompression.blockSpectrum G m]
        _ = 0 := by
          have hzero : A.P ∅ = 0 := by
            apply ContinuousLinearMap.ext
            intro w
            exact (QG.Recognition.lawZero A MeasurableSet.empty w).mp measure_empty
          rw [← mul_assoc, ← A.inter _ _ hI (RowTableBlocks.measurableSet_window m), hnull,
            hzero, zero_mul]
    rw [hzero, zero_apply, map_zero]

end QG.Scalar.Binding.BindingHeadSupport
