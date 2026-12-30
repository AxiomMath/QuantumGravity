import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralCutSupport

/-! Log rank on the common measured support using the charged final support
and the polynomial tape budget of the installed refinement. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

private theorem nat_log_add_one (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
  by_cases hn : n = 0
  · simp [hn, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  · have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
    calc
      _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hn)

/-- Uniform common log rank from the final output charge, the actual tape
budget and the old receipt's cap price. The same constant works on every cut
and run satisfying these budgets. -/
theorem centralFinalCutLabels_log_rank (V : Run Q r) (S : Q.tape.Part)
    (U : Refinement) (hU : Q.uniform U) (hcharge : V.charge ε)
    {M₀ : ℝ} (hR : 1 ≤ R) (hε : ε ≤ 1 / 8) (hM : 0 ≤ M₀)
    (hstart : massLevel d R Q.start / R ≤ M₀) :
    Real.log (centralFinalCutLabels V S).card ≤
      ((U.bound + M₀ / d.δ) * (Real.log (U.bound + 1) + 8 * U.bound) + 2 * Real.log 2) *
        R ^ (9 / 4 : ℝ) := by
  obtain ⟨_, _, _, _, hshell, htape, _⟩ := hU
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hU₀ : 0 ≤ U.bound := by linarith [U.large]
  have hδ := d.positive.2.1
  let k := V.oldReceipt.cap + Q.start
  let f₀ := (V.occupiedLabels Finset.univ).card
  let L := Real.log (U.bound + 1) + 8 * U.bound
  have hL₀ : 0 ≤ L := add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hlevel : (Q.start : ℝ) ≤ M₀ / d.δ * R ^ 2 := by
    have hm := (div_le_iff₀ hR₀).mp hstart
    unfold massLevel gap at hm
    rw [← mul_div_assoc] at hm
    have hmass := (div_le_iff₀ hR₀).mp hm
    rw [show M₀ / d.δ * R ^ 2 = ((M₀ * R) * R) / d.δ by ring]
    exact (le_div_iff₀ hδ).mpr hmass
  have hpow : R ^ (2 + ε) ≤ R ^ (17 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hk : (k : ℝ) ≤ (U.bound + M₀ / d.δ) * R ^ (17 / 8 : ℝ) := by
    have hcap : (V.oldReceipt.cap : ℝ) ≤ U.bound * R ^ (17 / 8 : ℝ) :=
      (V.oldReceipt.capPrice.trans (mul_le_mul_of_nonneg_right hshell.2 (by positivity))).trans
        (mul_le_mul_of_nonneg_left hpow hU₀)
    have hR₂ : R ^ 2 ≤ R ^ (17 / 8 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
    dsimp only [k]
    rw [Nat.cast_add, add_mul]
    exact add_le_add hcap (hlevel.trans (mul_le_mul_of_nonneg_left hR₂ (by positivity)))
  have hS : (S.card : ℝ) ≤ U.bound * R ^ U.bound := by
    refine (Nat.cast_le.mpr ?_).trans htape
    simpa only [Fintype.card_fin] using (Finset.card_le_univ S)
  have hS₁ : (S.card : ℝ) + 1 ≤ (U.bound + 1) * R ^ U.bound := by
    rw [add_mul, one_mul]
    exact add_le_add hS (Real.one_le_rpow hR hU₀)
  have hlogR : Real.log R ≤ 8 * R ^ (1 / 8 : ℝ) := by
    have hl := Real.log_le_rpow_div hR₀.le (show (0 : ℝ) < 1 / 8 by norm_num)
    convert hl using 1
    ring
  have hcut : Real.log ((S.card : ℝ) + 1) ≤ L * R ^ (1 / 8 : ℝ) := calc
    _ ≤ Real.log ((U.bound + 1) * R ^ U.bound) := Real.log_le_log (by positivity) hS₁
    _ = Real.log (U.bound + 1) + U.bound * Real.log R := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hR₀]
    _ ≤ Real.log (U.bound + 1) * R ^ (1 / 8 : ℝ) + U.bound * (8 * R ^ (1 / 8 : ℝ)) :=
      add_le_add (le_mul_of_one_le_right (Real.log_nonneg (by linarith))
        (Real.one_le_rpow hR (by norm_num))) (mul_le_mul_of_nonneg_left hlogR hU₀)
    _ = _ := by dsimp only [L]; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfinal' : log2 f₀ ≤ R ^ (2 + ε) := hcharge.2.2.1
  have hfinal : Real.log (f₀ : ℝ) ≤ Real.log 2 * R ^ (9 / 4 : ℝ) := by
    rw [log2, div_le_iff₀ hlog2, mul_comm] at hfinal'
    exact hfinal'.trans (mul_le_mul_of_nonneg_left
      (hpow.trans (Real.rpow_le_rpow_of_exponent_le hR (by norm_num))) hlog2.le)
  have hflags : Real.log ((f₀ : ℝ) + 1) ≤ 2 * Real.log 2 * R ^ (9 / 4 : ℝ) := by
    refine (nat_log_add_one f₀).trans ?_
    calc
      _ ≤ Real.log 2 * R ^ (9 / 4 : ℝ) + Real.log 2 * R ^ (9 / 4 : ℝ) :=
        add_le_add (le_mul_of_one_le_right hlog2.le (Real.one_le_rpow hR (by norm_num))) hfinal
      _ = _ := by ring
  have hpos : 0 < (centralFinalCutLabels V S).card := by
    apply Finset.card_pos.mpr
    let a : CutString S := fun j => ⟨0, Q.tape.positive j.val⟩
    refine ⟨a, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)⟩
    simp [cutNumber, a]
  have hbound : (centralFinalCutLabels V S).card ≤ (S.card + 1) ^ k * (f₀ + 1) := by
    have hpow₁ : 1 ≤ (S.card + 1) ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc
      _ ≤ (S.card + k).choose k + f₀ := centralFinalCutLabels_rank V S
      _ ≤ (S.card + 1) ^ k + (S.card + 1) ^ k * f₀ :=
        Nat.add_le_add (Nat.choose_add_le_add_one_pow S.card k)
          (by simpa using Nat.mul_le_mul_right f₀ hpow₁)
      _ = _ := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  calc
    _ ≤ Real.log ((((S.card : ℝ) + 1) ^ k) * ((f₀ : ℝ) + 1)) :=
      Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast hbound)
    _ = (k : ℝ) * Real.log ((S.card : ℝ) + 1) + Real.log ((f₀ : ℝ) + 1) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    _ ≤ ((U.bound + M₀ / d.δ) * R ^ (17 / 8 : ℝ)) * (L * R ^ (1 / 8 : ℝ)) +
        2 * Real.log 2 * R ^ (9 / 4 : ℝ) :=
      add_le_add (mul_le_mul hk hcut
        (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by positivity)) hflags
    _ = _ := by
      change _ = ((U.bound + M₀ / d.δ) * L + 2 * Real.log 2) * R ^ (9 / 4 : ℝ)
      rw [show R ^ (9 / 4 : ℝ) = R ^ (17 / 8 : ℝ) * R ^ (1 / 8 : ℝ) by
        rw [← Real.rpow_add hR₀]
        norm_num]
      ring

end QG.Scalar.Records
