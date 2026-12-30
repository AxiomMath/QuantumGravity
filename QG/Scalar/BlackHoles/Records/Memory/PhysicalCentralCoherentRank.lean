import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralCoherentSupport

/-! Log rank on the common measured support using the charged final support,
the admitted old rank, and the installed tape budget. -/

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

/-- A uniform radius power bound for the common log rank. Its
coefficient uses the admitted old rank, initial mass and the refinement. -/
theorem centralCoherentCut_log_rank (V : Run Q r) (y : ℝ)
    (U : Refinement) (hU : Q.uniform U) (hcharge : V.charge ε)
    {M₀ : ℝ} (hR : 1 ≤ R) (hε : ε ≤ 1 / 8) (hM : 0 ≤ M₀)
    (hstart : massLevel d R Q.start / R ≤ M₀) :
    Real.log (Module.finrank ℂ (centralCoherentCut V y).E) ≤
      (M₀ / d.δ * (Real.log (U.bound + 1) + 8 * U.bound) +
        max 0 (Canonical.BH.oldEntropy B.pair F i 120 + 1 / 8) + 3 * Real.log 2) * R ^ (9 / 4 : ℝ) := by
  obtain ⟨_, _, _, _, _, htape, _⟩ := hU
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hU₀ : 0 ≤ U.bound := by linarith [U.large]
  have hδ := d.positive.2.1
  let S := Q.tape.through y
  let f₀ := (V.occupiedLabels Finset.univ).card
  let L := Real.log (U.bound + 1) + 8 * U.bound
  have hlevel : (Q.start : ℝ) ≤ M₀ / d.δ * R ^ 2 := by
    have hm := (div_le_iff₀ hR₀).mp hstart
    unfold massLevel gap at hm
    rw [← mul_div_assoc] at hm
    have hmass := (div_le_iff₀ hR₀).mp hm
    rw [show M₀ / d.δ * R ^ 2 = ((M₀ * R) * R) / d.δ by ring]
    exact (le_div_iff₀ hδ).mpr hmass
  have hpow : R ^ (2 + ε) ≤ R ^ (17 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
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
  let A₀ := max 0 (Canonical.BH.oldEntropy B.pair F i 120 + 1 / 8)
  have hA₀ : 0 ≤ A₀ := le_max_left _ _
  have hf : Real.log ((f₀ : ℝ) + 1) ≤ 2 * Real.log 2 * R ^ (9 / 4 : ℝ) := by
    refine (nat_log_add_one f₀).trans ?_
    calc
      _ ≤ Real.log 2 * R ^ (9 / 4 : ℝ) + Real.log 2 * R ^ (9 / 4 : ℝ) :=
        add_le_add (le_mul_of_one_le_right hlog2.le (Real.one_le_rpow hR (by norm_num))) hfinal
      _ = _ := by ring
  have hR₂ : R ^ 2 ≤ R ^ (9 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have ho' : Real.log (Q.load.old : ℝ) ≤ A₀ * R ^ (9 / 4 : ℝ) := calc
    _ ≤ (Canonical.BH.oldEntropy B.pair F i 120 + ε) * R ^ 2 := (le_max_left _ _).trans Q.load.cost
    _ ≤ A₀ * R ^ 2 :=
      mul_le_mul_of_nonneg_right ((show Canonical.BH.oldEntropy B.pair F i 120 + ε ≤
        Canonical.BH.oldEntropy B.pair F i 120 + 1 / 8 by linarith).trans (le_max_right _ _))
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hR₂ hA₀
  have ho : Real.log ((Q.load.old : ℝ) + 1) ≤ (Real.log 2 + A₀) * R ^ (9 / 4 : ℝ) := by
    refine (nat_log_add_one Q.load.old).trans ?_
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hlog2.le (Real.one_le_rpow hR (by norm_num))) ho'
  have hpolynomial : (Q.start : ℝ) * Real.log ((S.card : ℝ) + 1) ≤
      (M₀ / d.δ * L) * R ^ (9 / 4 : ℝ) := by
    have hL : 0 ≤ L := add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    calc
      _ ≤ (M₀ / d.δ * R ^ 2) * (L * R ^ (1 / 8 : ℝ)) :=
        mul_le_mul hlevel hcut
          (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by positivity)
      _ = (M₀ / d.δ * L) * R ^ (17 / 8 : ℝ) := by
        rw [show R ^ (17 / 8 : ℝ) = R ^ 2 * R ^ (1 / 8 : ℝ) by
          rw [← Real.rpow_natCast, ← Real.rpow_add hR₀]
          norm_num]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hR (by norm_num)) (by positivity)
  let n := Module.finrank ℂ (centralCoherentCut V y).E
  have hbound : n ≤ (f₀ + 1) * ((Q.load.old + 1) * (S.card + 1) ^ Q.start) := by
    let a := (S.card + 1) ^ Q.start
    have ha : 1 ≤ (Q.load.old + 1) * a :=
      Nat.one_le_iff_ne_zero.mpr (by dsimp [a]; positivity)
    calc
      _ ≤ f₀ + (S.card + Q.start).choose Q.start * Q.load.old := centralCoherentCut_rank V y
      _ ≤ f₀ * ((Q.load.old + 1) * a) + (Q.load.old + 1) * a := by
        exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left f₀ ha)
          (by
            rw [Nat.mul_comm]
            exact Nat.mul_le_mul (Nat.le_succ _) (Nat.choose_add_le_add_one_pow S.card Q.start))
      _ = _ := by ring
  change Real.log (n : ℝ) ≤ _
  by_cases hn : 0 < n
  · calc
      _ ≤ Real.log (((f₀ : ℝ) + 1) * (((Q.load.old : ℝ) + 1) * ((S.card : ℝ) + 1) ^ Q.start)) :=
        Real.log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast hbound)
      _ = Real.log ((f₀ : ℝ) + 1) + (Real.log ((Q.load.old : ℝ) + 1) +
          (Q.start : ℝ) * Real.log ((S.card : ℝ) + 1)) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_pow]
      _ ≤ 2 * Real.log 2 * R ^ (9 / 4 : ℝ) +
          ((Real.log 2 + A₀) * R ^ (9 / 4 : ℝ) + (M₀ / d.δ * L) * R ^ (9 / 4 : ℝ)) :=
        add_le_add hf (add_le_add ho hpolynomial)
      _ = _ := by
        change _ = (M₀ / d.δ * L + A₀ + 3 * Real.log 2) * R ^ (9 / 4 : ℝ)
        ring
  · rw [Nat.eq_zero_of_not_pos hn, Nat.cast_zero, Real.log_zero]
    change 0 ≤ (M₀ / d.δ * L + A₀ + 3 * Real.log 2) * R ^ (9 / 4 : ℝ)
    have hL : 0 ≤ L := add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    positivity

end QG.Scalar.Records
