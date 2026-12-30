import QG.Scalar.Geometry.CalibrationNative.NativeStageLeakageRate
import QG.Scalar.Geometry.CalibrationNative.NativeFractionFit
import Mathlib.Data.Nat.Choose.Sum

/-! The original number window preserves a native fraction comparison
with a polynomially bounded middle operator. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Geometry.NativeStageLeakage
open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open NativeCoherentPlane

private theorem jetPrice_product_le (k i : ℕ) (hi : i ≤ k) {t D : ℝ}
    (ht : 0 ≤ t) (hD : 0 ≤ D) :
    jetPrice i t D * jetPrice (k - i) t D ≤ Real.exp 1 * jetPrice k t D := by
  let b (m : ℕ) := 8 * ((m : ℝ) + 1) * (1 + 4 * D) * t ^ 3
  have hB (m : ℕ) : 0 ≤ b m := by unfold b; positivity
  have hMono : Monotone b := by
    intro a z haz
    unfold b
    gcongr
  change (Real.exp 1 * b i ^ i) * (Real.exp 1 * b (k - i) ^ (k - i)) ≤
    Real.exp 1 * (Real.exp 1 * b k ^ k)
  calc
    _ ≤ (Real.exp 1 * b k ^ i) * (Real.exp 1 * b k ^ (k - i)) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hB i) (hMono hi) _) (Real.exp_nonneg _)
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hB _) (hMono (Nat.sub_le _ _)) _) (Real.exp_nonneg _)
    _ = Real.exp 1 * (Real.exp 1 * b k ^ k) := by
      calc
        _ = Real.exp 1 * (Real.exp 1 * (b k ^ i * b k ^ (k - i))) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi]

private theorem jetPrice_sum_le (k : ℕ) {t D : ℝ} (ht : 0 ≤ t) (hD : 0 ≤ D) :
    (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      (jetPrice i t D * jetPrice (k - i) t D)) ≤
        (2 : ℝ) ^ k * (Real.exp 1 * jetPrice k t D) := by
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (Real.exp 1 * jetPrice k t D) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (jetPrice_product_le k i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) ht hD) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring

/-- On the exact coherent columns, removing the original count taper
costs less than every inverse power, jointly over all active stages and
all qualified centers. The middle is the fixed bounded operator of
that stage and is used on both sides of the comparison. -/
theorem native_count_sandwich_jets_rapid {c : Constants} {x : Realized c} {f : Factors x}
    {J : ℝ} (d : Canonical.BH.HighClock x f J) {n : ℕ} (v : Fin n → Amp) (hv : ∀ i, Annular (v i))
    (centres : ℝ → Set Amp) (M : ℕ → Op x.H)
    (hSandwich : ∀ j ≥ d.s.floor, let T := d.data.windows.counts.window x.F.number j ((r j)^2)
      d.data.windows.Z j = T * M j * T)
    {C : ℝ} (hC : 0 ≤ C) (s : ℝ)
    (hPrice : ∀ᶠ R : ℝ in atTop, ∀ j ≥ d.s.floor, active R j → ‖M j‖ ≤ C * R ^ s)
    (hCentres : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
      Amplitude (toAmp units y) ∧ ∃ η > (0 : ℝ),
        rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
          (r j)^2 * (d.data.windows.counts.edge j - η) ∧
        d.data.windows.counts.edge j ≤ r j * η^2)
    (k : ℕ) (p : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
      let z := NativeFractionFit.nativePlane R j y v
      let u := fun a => nativeVector (x := x) j (z a)
      ‖iteratedFDeriv ℝ k (fun a => nativeRead d j true (z a) - (ev (u a) (M j)).re) 0‖ ≤
        R ^ (-p) := by
  let D := dirPrice v
  let C' := 2 * C * (2 : ℝ)^k * Real.exp 1
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  filter_upwards [hPrice, hCentres, active_edge_eventually d.data.windows.counts,
    jetPrice_exp_rapid hD hC' k s p] with R hP hY hE hRapid y hy j hj ha
  obtain ⟨hAmp, η, hη, hMean, hMargin⟩ := hY y hy j hj ha
  have hr : 0 ≤ r j := by unfold r; positivity
  have hJ : 0 ≤ jetPrice k (r j) D := by unfold jetPrice; positivity
  have hS := jetPrice_sum_le k hr hD
  refine (native_count_sandwich_jets d ha hη hAmp hv hMean hMargin (hE j ha)
    (hSandwich j hj) k).trans ?_
  calc
    _ ≤ 2 * (C * R ^ s) * ((2 : ℝ)^k * (Real.exp 1 * jetPrice k (r j) D)) *
        Real.exp (-(R / 128)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hP j hj ha) (by norm_num)) hS
        (Finset.sum_nonneg fun i _ => by unfold jetPrice; positivity)
        (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hP j hj ha)))
    _ = C' * R ^ s * jetPrice k (r j) D * Real.exp (-(R / 128)) := by dsimp only [C']; ring
    _ ≤ _ := hRapid j ha

end QG.Scalar.Geometry.NativeStageLeakage
