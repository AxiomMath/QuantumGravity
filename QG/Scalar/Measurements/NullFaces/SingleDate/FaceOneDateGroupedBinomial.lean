import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import QG.Scalar.BlackHoles.Binding.Pressure.FillingCount

/-! Logarithmic size of the grouped symmetric powers before the projections in Volume V,
Lemma `sp:V:body`. -/

noncomputable section

open Filter Topology
open scoped BigOperators

namespace QG.Scalar.Laboratory

/-- The homogeneous entropy of a bin with mode and particle densities (r,m). -/
def oneDateBinEntropy (r m : ℝ) : ℝ :=
  (r + m) * Real.log (r + m) - r * Real.log r - m * Real.log m

private theorem log_factorial_bounds (n : ℕ) :
    (n : ℝ) * Real.log n - n ≤ Real.log n.factorial ∧
    Real.log n.factorial ≤ (n : ℝ) * Real.log n - n + (Real.log (n + 1) + 1) := by
  constructor
  · rw [← Real.sum_log_eq_log_factorial]
    exact Real.le_sum_log_nat n
  · by_cases hn : n = 0
    · simp [hn]
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have ha := Real.sum_log_le hn₁
    rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial] at ha
    have hb : Real.log (n : ℝ) ≤ Real.log (n + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith

private theorem log_shift_div_tendsto {S : ℕ → ℝ} {u : ℕ → ℕ} {x : ℝ}
    (hS : Tendsto S atTop atTop)
    (hu : Tendsto (fun n => (u n : ℝ) / S n) atTop (𝓝 x))
    (hx : 0 ≤ x) :
    Tendsto (fun n => Real.log ((u n : ℝ) + 1) / S n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hconst : Tendsto (fun n => Real.log (x + 2) / S n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hS
  have hupper : Tendsto (fun n => (Real.log (x + 2) + Real.log (S n)) / S n)
      atTop (𝓝 0) := by
    simpa only [add_div, zero_add, Function.comp_apply] using hconst.add (hlog.comp hS)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [hS.eventually_ge_atTop (1 : ℝ)] with n hn
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (u n)])) (by linarith)
  · filter_upwards [hS.eventually_ge_atTop (1 : ℝ),
      hu.eventually_lt_const (show x < x + 1 by linarith)] with n hn hu'
    have hpos : 0 < S n := by linarith
    have hu'' : (u n : ℝ) < (x + 1) * S n := (div_lt_iff₀ hpos).mp hu'
    apply div_le_div_of_nonneg_right _ hpos.le
    rw [← Real.log_mul (by linarith : x + 2 ≠ 0) hpos.ne']
    apply Real.log_le_log (by positivity)
    linarith

private theorem normalized_mul_log (u : ℕ) {S : ℝ} (hS : 0 < S) :
    ((u : ℝ) / S) * Real.log ((u : ℝ) / S) =
      ((u : ℝ) * Real.log u - u * Real.log S) / S := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [Real.log_div (by exact_mod_cast hu) hS.ne']
    ring

private theorem centered_log_factorial_tendsto {S : ℕ → ℝ}
    {u : ℕ → ℕ} {x : ℝ} (hS : Tendsto S atTop atTop)
    (hu : Tendsto (fun n => (u n : ℝ) / S n) atTop (𝓝 x))
    (hx : 0 ≤ x) :
    Tendsto (fun n => (Real.log (u n).factorial - u n * Real.log (S n) + u n) / S n)
      atTop (𝓝 (x * Real.log x)) := by
  have hmain : Tendsto (fun n => ((u n : ℝ) / S n) * Real.log ((u n : ℝ) / S n))
      atTop (𝓝 (x * Real.log x)) := Real.continuous_mul_log.continuousAt.tendsto.comp hu
  have herror : Tendsto (fun n => (Real.log ((u n : ℝ) + 1) + 1) / S n)
      atTop (𝓝 0) := by
    have hone : Tendsto (fun n => (1 : ℝ) / S n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hS
    simpa only [add_div, add_zero] using (log_shift_div_tendsto hS hu hx).add hone
  have hupper := hmain.add herror
  rw [add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hupper
  · filter_upwards [hS.eventually_ge_atTop (1 : ℝ)] with n hn
    have hs : 0 < S n := by linarith
    rw [normalized_mul_log _ hs]
    exact div_le_div_of_nonneg_right (by linarith [(log_factorial_bounds (u n)).1]) hs.le
  · filter_upwards [hS.eventually_ge_atTop (1 : ℝ)] with n hn
    have hs : 0 < S n := by linarith
    rw [normalized_mul_log _ hs, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [(log_factorial_bounds (u n)).2]) hs.le

private theorem log_choose_add (r m : ℕ) :
    Real.log ((r + m).choose m : ℝ) =
      Real.log (r + m).factorial - Real.log r.factorial - Real.log m.factorial := by
  have h := congrArg (fun k : ℕ => Real.log (k : ℝ))
    (Nat.add_choose_mul_factorial_mul_factorial r m)
  push_cast at h
  have hc : ((r + m).choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left m r)).ne'
  rw [Real.log_mul (mul_ne_zero hc (by positivity)) (by positivity),
    Real.log_mul hc (by positivity)] at h
  linarith

/-- The logarithmic count in one sign, at the same diverging scale for mode and
population counts. The site number appears as an actual successor so that this is
stars and bars with (r+1) sites and (m) particles. -/
theorem oneDate_log_multichoose_tendsto {S : ℕ → ℝ} {r m : ℕ → ℕ} {a b : ℝ}
    (hS : Tendsto S atTop atTop)
    (hr : Tendsto (fun n => (r n : ℝ) / S n) atTop (𝓝 a))
    (hm : Tendsto (fun n => (m n : ℝ) / S n) atTop (𝓝 b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun n => Real.log ((r n + 1).multichoose (m n) : ℝ) / S n)
      atTop (𝓝 (oneDateBinEntropy a b)) := by
  have hadd : Tendsto (fun n => ((r n + m n : ℕ) : ℝ) / S n) atTop (𝓝 (a + b)) := by
    simpa only [Nat.cast_add, add_div] using hr.add hm
  have ht := ((centered_log_factorial_tendsto hS hadd (add_nonneg ha hb)).sub
    (centered_log_factorial_tendsto hS hr ha)).sub (centered_log_factorial_tendsto hS hm hb)
  apply ht.congr
  intro n
  rw [Nat.multichoose_eq, show r n + 1 + m n - 1 = r n + m n by omega, log_choose_add]
  push_cast
  ring

/-- The dimensions of the two grouped sign families multiply. This analytical
limit assumes their mode and population limits and uses no decoding hypothesis. -/
theorem oneDate_groupedBinomial_tendsto {ι : Type*} [Fintype ι] {S : ℕ → ℝ}
    {r m : ι → ℕ → ℕ} {a b : ι → ℝ} (hS : Tendsto S atTop atTop)
    (hr : ∀ i, Tendsto (fun n => (r i n : ℝ) / S n) atTop (𝓝 (a i)))
    (hm : ∀ i, Tendsto (fun n => (m i n : ℝ) / S n) atTop (𝓝 (b i)))
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Tendsto (fun n => Real.log ((∏ i, ((r i n + 1).multichoose (m i n)) ^ 2 : ℕ) : ℝ) / S n)
      atTop (𝓝 (∑ i, 2 * oneDateBinEntropy (a i) (b i))) := by
  classical
  have hbin (i : ι) := (oneDate_log_multichoose_tendsto hS (hr i) (hm i) (ha i) (hb i)).const_mul 2
  apply (tendsto_finsetSum Finset.univ (fun i _ => hbin i)).congr
  intro n
  push_cast
  rw [Real.log_prod]
  · simp only [Real.log_pow, Nat.cast_ofNat, Finset.sum_div, mul_div_assoc]
  · intro i _
    have hp : 0 < (r i n + 1).multichoose (m i n) := by
      rw [Nat.multichoose_eq, show r i n + 1 + m i n - 1 = r i n + m i n by omega]
      exact Nat.choose_pos (Nat.le_add_left _ _)
    positivity


private theorem floor_div_tendsto {S u : ℕ → ℝ} {a : ℝ}
    (hS : Tendsto S atTop atTop)
    (hu : Tendsto (fun n => u n / S n) atTop (𝓝 a))
    (hu₀ : ∀ᶠ n in atTop, 0 ≤ u n) :
    Tendsto (fun n => (⌊u n⌋₊ : ℝ) / S n) atTop (𝓝 a) := by
  have herror : Tendsto (fun n => (1 : ℝ) / S n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hS
  have hlower : Tendsto (fun n => (u n - 1) / S n) atTop (𝓝 a) := by
    simpa only [sub_div, sub_zero] using hu.sub herror
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hu
  · filter_upwards [hS.eventually_ge_atTop (1 : ℝ)] with n hn
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (u n)]) (by linarith)
  · filter_upwards [hu₀, hS.eventually_ge_atTop (1 : ℝ)] with n hu' hn
    exact div_le_div_of_nonneg_right (Nat.floor_le hu') (by linarith)

/-- A one-sided phase-volume lower bound permits taking the floor of a prescribed
density at the common scale. This is the normalized limit of that truncated count. -/
theorem oneDate_floorScaledDensity_tendsto {S : ℕ → ℝ} {a : ℝ}
    (hS : Tendsto S atTop atTop) (ha : 0 ≤ a) :
    Tendsto (fun n => (⌊a * S n⌋₊ : ℝ) / S n) atTop (𝓝 a) := by
  have hs : ∀ᶠ n in atTop, 0 < S n :=
    (hS.eventually_ge_atTop (1 : ℝ)).mono (fun _ h => zero_lt_one.trans_le h)
  refine floor_div_tendsto hS (tendsto_const_nhds.congr' ?_)
    (hs.mono (fun _ h => mul_nonneg ha h.le))
  filter_upwards [hs] with n hn
  exact (mul_div_cancel_right₀ a hn.ne').symm

/-- Rounding each Bose population down changes its normalized limit by zero. -/
theorem oneDate_roundedPopulation_tendsto {S : ℕ → ℝ} {r : ℕ → ℕ} {a z : ℝ}
    (hS : Tendsto S atTop atTop)
    (hr : Tendsto (fun n => (r n : ℝ) / S n) atTop (𝓝 a))
    (hz : 0 ≤ z) :
    Tendsto (fun n => (⌊(r n : ℝ) * z⌋₊ : ℝ) / S n) atTop (𝓝 (a * z)) := by
  refine floor_div_tendsto hS ?_ (.of_forall fun n => mul_nonneg (Nat.cast_nonneg (r n)) hz)
  simpa only [mul_div_right_comm] using hr.mul_const z

/-- A site count with positive limiting density is eventually positive, so
decrementing it for the stars-and-bars convention costs only one site. -/
private theorem oneDate_sites_sub_one {S : ℕ → ℝ} {r : ℕ → ℕ} {a : ℝ}
    (hS : Tendsto S atTop atTop)
    (hr : Tendsto (fun n => (r n : ℝ) / S n) atTop (𝓝 a))
    (ha : 0 < a) :
    Tendsto (fun n => ((r n - 1 : ℕ) : ℝ) / S n) atTop (𝓝 a) ∧
      (∀ᶠ n in atTop, 0 < r n) := by
  have hpos : ∀ᶠ n in atTop, 0 < r n := by
    filter_upwards [hr.eventually_const_lt ha, hS.eventually_ge_atTop (1 : ℝ)] with n hn hs
    exact_mod_cast (div_pos_iff_of_pos_right (show 0 < S n by linarith)).mp hn
  have herror : Tendsto (fun n => (1 : ℝ) / S n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hS
  have h := hr.sub herror
  rw [sub_zero] at h
  refine ⟨h.congr' ?_, hpos⟩
  filter_upwards [hpos] with n hn
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne'), Nat.cast_one, sub_div]

/-- The actual disjoint occupation filling with two equal sign spaces per
bin and rounded mean occupation has the stated log-cardinality limit. -/
theorem oneDate_signedFilling_log_card_tendsto {ι : Type*} [Fintype ι] {S : ℕ → ℝ}
    {Mode : ℕ → ι × Fin 2 → Type*} [∀ n j, Fintype (Mode n j)]
    {a z : ι → ℝ} (hS : Tendsto S atTop atTop)
    (heq : ∀ n i (s : Fin 2), Fintype.card (Mode n (i, s)) = Fintype.card (Mode n (i, 0)))
    (hr : ∀ i, Tendsto (fun n => (Fintype.card (Mode n (i, 0)) : ℝ) / S n) atTop (𝓝 (a i)))
    (ha : ∀ i, 0 < a i) (hz : ∀ i, 0 ≤ z i) :
    Tendsto (fun n => Real.log ((QG.Scalar.Binding.groupedFillingOccupations (Mode := Mode n)
        (fun j => QG.Scalar.Binding.roundedBinPopulation (Mode := Mode n) (fun k => z k.1) j)).card : ℝ)
        / S n)
      atTop (𝓝 (∑ i, 2 * oneDateBinEntropy (a i) (a i * z i))) := by
  classical
  let r := fun i n => Fintype.card (Mode n (i, 0))
  let m := fun i n => ⌊(r i n : ℝ) * z i⌋₊
  have hrs i := oneDate_sites_sub_one hS (hr i) (ha i)
  have hm i : Tendsto (fun n => (m i n : ℝ) / S n) atTop (𝓝 (a i * z i)) :=
    oneDate_roundedPopulation_tendsto hS (hr i) (hz i)
  refine (oneDate_groupedBinomial_tendsto (r := fun i n => r i n - 1) hS
    (fun i => (hrs i).1) hm (fun i => (ha i).le)
    (fun i => mul_nonneg (ha i).le (hz i))).congr' ?_
  filter_upwards [eventually_all.mpr (fun i => (hrs i).2)] with n hn
  have hcount :
      (∏ i, (((r i n - 1) + 1).multichoose (m i n)) ^ 2 : ℕ) =
        (QG.Scalar.Binding.groupedFillingOccupations (Mode := Mode n)
          (fun j => QG.Scalar.Binding.roundedBinPopulation (Mode := Mode n) (fun k => z k.1) j)).card := by
    rw [QG.Scalar.Binding.groupedFilling_card, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_two, sq, QG.Scalar.Binding.roundedBinPopulation,
      QG.Scalar.Binding.roundedBinPopulation, heq n i 1, Nat.sub_add_cancel (hn i),
      Nat.multichoose_eq]
  rw [hcount]

/-- Strict temperature margins for the two fixed endpoint sums persist after
rounding. For the physical kinetic energy the common scale is (K^3) and the
endpoint bounds per particle have an extra factor (K). -/
theorem oneDate_signedBin_price_margins {ι : Type*} [Fintype ι] {S : ℕ → ℝ}
    {m : ι → ℕ → ℕ} {pop lo hi : ι → ℝ} {lower upper : ℝ}
    (hS : Tendsto S atTop atTop)
    (hm : ∀ i, Tendsto (fun n => (m i n : ℝ) / S n) atTop (𝓝 (pop i)))
    (hlo : lower < ∑ i, 2 * lo i * pop i)
    (hhi : (∑ i, 2 * hi i * pop i) < upper) :
    ∀ᶠ n in atTop,
      lower * S n ≤ ∑ i, 2 * lo i * (m i n : ℝ) ∧
      (∑ i, 2 * hi i * (m i n : ℝ)) ≤ upper * S n := by
  have weighted (b : ι → ℝ) :
      Tendsto (fun n => (∑ i, 2 * b i * (m i n : ℝ)) / S n)
        atTop (𝓝 (∑ i, 2 * b i * pop i)) := by
    simpa only [Finset.sum_div, mul_div_assoc] using
      (tendsto_finsetSum Finset.univ (fun i _ => (hm i).const_mul (2 * b i)))
  filter_upwards [(weighted lo).eventually_const_lt hlo, (weighted hi).eventually_lt_const hhi,
    hS.eventually_ge_atTop (1 : ℝ)] with n h₁ h₂ hs
  have hs' : 0 < S n := zero_lt_one.trans_le hs
  exact ⟨((lt_div_iff₀ hs').mp h₁).le, ((div_lt_iff₀ hs').mp h₂).le⟩

/-- Any fixed strict gap below the limiting bin entropy yields the finite count
premise, even after deducting a sublinear logarithmic loss. -/
theorem oneDate_log_card_margin {S : ℕ → ℝ} {count : ℕ → ℕ} {loss : ℕ → ℝ}
    {target entropy : ℝ}
    (hS : Tendsto S atTop atTop)
    (hc : Tendsto (fun n => Real.log (count n : ℝ) / S n) atTop (𝓝 entropy))
    (hl : Tendsto (fun n => loss n / S n) atTop (𝓝 0))
    (ht : target < entropy) :
    ∀ᶠ n in atTop, target * S n + loss n ≤ Real.log (count n : ℝ) := by
  have h := hc.sub hl
  rw [sub_zero] at h
  filter_upwards [h.eventually_const_lt ht, hS.eventually_ge_atTop (1 : ℝ)] with n hn hs
  rw [← sub_div] at hn
  have := (lt_div_iff₀ (show 0 < S n by linarith)).mp hn
  linarith

end QG.Scalar.Laboratory
