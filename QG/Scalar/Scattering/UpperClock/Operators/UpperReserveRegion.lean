import QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
import QG.Scalar.Scattering.UpperClock.Operators.UpperDelayProtection

/-! The free reserve and the fitted multiplication region on the exact mesh. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Classical

namespace QG.Canonical.UpperClock
open ScalarModel RadialDelay CellRegion QG.Scalar.Scattering

open private delayEnergy_perm from QG.Scalar.Scattering.Delay.DelayPieceProjection
open private delayCellEnd_le_coarse delayCoarse_ge_four from QG.Scalar.Scattering.UpperClock.Operators.UpperDelayProtection

variable {c : Constants} {M : UpperMesh} {n : ℕ}

private theorem reserve_measurable (c : Constants) (d : ℝ) (n : ℕ) :
    MeasurableSet {k : Shell n | CellRegion.reserve c d k} := by
  let h (i : Fin n) (k : Shell n) := legEnergy c (k i)
  let tiny (k : Shell n) := Finset.univ.filter fun i => h i k < d ^ (-4 : ℤ)
  have hh (i : Fin n) : Measurable (h i) := (legEnergy_measurable c).comp (measurable_pi_apply i)
  have ht (i : Fin n) : MeasurableSet {k | i ∈ tiny k} := by
    simpa only [tiny, Finset.mem_filter, Finset.mem_univ, true_and] using
      measurableSet_lt (hh i) measurable_const
  have hs : Measurable (fun k => ∑ i ∈ tiny k, h i k) := by
    simp only [tiny, Finset.sum_filter]
    exact Finset.measurable_sum _ fun i _ => (hh i).ite (measurableSet_lt (hh i) measurable_const)
      measurable_const
  have hN : Measurable (fun k => (tiny k).card) := by
    simp only [Finset.card_eq_sum_ones, tiny, Finset.sum_filter]
    exact Finset.measurable_sum _ fun i _ => measurable_const.ite
      (measurableSet_lt (hh i) measurable_const) measurable_const
  have hl (i : Fin n) : MeasurableSet {k | i ∉ tiny k ∧
      h i k ∉ Ioo (energy c k / 8) (3 * energy c k / 8)} := by
    exact (ht i).compl.inter (((measurableSet_lt ((energy_measurable c n).div_const _) (hh i)).inter
      (measurableSet_lt (hh i) (((energy_measurable c n).const_mul _).div_const _)))).compl
  have hL : MeasurableSet {k | ∀ i ∉ tiny k,
      h i k ∈ Ioo (energy c k / 8) (3 * energy c k / 8)} := by
    rw [show {k | ∀ i ∉ tiny k, h i k ∈ Ioo (energy c k / 8) (3 * energy c k / 8)} =
        (⋃ i, {k | i ∉ tiny k ∧ h i k ∉ Ioo (energy c k / 8) (3 * energy c k / 8)})ᶜ by
      ext k
      simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_and, not_not]]
    exact (MeasurableSet.iUnion hl).compl
  let A (m : ℕ) := {k : Shell n | n = m + 4 ∧ d^8 < (m : ℝ) ∧
    (tiny k).card = m ∧ (∑ i ∈ tiny k, h i k) < energy c k / 100 ∧
      ∀ i ∉ tiny k, h i k ∈ Ioo (energy c k / 8) (3 * energy c k / 8)}
  rw [show {k : Shell n | CellRegion.reserve c d k} = {k : Shell n | n = 4} ∪ ⋃ m, A m by
    ext k
    simp only [A, mem_union, mem_iUnion, mem_ofPred_eq, CellRegion.reserve, tiny, h]]
  exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun m =>
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((measurableSet_eq_fun hN measurable_const).inter
        ((measurableSet_lt hs ((energy_measurable c n).div_const _)).inter hL))))

private theorem reserve_perm (c : Constants) (d : ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    CellRegion.reserve c d (k ∘ σ) ↔ CellRegion.reserve c d k := by
  let h (i : Fin n) := legEnergy c (k i)
  let tiny₁ := Finset.univ.filter (fun i => h (σ i) < d ^ (-4 : ℤ))
  let tiny₂ := Finset.univ.filter (fun i => h i < d ^ (-4 : ℤ))
  have hmap : tiny₁.map σ.toEmbedding = tiny₂ := by
    ext j
    simp only [tiny₁, tiny₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hj => ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩⟩
  have hcard : tiny₁.card = tiny₂.card :=
    (Finset.card_map (f := σ.toEmbedding)).symm.trans (congrArg Finset.card hmap)
  have hsum : (∑ i ∈ tiny₁, h (σ i)) = ∑ i ∈ tiny₂, h i := by
    rw [← hmap, Finset.sum_map]
    rfl
  have hl : (∀ i ∉ tiny₁, h (σ i) ∈ Ioo (energy c k / 8) (3 * energy c k / 8)) ↔
      ∀ i ∉ tiny₂, h i ∈ Ioo (energy c k / 8) (3 * energy c k / 8) := by
    have he (i : Fin n) : i ∈ tiny₁ ↔ σ i ∈ tiny₂ := by
      simp only [tiny₁, tiny₂, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h₀ i hi => ?_, fun h₀ i hi => h₀ _ (hi ∘ (he i).mpr)⟩
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact h₀ j (hi ∘ (he j).mp)
  simp only [CellRegion.reserve, delayEnergy_perm, h, tiny₁, tiny₂, Function.comp_apply] at hcard hsum hl ⊢
  rw [hcard, hsum, hl]

theorem freeReserve_measurable (c : Constants) (C : CellReserve.Blocks M) (n : ℕ) :
    MeasurableSet {k : Shell n | freeReserve c C k} := by
  rw [show {k : Shell n | freeReserve c C k} =
      ⋃ j, {k | C.active j ∧ energy c k ∈ M.cell j ∧ CellRegion.reserve c (C.d j) k} by
    ext k
    simp only [mem_iUnion, mem_ofPred_eq, freeReserve]]
  exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter
    (((energy_measurable c n) measurableSet_Ico).inter (reserve_measurable c (C.d j) n))

theorem freeReserve_perm (c : Constants) (C : CellReserve.Blocks M)
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    freeReserve c C (k ∘ σ) ↔ freeReserve c C k := by
  simp only [freeReserve, reserve_perm, delayEnergy_perm]

private theorem reserve_count_gap (C : CellReserve.Blocks M) (hfloor : 1 ≤ C.Eres)
    (j m : ℕ) {E : ℝ} (hE₀ : 0 ≤ E) (hE : E ∈ M.cell j) (hm : (C.d j)^8 < (m : ℝ)) :
    let r := ((m + 4 : ℕ) : ℝ) ^ (1/4 : ℝ)
    E^3 < (m + 4 : ℕ) ∧ E^2 ≤ r ∧ (C.d j)^2 ≤ r ∧ 16 ≤ r := by
  let d := C.d j
  let N := ((m + 4 : ℕ) : ℝ)
  let r := N ^ (1/4 : ℝ)
  change E^3 < N ∧ E^2 ≤ r ∧ d^2 ≤ r ∧ 16 ≤ r
  have hd : 4 ≤ d := delayCoarse_ge_four C hfloor j
  have hEd : E ≤ d := hE.2.le.trans (delayCellEnd_le_coarse C j)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hr : r^4 = N := by
    unfold r
    convert Real.rpow_inv_natCast_pow (show 0 ≤ N by positivity) (show 4 ≠ 0 by decide) using 2
    norm_num
  have hNd : d^8 < N := hm.trans (by simp only [N, Nat.cast_add, Nat.cast_ofNat]; linarith)
  have hdr : d^2 ≤ r := by
    apply le_of_not_gt
    intro h
    have hh := pow_lt_pow_left₀ h hr₀ (show 4 ≠ 0 by decide)
    rw [hr, ← pow_mul] at hh
    exact hNd.not_gt hh
  refine ⟨(pow_le_pow_left₀ hE₀ hEd 3).trans_lt ?_,
    (pow_le_pow_left₀ hE₀ hEd 2).trans hdr, hdr, ?_⟩
  · exact (pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 8)).trans_lt hNd
  · exact (by norm_num : (16 : ℝ) = 4^2) ▸ (pow_le_pow_left₀ (by norm_num) hd 2).trans hdr

/-- At a sufficiently high reserve start, both cut tests are absent on every
free reserve shell. The estimate uses the original window stage and the
actual occupation in the coarse block. -/
theorem freeReserve_excludes (C : CellReserve.Blocks M) (W : Windows)
    (hfloor : 1 ≤ C.Eres)
    (hslow : ∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1 + r))
    (start : ℝ) {k : Shell n} (hk : freeReserve c C k) :
    k ∉ windowSet c W n ∧ ¬carrier c W start k := by
  obtain ⟨j, hj, hE, h4 | ⟨m, hm, hd, _⟩⟩ := hk
  · subst n
    exact ⟨fun h => by have hn := h.1; omega, fun h => by have hn := h.2.1; omega⟩
  · have he := energy_nonneg c k
    obtain ⟨hcount, hE₂, hdr, hr⟩ := reserve_count_gap C hfloor j m he hE hd
    let E := energy c k
    let r := (n : ℝ) ^ (1/4 : ℝ)
    have hcount' : E^3 < (n : ℝ) := by simpa only [hm] using hcount
    have hE₂' : E^2 ≤ r := by simpa only [E, r, hm] using hE₂
    have hr₀ : 16 ≤ r := by simpa only [r, hm] using hr
    have hrE : C.Eres ≤ r := by
      have ha : C.Eres ≤ E := hj.trans hE.1
      have h₁ : 1 ≤ E := hfloor.trans ha
      have hp : E ≤ E^2 := by
        simpa only [pow_one] using pow_le_pow_right₀ h₁ (show 1 ≤ 2 by decide)
      exact ha.trans (hp.trans hE₂')
    refine ⟨?_, fun h => hcount'.not_ge h.2.2.1⟩
    intro h
    have hstage : 1 + (W.stage r : ℝ) ≤ 2 + r := by
      have hl := Real.log_le_sub_one_of_pos (show 0 < 1+r by linarith)
      linarith [hslow r hrE]
    have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hs : 0 < 1 + (W.stage r : ℝ) := by positivity
    have hleft : 1 / (1 + (W.stage r : ℝ)) ≤ E^2 / n := h.2.2.1.1
    have hN : (n : ℝ) ≤ E^2 * (1 + (W.stage r : ℝ)) := by
      have hp := (le_div_iff₀ hpos).mp hleft
      exact (div_le_iff₀ hs).mp (show (n : ℝ) / (1 + (W.stage r : ℝ)) ≤ E^2 by
        simpa only [one_div, inv_mul_eq_div] using hp)
    have hh : (n : ℝ) ≤ r * (2 + r) :=
      hN.trans (mul_le_mul hE₂' hstage hs.le (by linarith))
    have hroot : r^4 = (n : ℝ) := by
      unfold r
      convert Real.rpow_inv_natCast_pow (show 0 ≤ (n : ℝ) by positivity)
        (show 4 ≠ 0 by decide) using 2
      norm_num
    have hrpos : 0 < r := by linarith
    have hsq : 2 < r^2 :=
      (by norm_num : (2 : ℝ) < 16^2).trans_le (pow_le_pow_left₀ (by norm_num) hr₀ 2)
    have ht : 2+r < r^3 := calc
      2+r ≤ 2*r := by linarith
      _ = r * 2 := mul_comm _ _
      _ < r * r^2 := mul_lt_mul_of_pos_left hsq hrpos
      _ = r^3 := by ring
    have hlow := mul_lt_mul_of_pos_left ht hrpos
    rw [← pow_succ' r 3, hroot] at hlow
    exact hh.not_gt hlow

end QG.Canonical.UpperClock
