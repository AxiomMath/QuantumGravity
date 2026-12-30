import QG.Scalar.Integration.Placement.RegisteredTagWaves
import QG.Scalar.Integration.Placement.RegisteredReserveThreshold

/-! Shift guard bounds on the registered entry and tag supports. -/

noncomputable section

open Filter Set
open scoped Classical Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Scalar.Fields QG.Scalar.Integration

namespace QG.Scalar.Dynamics.Radiation

open RegisteredPrincipalVacancies (EntryOrTagSupport eventually_entryTag_bounds reserve_threshold)
open private high_moment from QG.Scalar.Integration.Placement.RegisteredReserveThreshold

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem shift_tag_energy_le {c : Constants} {C t b m width : ℝ} {n : ℕ}
    (hm : 1 ≤ m) (k : Shell n) (hk : EntryOrTagSupport c C t b m width k) :
    Body.energy c k ≤ (|C|+4+2*|width|)*m := by
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  rcases hk with ⟨_, hEntry, _⟩ | ⟨T, flat, hCount, hTags, hRest, hTotal, _⟩
  · exact hEntry.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self C, abs_nonneg width]) hm₀.le)
  · have hOther : (∑ i ∈ Finset.univ \ T, frequency c (k i)) ≤ 2 * |width| * m := calc
      _ ≤ ∑ i ∈ Finset.univ \ T, 2*flat i :=
        Finset.sum_le_sum fun i hi => (hRest i (Finset.mem_sdiff.mp hi).2).2.2
      _ = 2*(∑ i ∈ Finset.univ \ T, flat i) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2*(m*width) := mul_le_mul_of_nonneg_left hTotal (by norm_num)
      _ ≤ 2*(m*|width|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hm₀.le) (by norm_num)
      _ = _ := by ring
    have hTag : (∑ i ∈ T, frequency c (k i)) ≤ 4*m := calc
      _ ≤ ∑ _i ∈ T, (1+1/25)*m^(1/4 : ℝ) := Finset.sum_le_sum hTags
      _ = (T.card : ℝ)*((1+1/25)*m^(1/4 : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (2*m^(3/8 : ℝ))*((1+1/25)*m^(1/4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hCount (by positivity)
      _ = (2*(1+1/25))*m^(5/8 : ℝ) := by
        rw [show (5/8 : ℝ) = 3/8+1/4 by norm_num, Real.rpow_add hm₀]
        ring
      _ ≤ 4*m := by
        have hPow : m^(5/8 : ℝ) ≤ m := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (5/8 : ℝ) ≤ 1)
        exact mul_le_mul (by norm_num) hPow (Real.rpow_nonneg hm₀.le _) (by norm_num)
    change (∑ i, frequency c (k i)) ≤ _
    rw [← Finset.sum_sdiff (Finset.subset_univ T)]
    calc
      _ ≤ 2 * |width| * m+4*m := add_le_add hOther hTag
      _ = (4+2*|width|)*m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) hm₀.le

/-- A width profile on the dyads gives a subpower envelope in the physical
energy on every support with a uniformly positive share of the dyadic scale. -/
private theorem shift_tag_width_envelope (C : ℝ) {b : ℝ} (hb : 0 < b)
    {w : ℕ → ℝ} (hw : subpower atTop r w 0) :
    ∃ f : ℝ → ℝ, (∀ D, 1 ≤ f D) ∧ subpower atTop id f 0 ∧
      ∀ j D, b*r j ≤ D → |C|+4+2*|w j| ≤ f D := by
  let price (j : ℕ) := |C|+4+2*|w j|
  let candidates (D : ℝ) : Set ℝ := insert 1 (price '' {j : ℕ | b*r j ≤ D})
  let f (D : ℝ) := sSup (candidates D)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hFinite (D : ℝ) : ({j : ℕ | b*r j ≤ D} : Set ℕ).Finite := by
    obtain ⟨m, hm⟩ := eventually_atTop.mp ((hr.const_mul_atTop hb).eventually_gt_atTop D)
    exact (Set.finite_Iio m).subset (fun j hj => lt_of_not_ge fun h => (hm j h).not_ge hj)
  have hBounded (D : ℝ) : BddAbove (candidates D) :=
    (((hFinite D).image price).insert 1).bddAbove
  have hf (D : ℝ) : 1 ≤ f D := le_csSup (hBounded D) (mem_insert _ _)
  have hDom (j : ℕ) (D : ℝ) (hj : b*r j ≤ D) : price j ≤ f D :=
    le_csSup (hBounded D) (mem_insert_of_mem _ ⟨j, hj, rfl⟩)
  refine ⟨f, hf, ?_, hDom⟩
  intro ε hε
  let p := ε/2
  have hp : 0 < p := by unfold p; positivity
  let A := |C|+4+2*b^(-p)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hw p hp)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hε).eventually_ge_atTop (f (b*r m)),
    (tendsto_rpow_atTop hp).eventually_ge_atTop A] with D hD hEarly hLarge
  change |f D| ≤ D^(0+ε)
  rw [abs_of_nonneg (zero_le_one.trans (hf D)), zero_add]
  apply csSup_le ⟨1, mem_insert _ _⟩
  intro y hy
  rcases mem_insert_iff.mp hy with rfl | hy
  · exact Real.one_le_rpow hD hε.le
  · obtain ⟨j, hj, rfl⟩ := hy
    by_cases hjm : j < m
    · have hrMono : r j ≤ r m := pow_le_pow_right₀ (by norm_num) hjm.le
      exact (hDom j (b*r m) (mul_le_mul_of_nonneg_left hrMono hb.le)).trans hEarly
    · have hWidth : |w j| ≤ b^(-p)*D^p := calc
        _ ≤ (r j)^p := by simpa only [zero_add] using hm j (le_of_not_gt hjm)
        _ ≤ (D/b)^p := by
          have hj' : b*r j ≤ D := hj
          have hj₀ : 0 ≤ r j := by unfold r; positivity
          have hRatio : r j ≤ D/b := (le_div_iff₀ hb).2 ((mul_comm _ _).trans_le hj')
          exact Real.rpow_le_rpow hj₀ hRatio hp.le
        _ = _ := by
          rw [div_eq_mul_inv, Real.mul_rpow (zero_le_one.trans hD) (inv_nonneg.mpr hb.le),
            Real.inv_rpow hb.le, ← Real.rpow_neg hb.le, mul_comm]
      calc
        price j ≤ (|C|+4)*D^p + (2*b^(-p))*D^p := by
          unfold price
          exact add_le_add (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hD hp.le))
            (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hWidth (by norm_num : (0 : ℝ) ≤ 2))
        _ = A*D^p := by unfold A; ring
        _ ≤ D^p*D^p :=
          mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg (zero_le_one.trans hD) _)
        _ = D^ε := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hD)]
          congr 1
          unfold p
          ring

/-- The registered entry and tag columns satisfy the shifted low-side
conditions uniformly over every sufficiently late dyad and every sector. -/
theorem shift_entry_tag (c : Constants) (C : ℝ) {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    (hb' : b ≤ 1/20) {w : ℕ → ℝ} (hw : subpower atTop r w 0) :
    ∃ K ≥ (20 : ℝ), ∃ f : ℝ → ℝ, subpower atTop id f 0 ∧
      ∀ᶠ j in atTop, ∀ {n : ℕ} (k : Shell n),
        EntryOrTagSupport c C t b (r j) (w j) k →
        let D := Body.energy c k
        0 < f D ∧ (1/K)*D/f D ≤ Guard.B c k ∧ ∀ i, frequency c (k i) ≤ D/20 := by
  let α := (64/65 : ℝ)^32 * (t/(1+t) * b)
  let K := max 20 α⁻¹
  have hα : 0 < α := by unfold α; positivity
  have hK : 20 ≤ K := le_max_left _ _
  have hInv : 1/K ≤ α := calc
    _ ≤ 1/α⁻¹ := one_div_le_one_div_of_le (inv_pos.mpr hα) (le_max_right _ _)
    _ = α := by rw [one_div, inv_inv]
  obtain ⟨f, hf, hSubpower, hDom⟩ := shift_tag_width_envelope C hb hw
  refine ⟨K, hK, f, hSubpower, ?_⟩
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_entryTag_bounds c (C := C) (M := 1) (t := t) hb' hw,
    hr.eventually (reserve_threshold c 1 ht hb)] with j hJ hReserve
  intro n k hk D
  obtain ⟨hHigh, hUpper, hLegs⟩ := hJ.2 k hk
  have hm : 0 < r j := zero_lt_one.trans_le hJ.1
  have hLow : b*r j ≤ D := hHigh.trans (Finset.sum_le_sum fun i _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hD : 0 < D := (mul_pos hb hm).trans_le hLow
  have hf₀ : 0 < f D := zero_lt_one.trans_le (hf D)
  have hPrice : D / f D ≤ r j := by
    apply (div_le_iff₀ hf₀).mpr
    rw [mul_comm (r j)]
    exact (shift_tag_energy_le hJ.1 k hk).trans
      (mul_le_mul_of_nonneg_right (hDom j D hLow) hm.le)
  have hMoment : α*r j ≤ Guard.B c k := (high_moment ht k hHigh).1
  refine ⟨hf₀, ?_, fun i => ?_⟩
  · calc
      (1/K)*D/f D = (1/K)*(D/f D) := by rw [mul_div_assoc]
      _ ≤ (1/K)*r j := mul_le_mul_of_nonneg_left hPrice
        (one_div_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 20).trans hK))
      _ ≤ α*r j := mul_le_mul_of_nonneg_right hInv hm.le
      _ ≤ Guard.B c k := hMoment
  · have hLeg := (hReserve k hHigh hUpper).2.2 hLegs i
    exact hLeg.le.trans (by change (1/40 : ℝ)*D ≤ D/20; linarith)

end QG.Scalar.Dynamics.Radiation
