import QG.Scalar.Scattering.DatedPackets.DatedHardPair
import QG.Scalar.Scattering.SoftLimits.Packets.SoftDatedTests

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical Fields Recognition RadialRegistration

open private rpow_tendsto_zero from QG.Scalar.Scattering.DatedPackets.DatedOutsideLimit

private theorem softMarkSecond_bare_one {H : Hilbert} {S : Sectors H} {i j : ℕ} {u v : H.E}
    (hu : DatedDegree S 2 i u) (hv : DatedDegree S 2 j v) (hij : i + j = 1) :
    ⟪v, u⟫_ℂ = 0 := by
  rw [← orderedLow_sum S hv.low, ← orderedLow_sum S hu.low, sum_inner]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases hmn : m = n
  · subst m
    by_cases hu₀ : orderedCount S n u = 0
    · rw [hu₀, inner_zero_right]
    have hv₀ : orderedCount S n v = 0 := by
      by_contra hv₀
      have hpu := (hu n hu₀).2.2.2
      have hpv := (hv n hv₀).2.2.2
      omega
    rw [hv₀, inner_zero_left]
  · exact orderedCount_orthogonal S hmn v u

private theorem softMarkSecond_budget {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    {C : ℝ} {e : ℕ → ℂ}
    (hb : ∀ᶠ l in atTop, ‖e l‖ ≤ C * datedBudget (a l) ^ 13) :
    Tendsto (fun l => e l / (a l : ℂ) ^ 2) atTop (𝓝 0) := by
  have hscale : Tendsto (fun l => datedBudget (a l) ^ 13 / a l ^ 2) atTop (𝓝 0) := by
    obtain ⟨ha₀, ha_pos⟩ := tendsto_nhdsWithin_iff.mp ha
    refine (rpow_tendsto_zero ha₀ (show (0 : ℝ) < 47/100 by norm_num)).congr' ?_
    filter_upwards [ha_pos] with l hl
    have hpos : 0 < a l := hl
    rw [datedBudget, ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_natCast (a l) 2,
      ← Real.rpow_sub hpos]
    norm_num
  have hdom : Tendsto (fun l => C * (datedBudget (a l) ^ 13 / a l ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hscale.const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
  filter_upwards [hb, ha.eventually self_mem_nhdsWithin] with l hbl hal
  have hpos : 0 < a l := hal
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hbl (sq_nonneg _)

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {S : Sectors x.H} {a : ℕ → ℝ} {K H : ℝ}

theorem RadialRegistration.Calibrated.lower_second (h : Calibrated p A f W start)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar)
    (ha : Tendsto a atTop (𝓝[>] 0)) (t s : ℕ → ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (U V : ℕ → ℕ → x.H.E)
    (hu : ∀ᶠ l in atTop, ∀ i ≤ 2, DatedHardLayer x S 2 i (a l) K (U l i))
    (hv : ∀ᶠ l in atTop, ∀ j ≤ 2, DatedHardLayer x S 2 j (a l) H (V l j)) :
    let X := fun l i => datedLower R.low (t l) (U l i)
    let Y := fun l j => datedLower R.low (s l) (V l j)
    Tendsto (fun l => (DatedExpansion.correction 2 (X l) (Y l) -
      (⟪V l 0, U l 2⟫_ℂ + ⟪V l 1, U l 1⟫_ℂ + ⟪V l 2, U l 0⟫_ℂ)) /
        (a l : ℂ) ^ 2) atTop (𝓝 0) := by
  intro X Y
  obtain ⟨η, hη, C, hC, hbound⟩ := datedLower_entry R.low hp h.core h.generator gain 4
  have hOne (i j : ℕ) (hij : i + j = 1) :
      Tendsto (fun l => ⟪Y l j, X l i⟫_ℂ / (a l : ℂ) ^ 2) atTop (𝓝 0) := by
    refine softMarkSecond_budget ha (C := C * K * H) ?_
    filter_upwards [hu, hv, datedBudget_window ha c hη] with l hul hvl hw
    let b := datedBudget (a l)
    obtain ⟨hb, hb₁, hη₁, hg⟩ := hw
    have hl := hul i (by omega)
    have hr := hvl j (by omega)
    have hnu : finiteCount x 4 (U l i) :=
      (field_count_iff S hF).mp (orderedLow_mono S (by omega) hl.degree.low)
    have hnv : finiteCount x 4 (V l j) :=
      (field_count_iff S hF).mp (orderedLow_mono S (by omega) hr.degree.low)
    have hmiss := (hbound hb hb₁ hη₁ hl.energy hr.energy hnu hnv (t l) (s l)).2
      (hl.miss hF _ _ hb hg) (hr.miss hF _ _ hb hg)
    rw [softMarkSecond_bare_one hl.degree hr.degree hij, sub_zero] at hmiss
    have hpow : b ^ 8 * (b ^ 5) ^ i * (b ^ 5) ^ j = b ^ 13 := by
      rw [mul_assoc, ← pow_add, hij, pow_one, ← pow_add]
    calc
      _ ≤ C * b ^ 8 * ‖U l i‖ * ‖V l j‖ := hmiss
      _ ≤ C * b ^ 8 * ((b ^ 5) ^ i * K) * ((b ^ 5) ^ j * H) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hl.price (by positivity)) hr.price
          (norm_nonneg _) (by positivity)
      _ = C * K * H * (b ^ 8 * (b ^ 5) ^ i * (b ^ 5) ^ j) := by ring
      _ = _ := by rw [hpow]
  have haC : Tendsto (fun l => (a l : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using (tendsto_nhdsWithin_iff.mp ha).1.ofReal
  have hTwo (i j : ℕ) (hij : i + j = 2) :
      Tendsto (fun l => (⟪Y l j, X l i⟫_ℂ - ⟪V l j, U l i⟫_ℂ) /
        (a l : ℂ) ^ 2) atTop (𝓝 0) := by
    have hdiff := h.lower_difference R hp gain hF ha t s hK hH hij.ge
      (u := fun l => U l i) (v := fun l => V l j)
      (hu.mono fun _ h' => h' i (by omega)) (hv.mono fun _ h' => h' j (by omega))
    have hm := hdiff.mul haC
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [ha.eventually self_mem_nhdsWithin] with l hl
    have hl' : (a l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hl)
    change (⟪Y l j, X l i⟫_ℂ - ⟪V l j, U l i⟫_ℂ) / (a l : ℂ) ^ 3 * (a l : ℂ) = _
    field_simp
  have hsum₁ := (hOne 1 0 rfl).add (hOne 0 1 rfl)
  have hsum₂ := ((hTwo 2 0 rfl).add (hTwo 1 1 rfl)).add (hTwo 0 2 rfl)
  have hsum := hsum₁.add hsum₂
  simp only [add_zero] at hsum
  refine hsum.congr fun l => ?_
  simp only [← add_div, DatedExpansion.correction_two]
  congr 1
  abel

end QG.Scalar.Scattering
