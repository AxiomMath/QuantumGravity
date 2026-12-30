import QG.Scalar.Scattering.Clustering.FastConversionOutside

/-! A common power budget for the outside conversion limit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical LogMass

/-- The common budget for the energy and opening norm cutoffs. -/
def datedBudget (a : ℝ) := a ^ (19/100 : ℝ)

private theorem rpow_tendsto_zero {ι : Type*} {F : Filter ι} {a : ι → ℝ}
    (ha : Tendsto a F (𝓝 0)) {e : ℝ} (he : 0 < e) :
    Tendsto (fun l => a l ^ e) F (𝓝 0) := by
  simpa only [Function.comp_def, Real.zero_rpow he.ne'] using
    (Real.continuousAt_rpow_const 0 e (.inr he.le)).tendsto.comp ha

/-- The budget tends to zero and its sixteenth power is little-o of the
cube of the dilation parameter. -/
theorem datedBudget_small {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) :
    Tendsto (fun l => datedBudget (a l)) atTop (𝓝[>] 0) ∧
      Tendsto (fun l => datedBudget (a l)^16 / a l^3) atTop (𝓝 0) := by
  obtain ⟨ha₀, ha_pos⟩ := tendsto_nhdsWithin_iff.mp ha
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨rpow_tendsto_zero ha₀ (by norm_num), ?_⟩, ?_⟩
  · filter_upwards [ha_pos] with l hl
    exact Real.rpow_pos_of_pos hl _
  · refine (rpow_tendsto_zero ha₀ (show (0 : ℝ) < 1/25 by norm_num)).congr' ?_
    filter_upwards [ha_pos] with l hl
    have hpos : 0 < a l := hl
    rw [datedBudget, ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_natCast (a l) 3,
      ← Real.rpow_sub hpos]
    norm_num

private theorem datedBudget_rpow_le (C : ℝ) {e : ℝ} (he : 19/20 < e) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), C * a^e ≤ datedBudget a ^ 5 := by
  have hId : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h := (rpow_tendsto_zero hId (sub_pos.mpr he)).const_mul C
  rw [mul_zero] at h
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  filter_upwards [hpos, h.eventually (Iio_mem_nhds zero_lt_one)] with a ha hsmall
  have hpower : datedBudget a ^ 5 = a ^ (19/20 : ℝ) := by
    rw [datedBudget, ← Real.rpow_mul_natCast ha.le]
    norm_num
  calc
    C * a^e = (C * a^(e - 19/20)) * a^(19/20 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add ha, sub_add_cancel]
    _ ≤ datedBudget a ^ 5 := by
      rw [hpower]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ha.le _) hsmall.le

/-- Both physical cutoff bounds fit under the fifth power of the budget
for each fixed positive frequency floor. -/
theorem datedBudget_dominates (K : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), a*K ≤ datedBudget a ^ 5 ∧
      K * ((a*ρ)⁻¹ ^ (-1+1/50 : ℝ)) ≤ datedBudget a ^ 5 := by
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  filter_upwards [hpos, datedBudget_rpow_le K (e := 1) (by norm_num),
    datedBudget_rpow_le (K * ρ^(49/50 : ℝ)) (e := 49/50) (by norm_num)] with a ha hFirst hSecond
  refine ⟨?_, ?_⟩
  · simpa only [Real.rpow_one, mul_comm K a] using hFirst
  · rw [← Real.rpow_neg_eq_inv_rpow, show -(-1+1/50 : ℝ) = 49/50 by norm_num,
      Real.mul_rpow ha.le hρ.le, ← mul_assoc, mul_right_comm K]
    exact hSecond

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

/-- The separated-spectator pairing is little-o of the cube, uniformly in
the two dates, with one input carrying the additional opening norm. -/
theorem datedOutside_limit (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true) (gain : LowerGainOrdinaryRows p A)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (t s : ℕ → ℝ) (u v : ℕ → x.H.E)
    {K : ℝ} (hK : 0 < K)
    (hdata : ∀ᶠ l in atTop, let b := datedBudget (a l)
      boundedEnergy x (b^5) (u l) ∧ boundedEnergy x (b^5) (v l) ∧
      ‖u l‖ ≤ b^5*K ∧ ‖v l‖ ≤ K ∧
      x.F.number.P {3} (u l) = u l ∧ x.F.number.P {3} (v l) = v l ∧ fastTwoScalars x (u l) = u l ∧
      ∃ P : Set Space3,
        (∀ᵐ k ∂volume, ∀ i, x.F.wave 3 (u l) k i ≠ 0 → ∀ j, i j ≠ sc → k j ∉ P) ∧
        (∀ᵐ k ∂volume, ∀ i, x.F.wave 3 (v l) k i ≠ 0 → ∀ j, i j ≠ sc ∧ k j ∈ P)) :
    Tendsto (fun l => ⟪datedLower L (s l) (v l), datedLower L (t l) (u l)⟫_ℂ / (a l:ℂ)^3)
      atTop (𝓝 0) := by
  obtain ⟨η, hη, C, hC, hOutside⟩ := fastConversion_outside L hp h g gain
  obtain ⟨hBudget, hScale⟩ := datedBudget_small ha
  have hBudget₀ := (tendsto_nhdsWithin_iff.mp hBudget).1
  have hEnergy : Tendsto (fun l => datedBudget (a l)^5) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (5 : ℕ) ≠ 0)] using hBudget₀.pow 5
  have hDom : Tendsto (fun l => (C*K*K) * (datedBudget (a l)^16 / a l^3)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hScale.const_mul (C*K*K)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hDom
  filter_upwards [ha.eventually self_mem_nhdsWithin, hBudget.eventually self_mem_nhdsWithin,
    hBudget₀.eventually (Iio_mem_nhds zero_lt_one), hEnergy.eventually (Iio_mem_nhds hη),
    hdata] with l hal hb hb₁ hηl hcol
  let b := datedBudget (a l)
  have hal' : 0 < a l := hal
  have hb' : 0 < b := hb
  obtain ⟨hu, hv, hnu, hnv, hcu, hcv, hsc, P, hus, hvs⟩ := hcol
  have hPrice := hOutside hb' hb₁.le hηl.le hu hv hcu hcv hsc P hus hvs (t l) (s l)
  have hPair : ‖⟪datedLower L (s l) (v l), datedLower L (t l) (u l)⟫_ℂ‖ ≤ C*K*K*b^16 := by
    calc
      _ ≤ C * b^12 * ‖u l‖ * ‖v l‖ := hPrice
      _ ≤ C * b^12 * (b^5*K) * K :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnu (by positivity)) hnv (norm_nonneg _)
          (by positivity)
      _ = C*K*K*b^17 := by ring
      _ ≤ C*K*K*b^16 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb'.le hb₁.le (by decide)) (by positivity)
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hal'.le, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hPair (by positivity)

end QG.Scalar.Scattering
