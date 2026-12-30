import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowEnergy
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap

/-! Exact sharp-price exclusion on the ordinary canonical row sections and
their closed spans. The installed low true-energy cutoff is a separate map. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Topology Classical
open QG.Canonical.BindingRanges (scale rowSpan)

namespace QG.Scalar.Binding

private theorem rowCharge_le_price {b : Radius} (p : Body.Calibration b) (c : Constants)
    {n : ℕ} (a : ℝ) (hard : Bool) (k : Shell n) :
    rowCharge p c a hard k ≤ Body.price p c a hard k := by
  unfold rowCharge
  apply sub_le_self
  cases hard
  · exact le_rfl
  · change 0 ≤ Body.bandSum c k (Body.low a)
    unfold Body.bandSum
    exact Finset.sum_nonneg (fun i _ => by
      split_ifs
      · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      · exact le_rfl)

private theorem sharp_price_expression {κ a δ : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    (hδ : 0 ≤ δ) :
    κ ^ (8/5:ℝ) * ((1 + δ) * κ ^ (-8/3:ℝ) * a ^ (5/3:ℝ)) ^ (3/5:ℝ) ≤
      (1 + δ) * a := by
  have hpos : 0 ≤ 1 + δ := by linarith
  rw [Real.mul_rpow (mul_nonneg hpos (Real.rpow_nonneg hκ.le _)) (Real.rpow_nonneg ha.le _),
    Real.mul_rpow hpos (Real.rpow_nonneg hκ.le _), ← Real.rpow_mul hκ.le,
    ← Real.rpow_mul ha.le, show (-8/3:ℝ) * (3/5:ℝ) = -(8/5:ℝ) by norm_num,
    show (5/3:ℝ) * (3/5:ℝ) = 1 by norm_num, Real.rpow_one]
  calc
    _ = (κ ^ (8/5:ℝ) * κ ^ (-(8/5):ℝ)) * ((1 + δ) ^ (3/5:ℝ) * a) := by ring
    _ = (1 + δ) ^ (3/5:ℝ) * a := by
      rw [← Real.rpow_add hκ, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + δ by linarith)
          (show (3/5:ℝ) ≤ 1 by norm_num))) ha.le

/-- Each nonzero section coefficient has a price in its own filter that
controls the sharp kinetic expression, with uniform multiplicative slack. -/
theorem eventually_section_sharp_price {b : Radius} (p : Body.Calibration b)
    {c : Constants} (x : Realized c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {n : ℕ} {copy hard : Bool} {U : Set ℝ}
      {g : Space3 → Sector n} {w : Shell (n + 3)} {σ : Spins (n + 3)},
      Body.sectionWave p x (scale m) copy hard U g w σ ≠ 0 →
      ∃ e ∈ U, p.κ ^ (8/5:ℝ) * (Body.energy c w) ^ (3/5:ℝ) ≤ (1 + ε) * e := by
  let δ := ε / (2 * (2 + ε))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδ_mul : δ * (2 + ε) = ε / 2 := by
    dsimp only [δ]
    field_simp [show 2 + ε ≠ 0 by positivity]
  have hslack : 1 + δ ≤ (1 + ε) * (1 - δ) := by nlinarith only [hδ_mul, hε]
  have hs : Tendsto scale atTop atTop := by
    change Tendsto (fun m : ℕ => (m : ℝ) ^ (4 : ℕ)) atTop atTop
    exact (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun a : ℝ => 8 * a ^ (-1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_rpow_neg_atTop (y := 1/4) (by norm_num)).const_mul 8
  filter_upwards [hs.eventually (eventually_gt_atTop (0 : ℝ)),
    (hsmall.comp hs).eventually_lt_const hδ, eventually_section_energy_le p x hδ] with
      m ha hwindow hkin
  intro n copy hard U g w σ h
  obtain ⟨τ, _hmarker, hrow, he⟩ := MarkerRows.sectionWave_witness p h
  let k : Shell n := w ∘ τ ∘ Fin.castAdd 3
  have he' : Body.price p c (scale m) hard k ∈ U := he
  refine ⟨_, he', ?_⟩
  have hκ : 0 < p.κ := p.price.1
  have hκh : p.κ ≤ Body.kappa p hard := by
    unfold Body.kappa
    cases hard
    · simp
    · rw [ite_eq_left rfl]
      exact le_mul_of_one_le_right hκ.le (Real.one_le_rpow p.volume.1.1 (by norm_num))
  have hb : (Body.kappa p hard) ^ (-8/3:ℝ) ≤ p.κ ^ (-8/3:ℝ) := by
    apply Real.rpow_le_rpow_of_nonpos hκ hκh
    norm_num
  have hkin' := (hkin h).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by linarith only [hδ])) (Real.rpow_nonneg ha.le _))
  have hE : 0 ≤ Body.energy c w := Finset.sum_nonneg
    (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hh := (abs_lt.mp ((rowCharge_relative p c ha hrow).trans_lt hwindow)).1
  change -δ < rowCharge p c (scale m) hard k / scale m - 1 at hh
  have hpay : (1 - δ) * scale m ≤ Body.price p c (scale m) hard k :=
    ((le_div_iff₀ ha).mp (by linarith only [hh])).trans (rowCharge_le_price p c _ _ _)
  calc
    _ ≤ p.κ ^ (8/5:ℝ) * ((1 + δ) * p.κ ^ (-8/3:ℝ) * (scale m) ^ (5/3:ℝ)) ^ (3/5:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE hkin' (by norm_num))
        (Real.rpow_nonneg hκ.le _)
    _ ≤ (1 + δ) * scale m := sharp_price_expression hκ ha hδ.le
    _ ≤ (1 + ε) * ((1 - δ) * scale m) :=
      (mul_le_mul_of_nonneg_right hslack ha.le).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpay (by linarith only [hε])

private theorem freeEnergy_over_mass (c : Constants) {n : ℕ} (k : Shell n) :
    (freeTotal c.hbar k).1 / c.mass = Body.energy c k := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hL : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have he : c.mass * c.length = c.hbar := by
    unfold Constants.mass Constants.length
    rw [← Real.sqrt_mul (div_nonneg c.quantum.le c.gravity.le),
      show c.hbar / c.G * (c.G * c.hbar) = c.hbar ^ 2 by field_simp [c.gravity.ne'],
      Real.sqrt_sq c.quantum.le]
  rw [← vacancyChargeCoordinates_totals c k]
  change (c.hbar / c.length) * Body.energy c k / c.mass = Body.energy c k
  rw [← he, mul_div_cancel_right₀ _ hL.ne', mul_comm c.mass, mul_div_cancel_right₀ _ hm.ne']

/-- The actual ordinary kinetic projection annihilates a closed row span
if its shell threshold excludes each generating section. -/
theorem rowSpan_kineticProjection_zero {b : Radius} (p : Body.Calibration b)
    {c : Constants} (x : Realized c) {m : ℕ} {copy : Bool} {U S : Set ℝ}
    (hS : MeasurableSet S)
    (hs : ∀ {n : ℕ} {hard : Bool} {g : Space3 → Sector n} {w : Shell (n + 3)} {σ : Spins (n + 3)},
      Body.sectionWave p x (scale m) copy hard U g w σ ≠ 0 → (freeTotal c.hbar w).1 ∉ S)
    {v : x.H.E} (hv : v ∈ rowSpan x p m copy U) : x.F.energy.P S v = 0 := by
  let E : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  let V := {v : x.H.E | ∃ (n : ℕ) (g : Space3 → Sector n) (hard : Bool),
    (∀ k, k ≠ n + 3 → x.F.wave k v =ᵐ[volume] 0) ∧
    x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) copy hard U g}
  let P := x.F.energy.P S
  have hclosed : IsClosed {v : x.H.E | P v = 0} :=
    isClosed_eq P.continuous continuous_const
  change v ∈ closure (Submodule.span ℂ V : Set x.H.E) at hv
  apply closure_minimal _ hclosed hv
  change Submodule.span ℂ V ≤ LinearMap.ker P.toLinearMap
  apply Submodule.span_le.mpr
  rintro u ⟨n, g, hard, hz, hw⟩
  change x.F.energy.P S u = 0
  apply E.ext
  intro j
  change x.F.wave j (x.F.energy.P S u) =ᵐ[volume] x.F.wave j 0
  have hzero (j : ℕ) : x.F.wave j 0 =ᵐ[volume] 0 := by
    simpa only [E, zero_smul] using E.wave_smul j 0 u
  rw [x.F.totalEnergy S hS]
  have hp := x.F.particles (Prod.fst ⁻¹' S) (measurable_fst hS) j u
  by_cases hj : j = n + 3
  · subst j
    filter_upwards [hp, hw, hzero (n + 3)] with k hp hw h0
    rw [hp, hw, h0]
    by_cases hk : (freeTotal c.hbar k).1 ∈ S
    · rw [ite_eq_left (show freeTotal c.hbar k ∈ Prod.fst ⁻¹' S from hk)]
      funext σ
      exact not_not.mp (fun h => hs h hk)
    · exact ite_eq_right (show freeTotal c.hbar k ∉ Prod.fst ⁻¹' S from hk)
  · filter_upwards [hp, hz j hj, hzero j] with k hp hu h0
    simp only [hp, hu, h0, Pi.zero_apply, ite_self]

/-- At each sufficiently large row, a table filter below the scaled
threshold has zero overlap with the sharp upper kinetic event. -/
theorem eventually_rowSpan_sharp_cut_zero {b : Radius} (p : Body.Calibration b)
    {c : Constants} (x : Realized c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {copy : Bool} {U : Set ℝ} {u : ℝ}, U ⊆ Iic u →
      ∀ v ∈ rowSpan x p m copy U,
        x.F.energy.P {d | p.κ^(8/5:ℝ) * (d/c.mass)^(3/5:ℝ) > (1+ε)*u} v = 0 := by
  filter_upwards [eventually_section_sharp_price p x hε] with m hm
  intro copy U u hU v hv
  apply rowSpan_kineticProjection_zero p x _ _ hv
  · exact measurableSet_lt measurable_const (by fun_prop)
  · intro n hard g w σ h
    obtain ⟨e, he, hle⟩ := hm h
    have hPrice := hle.trans (mul_le_mul_of_nonneg_left (hU he) (by linarith only [hε]))
    intro hk
    change (1 + ε) * u < p.κ ^ (8/5:ℝ) * ((freeTotal c.hbar w).1 / c.mass) ^ (3/5:ℝ) at hk
    rw [freeEnergy_over_mass] at hk
    exact (not_lt_of_ge hPrice) hk

end QG.Scalar.Binding
