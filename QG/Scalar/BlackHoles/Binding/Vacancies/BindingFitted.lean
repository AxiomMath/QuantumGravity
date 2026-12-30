import QG.Canonical.UpperClock
import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

/-! The fitted upper comparison on the physical high-strip vacancy spaces. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges
open QG.Canonical.RadialDelay (UpperMesh Design legEnergy)
open QG.Canonical.UpperClock (Fit freeReserve)
open scoped Classical

namespace QG.Scalar.Binding

open QG.Canonical
open private freeTotal_eq_mass_mul mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

private theorem fitted_energy_eq_body (c : Constants) {n : ℕ} (k : Shell n) :
    RadialDelay.energy c k = Body.energy c k := by
  rw [RadialDelay.energy, freeTotal_eq_mass_mul, mul_div_cancel_left₀ _ (mass_pos (c := c)).ne']

private theorem fitted_legEnergy_eq_frequency (c : Constants) (p : Space3) :
    legEnergy c p = frequency c p := by
  simpa only [RadialDelay.energy, QG.Boson.freeTotal_time, Body.energy,
    Fin.sum_univ_one, legEnergy] using fitted_energy_eq_body c (fun _ : Fin 1 => p)

private theorem fitted_legEnergy_gt_fraction {c : Constants} {n : ℕ}
    {k : Shell n} {σ : Spins n} (hE : 0 < Body.energy c k) (h : scalarLegs c k σ)
    (j : Fin n) :
    Body.energy c k / 10 < legEnergy c (k j) := by
  rw [fitted_legEnergy_eq_frequency]
  have hleg : (1 / 10 : ℝ) < frequency c (k j) / Body.energy c k := (h j).2.1
  have hlt := (lt_div_iff₀ hE).mp hleg
  linarith only [hlt]

private theorem fitted_not_freeReserve {c : Constants} {M : UpperMesh}
    (C : Canonical.CellReserve.Blocks M) {n : ℕ} {k : Shell n} {σ : Spins n}
    (hn : 4 < n) (hE : 0 < Body.energy c k) (h : scalarLegs c k σ) :
    ¬freeReserve c C k := by
  rintro ⟨j, _, _, hfour | ⟨m, hm, _, hcard, hsum, _⟩⟩
  · omega
  let tiny := Finset.univ.filter fun l : Fin n => legEnergy c (k l) < (C.d j)^(-4 : ℤ)
  have ht : 0 < tiny.card := by
    change tiny.card = m at hcard
    rw [hcard]
    omega
  obtain ⟨l, hl⟩ := Finset.card_pos.mp ht
  have hle : legEnergy c (k l) ≤ ∑ b ∈ tiny, legEnergy c (k b) :=
    Finset.single_le_sum (fun b _ => div_nonneg (mul_nonneg c.quantum.le (norm_nonneg (k b)))
      (mass_pos (c := c)).le) hl
  change (∑ b ∈ tiny, legEnergy c (k b)) < RadialDelay.energy c k / 100 at hsum
  rw [fitted_energy_eq_body] at hsum
  have hlo := fitted_legEnergy_gt_fraction hE h l
  linarith only [hlo, hle, hsum, hE]

private theorem fitted_not_active {c : Constants} {x : Realized c}
    {M : UpperMesh} {ϑ : Canonical.LogMass.Cutoff}
    {d : Design c M} {V : Canonical.CellReserve.Data x M ϑ} (F : Fit d V)
    {R : ℝ} (hslow : ∀ r ≥ R, (d.windows.stage r : ℝ) ≤ 1 + Real.log (1 + r))
    {n : ℕ} {k : Shell n} {σ : Spins n}
    (hE : 20 ≤ Body.energy c k) (hER : 2 * V.blocks.a * R ≤ Body.energy c k)
    (h : scalarLegs c k σ) :
    k ∉ CellRegion.activeSet c d.windows F.region.profiles V.blocks.a
      F.region.carrierStart V.blocks.trialPower n := by
  rintro ⟨i, _, hi⟩
  let r := CellRegion.scale i
  let j := d.windows.stage r
  have hr₁ : 1 ≤ r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have ha : 0 < V.blocks.a := F.region.a_pos
  have hRange : RadialDelay.energy c k / r ≤ 2 * V.blocks.a := hi.2.2.2.1.2
  have hUpper := (div_le_iff₀ hr).mp hRange
  rw [fitted_energy_eq_body] at hUpper
  have hR : R ≤ r := le_of_mul_le_mul_left (hER.trans hUpper) (by positivity)
  have hStage : (j : ℝ) ≤ 1 + r := by
    have hs := hslow r hR
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + r by positivity)
    change (j : ℝ) ≤ 1 + Real.log (1 + r) at hs
    linarith only [hs, hlog]
  have hLambda (l : Fin n) : F.region.profiles.lambda j (CellRegion.omega c r (k l)) = 0 := by
    by_contra hn
    have hs := F.region.profiles.lambdaSupport j (F.region.stage_min r hr) (subset_tsupport _ hn)
    have hω : CellRegion.omega c r (k l) < (j : ℝ) := hs.2
    change r * frequency c (k l) < (j : ℝ) at hω
    rw [← fitted_legEnergy_eq_frequency] at hω
    have hleg := fitted_legEnergy_gt_fraction (show 0 < Body.energy c k by linarith only [hE]) h l
    have htwo : 2 < legEnergy c (k l) := by linarith only [hleg, hE]
    have hlarge := mul_lt_mul_of_pos_left htwo hr
    linarith only [hlarge, hr₁, hStage, hω]
  have hU : CellRegion.U c F.region.profiles j r k = 0 := by
    unfold CellRegion.U CellRegion.weightedEnergy
    simp only [hLambda, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Finset.sum_const_zero, zero_div]
  have hmin : V.blocks.a / 8 ≤ CellRegion.U c F.region.profiles j r k := hi.2.2.2.2.1
  rw [hU] at hmin
  linarith only [ha, hmin]

private theorem fitted_vacancy_wave {c : Constants} {x : Realized c} {I : Set ℝ}
    (U : Vacancy x I) {v : x.H.E} (hv : U.reads v) (n : ℕ) :
    ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      4 < n ∧ Body.energy c k ∈ I ∧ scalarLegs c k σ := by
  by_cases h₅ : n = 5
  · subst n
    filter_upwards [hv.2.1] with k hk σ hn
    exact ⟨by decide, (hk σ hn).1, (hk σ hn).2.2.2⟩
  by_cases h₆ : n = 6
  · subst n
    filter_upwards [hv.2.2] with k hk σ hn
    exact ⟨by decide, (hk σ hn).1, (hk σ hn).2.2.2⟩
  filter_upwards [hv.1 n h₅ h₆] with k hk σ hn
  exact (hn (congrFun hk σ)).elim

/-- On every sufficiently high integer strip, the physical vacancy spaces
are killed by the fitted upper projection and fixed by the fitted map.
The onset is uniform over the patches and the vectors they read. -/
theorem bindingFitted_eventually_fixes_vacancy {c : Constants} {x : Realized c}
    {M : UpperMesh} {ϑ : Canonical.LogMass.Cutoff}
    {d : Design c M} {V : Canonical.CellReserve.Data x M ϑ} (F : Fit d V) :
    ∀ᶠ i : ℕ in atTop, ∀ (U : Vacancy x (stripWindow i)) (v : x.H.E),
      U.reads v → F.X v = 0 ∧ F.map v = v := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp d.windows.slow
  obtain ⟨i₀, hi₀⟩ := exists_nat_ge (max (20 : ℝ) (2 * V.blocks.a * R))
  filter_upwards [eventually_ge_atTop i₀] with i hi U v hv
  have hfloor : max (20 : ℝ) (2 * V.blocks.a * R) ≤ (i : ℝ) :=
    hi₀.trans (Nat.cast_le.mpr hi)
  have hz : F.X v = 0 := by
    apply QG.Boson.wave_eq_zero x.F
    intro n
    filter_upwards [F.union n v, F.region.wave n v, fitted_vacancy_wave U hv n]
      with k hX hA hk
    change x.F.wave n (F.X v) k = (if freeReserve c V.blocks k then
      x.F.wave n v k else x.F.wave n (F.region.active v) k) at hX
    change x.F.wave n (F.region.active v) k = (if k ∈ CellRegion.activeSet c d.windows
      F.region.profiles V.blocks.a F.region.carrierStart V.blocks.trialPower n then
      x.F.wave n v k else 0) at hA
    rw [hX, hA]
    funext σ
    by_cases hne : x.F.wave n v k σ = 0
    · split_ifs <;> simp only [hne, Pi.zero_apply]
    · obtain ⟨hn, hI, hlegs⟩ := hk σ hne
      have hE : (i : ℝ) ≤ Body.energy c k := hI.1
      have h20 := (le_max_left _ _).trans (hfloor.trans hE)
      have hlarge := (le_max_right _ _).trans (hfloor.trans hE)
      simp only [ite_eq_right (fitted_not_freeReserve V.blocks hn (by linarith only [h20]) hlegs),
        ite_eq_right (fitted_not_active F hR h20 hlarge hlegs), Pi.zero_apply]
  exact ⟨hz, by simpa only [hz, sub_zero] using F.support v⟩

end QG.Scalar.Binding
