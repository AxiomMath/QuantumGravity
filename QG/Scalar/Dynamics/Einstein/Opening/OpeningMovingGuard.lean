import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSupport
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRadius

/-! The subtraction guards at the moving count allowance. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (nearBand)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_wave)
open QG.Scalar.Laboratory (newtonColourBand NewtonHitSupport)
open private outerDyadic outerVisibleCut outerVisible_le_total
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private hit_shell_count from QG.Scalar.Laboratory.Newton.Probes.NewtonHitSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The count allowance uses the stage at the smallest comparable dyad. -/
def openingGuardLoad (c : Constants) (W : Canonical.RadialDelay.Windows) (d : ℝ) : ℝ :=
  (W.stage (d / (8*c.mass)) : ℝ)^(5/8 : ℝ) * d^2

/-- The count allowance for fixing both subtraction guards. -/
def openingSubtractionLoad (c : Constants) (W : Canonical.RadialDelay.Windows) (d : ℝ) : ℝ :=
  (W.stage (d / (8*c.mass)) : ℝ)^(23/32 : ℝ) * d^2

-- The two thresholds in `newton_ray_eligible` allow the
-- quadratic count coefficient to vary with `B`.
private theorem opening_guard_eligible (c : Constants) (first : ℕ) {B K price : ℝ}
    (hK : 0 < K) (hFirst : outerDyadic first * 128 ≤ B)
    (hHidden : K * (128 : ℝ)^2 * 32 ≤ B) (hPrice : price < 1 / (256*K))
    {n : ℕ} (u : Shell n) (hEnergy : Body.energy c u ∈ Icc (B/16) (16*B))
    (hn : (n : ℝ) ≤ K*B^2) (hSoft : ∀ i, frequency c (u i) ≤ (Real.sqrt B)⁻¹) :
    outerSubtractionEligible c first B price u := by
  have hFirstOne : 1 ≤ outerDyadic first := one_le_pow₀ (by norm_num)
  have hB128 : 128 ≤ B := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hFirstOne (by norm_num : 0 ≤ (128 : ℝ))).trans hFirst
  have hBOne : 1 ≤ B := by linarith only [hB128]
  have hB : 0 < B := zero_lt_one.trans_le hBOne
  have hSoftOne : (Real.sqrt B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hBOne)
  have hCount : Body.energy c u ≤ (n : ℝ) := by
    unfold Body.energy
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hSoft i).trans hSoftOne
      _ = _ := by simp
  have hFive : 5 ≤ n := by
    exact_mod_cast (show (5 : ℝ) ≤ (n : ℝ) by linarith only [hB128, hEnergy.1, hCount])
  have hSmall : outerSmallSquare c B u = ∑ i : Fin n, frequency c (u i)^2 := by
    simp only [outerSmallSquare, hSoft, ite_true]
  have hSquare : (Body.energy c u)^2 ≤ (n : ℝ) * outerSmallSquare c B u := by
    rw [Body.energy, hSmall]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun i => frequency c (u i)))
  have hSquareNonneg : 0 ≤ outerSmallSquare c B u := by rw [hSmall]; positivity
  have hPriceLower : 1 / (256*K) ≤ outerSmallSquare c B u := calc
    _ = (B/16)^2 / (K*B^2) := by field_simp [hK.ne', hB.ne']; ring
    _ ≤ _ := by
      apply (div_le_iff₀ (mul_pos hK (pow_pos hB 2))).mpr
      rw [mul_comm]
      exact (pow_le_pow_left₀ (by positivity) hEnergy.1 2).trans
        (hSquare.trans (mul_le_mul_of_nonneg_right hn hSquareNonneg))
  obtain ⟨j, hUpper, hNext⟩ := exists_nat_pow_near
    (show 1 ≤ B/64 by linarith only [hB128]) (by norm_num : (1 : ℝ) < 2)
  change outerDyadic j ≤ B/64 at hUpper
  have hLower : B/128 ≤ outerDyadic j := by
    change B/128 ≤ (2 : ℝ)^j
    rw [pow_succ] at hNext
    linarith only [hNext]
  have hMono : StrictMono outerDyadic := fun _ _ h =>
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) h
  have hj : first ≤ j := hMono.le_iff_le.mp
    (((le_div_iff₀ (by norm_num : (0 : ℝ) < 128)).mpr hFirst).trans hLower)
  have hDyadOne : 1 ≤ outerDyadic j := one_le_pow₀ (by norm_num)
  have hCutNonneg : 0 ≤ outerVisibleCut j := by unfold outerVisibleCut; positivity
  have hCutBound : outerVisibleCut j ≤ ((B/128)^2)⁻¹ := by
    unfold outerVisibleCut
    apply inv_anti₀ (by positivity)
    exact (pow_le_pow_left₀ (by positivity) hLower 2).trans
      (pow_le_pow_right₀ hDyadOne (by decide))
  have hInvisible : (n : ℝ) * outerVisibleCut j ≤ B/32 := calc
    _ ≤ (K*B^2) * ((B/128)^2)⁻¹ := mul_le_mul hn hCutBound hCutNonneg (by positivity)
    _ = K * (128 : ℝ)^2 := by field_simp [hB.ne']
    _ ≤ _ := (le_div_iff₀ (by norm_num)).mpr hHidden
  have hTotal : Body.energy c u ≤
      rareReturn_outerVisibleEnergy c (outerVisibleCut j) u + (n : ℝ) * outerVisibleCut j := by
    unfold Body.energy rareReturn_outerVisibleEnergy
    calc
      _ ≤ ∑ i : Fin n, ((if outerVisibleCut j ≤ frequency c (u i) then frequency c (u i) else 0)
          + outerVisibleCut j) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with hi
        · exact le_add_of_nonneg_right hCutNonneg
        · simpa only [zero_add] using (le_of_not_ge hi)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  have hCandidate : outerVisibleEligible c first j u :=
    ⟨hj, by linarith only [hB, hUpper, hEnergy.1, hTotal, hInvisible]⟩
  obtain ⟨l, hSelected, -⟩ := outerVisibleSelected_exists c first u ⟨j, hCandidate⟩
  have hjl : j ≤ l := le_of_not_gt fun h => hSelected.2 j h hCandidate
  exact ⟨hFive, hPrice.trans_le hPriceLower, l, hSelected,
    hLower.trans (hMono.monotone hjl),
    (hSelected.1.2.trans (outerVisible_le_total c l u)).trans hEnergy.2⟩

private theorem opening_guard_stage_at (W : Canonical.RadialDelay.Windows)
    {p q : ℝ} (hpq : p < q) (hq : q ≤ 1) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ B : ℝ in atTop,
      let S := (W.stage B : ℝ)
      let cap := A * S^p
      0 < cap ∧ cap * (128 : ℝ)^2 * 32 ≤ B ∧ S^(-q) < 1 / (256 * cap) := by
  let C := A * (128 : ℝ)^2 * 32
  have hC : 0 < C := by dsimp only [C]; positivity
  have hStage : Tendsto (fun B => (W.stage B : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp W.unbounded
  have hShift : Tendsto (fun B : ℝ => 1+B) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have hLog := hShift.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < (4*C)⁻¹ by positivity))
  filter_upwards [W.slow, hStage.eventually_ge_atTop (1 : ℝ), hLog,
    eventually_ge_atTop (max 1 (2*C)),
    ((tendsto_rpow_atTop (sub_pos.mpr hpq)).comp hStage).eventually_gt_atTop (256*A)]
    with B hSlow hStageOne hLog hB hPower
  let S := (W.stage B : ℝ)
  let cap := A * S^p
  change 1 ≤ S at hStageOne
  have hS := zero_lt_one.trans_le hStageOne
  have hCap : 0 < cap := mul_pos hA (Real.rpow_pos_of_pos hS _)
  have hBOne : 1 ≤ B := (le_max_left _ _).trans hB
  have hBTwo : 2*C ≤ B := (le_max_right _ _).trans hB
  have hLogBound : Real.log (1+B) ≤ (4*C)⁻¹ * (1+B) :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1+B by linarith only [hBOne]), id_eq]
        using hLog)
  have hLinear : C*S ≤ B := calc
    _ ≤ C * (1 + Real.log (1+B)) := mul_le_mul_of_nonneg_left hSlow hC.le
    _ ≤ C * (1 + (4*C)⁻¹*(1+B)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hLogBound) hC.le
    _ = C + (1+B)/4 := by field_simp [hC.ne']
    _ ≤ _ := by linarith only [hBOne, hBTwo]
  refine ⟨hCap, ?_, ?_⟩
  · change cap * (128 : ℝ)^2 * 32 ≤ B
    calc
      _ = C*S^p := by dsimp only [cap, C]; ring
      _ ≤ C*S :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hStageOne (hpq.le.trans hq)) hC.le
      _ ≤ B := hLinear
  · change S^(-q) < 1 / (256*cap)
    rw [Real.rpow_neg hS.le, one_div,
      inv_lt_inv₀ (Real.rpow_pos_of_pos hS _) (by positivity : 0 < 256*cap)]
    calc
      _ = (256*A) * S^p := by dsimp only [cap]; ring
      _ < S^(q-p) * S^p := mul_lt_mul_of_pos_right hPower (Real.rpow_pos_of_pos hS _)
      _ = _ := by rw [← Real.rpow_add hS, sub_add_cancel]

private theorem opening_guard_stage (W : Canonical.RadialDelay.Windows) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ B : ℝ in atTop,
      let S := (W.stage B : ℝ)
      let cap := A * S^(23/32 : ℝ)
      0 < cap ∧ cap * (128 : ℝ)^2 * 32 ≤ B ∧ S^(-3/4 : ℝ) < 1 / (256 * cap) := by
  simpa only [neg_div] using
    opening_guard_stage_at W (by norm_num : (23/32 : ℝ) < 3/4) (by norm_num) hA

private theorem opening_guard_body (c : Constants) {d : ℝ} (hd : 0 ≤ d) {j n : ℕ}
    (hj : d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d) {u : Shell n}
    (hEnergy : (freeTotal c.hbar u).1 ∈ newtonColourBand d 10) :
    Body.energy c u ∈ Icc (r j / 16) (16*r j) := by
  have hm : 0 < c.mass := reached_prefix_mass_pos
  rw [reached_prefix_energy_eq] at hEnergy
  change d - 10*(d/1000) ≤ c.mass * Body.energy c u ∧
    c.mass * Body.energy c u ≤ d + 10*(d/1000) at hEnergy
  exact ⟨(mul_le_mul_iff_right₀ hm).mp (by linarith only [hd, hj.2, hEnergy.1]),
    (mul_le_mul_iff_right₀ hm).mp (by linarith only [hd, hj.1, hEnergy.2])⟩

private theorem opening_guard_shell_at (c : Constants) (visible : ℕ)
    (W : Canonical.RadialDelay.Windows) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
      ∀ {n : ℕ} (u : Shell n), (n : ℝ) ≤ K * ((W.stage (d / (8*c.mass)) : ℝ)^p * d^2) →
        (freeTotal c.hbar u).1 ∈ newtonColourBand d 10 →
        (∀ i, frequency c (u i) ≤ (Real.sqrt (8*d/c.mass))⁻¹) →
        outerSubtractionEligible c visible (r j) ((W.stage (r j) : ℝ)^(-q)) u ∧
          16 ≤ (trialActiveLegs (nearBand c j) u).card ∧
          (trialActiveLegs (nearBand c j) u).card ≤ ⌊(r j)^5⌋₊ := by
  have hm : 0 < c.mass := reached_prefix_mass_pos
  let A := K * (8*c.mass)^2
  have hA : 0 < A := by dsimp only [A]; positivity
  obtain ⟨B₀, hStage⟩ := eventually_atTop.mp (opening_guard_stage_at W hpq hq hA)
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (8*(c.mass*B₀)),
    eventually_ge_atTop (8*(c.mass*512)),
    eventually_ge_atTop (8*(c.mass*(outerDyadic visible*128)))] with d hd hLarge hHit hFirst
  intro j hj n u hn hEnergy hSoft
  have hB : B₀ ≤ r j :=
    (mul_le_mul_iff_right₀ hm).mp (by linarith only [hLarge, hj.1])
  have hFirstDyad : outerDyadic visible * 128 ≤ r j :=
    (mul_le_mul_iff_right₀ hm).mp (by linarith only [hFirst, hj.1])
  have hHitDyad : 512 ≤ r j :=
    (mul_le_mul_iff_right₀ hm).mp (by linarith only [hHit, hj.1])
  let cap := A * (W.stage (r j) : ℝ)^p
  obtain ⟨hCap, hHidden, hPrice⟩ := hStage (r j) hB
  have hScale : d ≤ (8*c.mass) * r j := by linarith only [hj.1]
  have hStageArg : d/(8*c.mass) ≤ r j := (div_le_iff₀' (by positivity)).mpr hScale
  have hStagePower : (W.stage (d/(8*c.mass)) : ℝ)^p ≤ (W.stage (r j) : ℝ)^p :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast W.increasing hStageArg) hp
  have hCount : (n : ℝ) ≤ cap * (r j)^2 := calc
    _ ≤ K * ((W.stage (d / (8*c.mass)) : ℝ)^p * d^2) := hn
    _ ≤ K * ((W.stage (r j) : ℝ)^p * ((8*c.mass)*r j)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hStagePower
        (pow_le_pow_left₀ hd hScale 2) (sq_nonneg d) (by positivity)) hK.le
    _ = _ := by dsimp only [cap, A]; ring
  have hFrequency : (Real.sqrt (8*d/c.mass))⁻¹ ≤ (Real.sqrt (r j))⁻¹ := by
    apply inv_anti₀ (Real.sqrt_pos.2 (show 0 < r j by linarith only [hHitDyad]))
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hm).2 (by simpa only [mul_comm] using hj.2))
  have hDyadSoft (i : Fin n) := (hSoft i).trans hFrequency
  have hBody := opening_guard_body c hd hj hEnergy
  have hCapDyad : cap ≤ r j :=
    (show cap ≤ cap * (128 : ℝ)^2 * 32 by nlinarith only [show 0 ≤ cap from hCap.le]).trans hHidden
  exact ⟨opening_guard_eligible c visible hCap hFirstDyad hHidden hPrice u hBody hCount hDyadSoft,
    hit_shell_count c j hHitDyad hCapDyad u hCount hBody.1 hDyadSoft⟩

/-- A sufficiently large soft shell at the moving count allowance clears the
stronger small-square threshold and has the required number of near-band legs. -/
theorem opening_guard_shell (c : Constants) (visible : ℕ) (W : Canonical.RadialDelay.Windows)
    {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
      ∀ {n : ℕ} (u : Shell n), (n : ℝ) ≤ K * openingGuardLoad c W d →
        (freeTotal c.hbar u).1 ∈ newtonColourBand d 10 →
        (∀ i, frequency c (u i) ≤ (Real.sqrt (8*d/c.mass))⁻¹) →
        outerSubtractionEligible c visible (r j) ((W.stage (r j) : ℝ)^(-2/3 : ℝ)) u ∧
          16 ≤ (trialActiveLegs (nearBand c j) u).card ∧
          (trialActiveLegs (nearBand c j) u).card ≤ ⌊(r j)^5⌋₊ := by
  simpa only [openingGuardLoad, neg_div] using opening_guard_shell_at c visible W
    (by norm_num : (0 : ℝ) ≤ 5/8) (by norm_num : (5/8 : ℝ) < 2/3) (by norm_num) hK

/-- On each comparable moving dyad, both installed guards fix the soft
entrance column and its nonzero waves satisfy the near-band count test. -/
theorem opening_moving_guard (c : Constants) (visible : ℕ) (W : Canonical.RadialDelay.Windows)
    {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
      ∀ {N : ℕ} {v : completedHilbert.E}, (N : ℝ) ≤ K * openingSubtractionLoad c W d →
        finiteCount (base c) N v → (base c).F.energy.P (newtonColourBand d 10) v = v →
        (∀ n, ∀ᵐ u ∂volume, completedSectors.wave n v u ≠ 0 →
          ∀ i, frequency c (u i) ≤ (Real.sqrt (8*d/c.mass))⁻¹) →
        outerSubtractionProjection completedSectors c visible (r j) ((W.stage (r j) : ℝ)^(-3/4 : ℝ)) v = v ∧
          middle c visible (fun i => W.stage (r i)) j v = v ∧ NewtonHitSupport c j v := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), opening_guard_shell_at c visible W
    (by norm_num : (0 : ℝ) ≤ 23/32) (by norm_num : (23/32 : ℝ) < 3/4) (by norm_num) hK]
    with d hd hShell
  intro j hj N v hN hv hFix hSoft
  let stage (i : ℕ) := W.stage (r i)
  let price := (stage j : ℝ)^(-3/4 : ℝ)
  have hOn (n : ℕ) : ∀ᵐ u ∂volume, completedSectors.wave n v u ≠ 0 →
      (outerSubtractionEligible c visible (r j) price u ∧ Body.energy c u ∈ Icc (r j/16) (16*r j)) ∧
        16 ≤ (trialActiveLegs (nearBand c j) u).card ∧
        (trialActiveLegs (nearBand c j) u).card ≤ ⌊(r j)^5⌋₊ := by
    by_cases hn : n ≤ N
    · have hCount : (n : ℝ) ≤ K * openingSubtractionLoad c W d :=
        (show (n : ℝ) ≤ N by exact_mod_cast hn).trans hN
      have hWave := energy_wave (base c)
        (show MeasurableSet (newtonColourBand d 10) from measurableSet_Icc) n v
      rw [hFix] at hWave
      filter_upwards [hWave, hSoft n] with u hWave hSoft
      intro hNonzero
      have hEnergy : (freeTotal c.hbar u).1 ∈ newtonColourBand d 10 := by
        by_contra h
        exact hNonzero (hWave.trans (ite_eq_right h))
      obtain ⟨hEligible, hHits⟩ := hShell j hj u hCount hEnergy (hSoft hNonzero)
      have hPrice : outerSubtractionEligible c visible (r j) price u := by
        simpa only [price, stage, neg_div] using hEligible
      exact ⟨⟨hPrice, opening_guard_body c hd hj hEnergy⟩, hHits⟩
    · filter_upwards [(finiteCount_iff (x := base c) N v).mp hv n (Nat.lt_of_not_ge hn)]
        with u hu hNonzero
      exact (hNonzero hu).elim
  refine ⟨?_, ?_, fun n => (hOn n).mono fun _ h hu => (h hu).2⟩
  · apply completedSectors.ext
    intro n
    filter_upwards [(outerSubtractionObservable c visible (r j) price).spectral_event
      completedSectors {1} (measurableSet_singleton 1) n v, hOn n] with u hGuard hOn
    refine hGuard.trans ?_
    rw [outerSubtraction_mem]
    by_cases h : completedSectors.wave n v u = 0
    · rw [h, ite_self]
    · exact ite_eq_left (hOn h).1.1
  · apply completedSectors.ext
    intro n
    filter_upwards [middle_wave c visible stage j n v, hOn n] with u hMiddle hOn
    refine hMiddle.trans ?_
    by_cases h : completedSectors.wave n v u = 0
    · rw [h, ite_self]
    · exact ite_eq_left (hOn h).1

end QG.Scalar.Dynamics.Einstein
