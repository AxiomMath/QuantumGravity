import QG.Scalar.Fields.Probes.Moments.ResponseSpinShell
import QG.Scalar.Fields.Probes.Moments.ResponseEmissionMaxTT
import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceClockSpectrum
import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceWindow
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalAllowedSamples

/-! Physical shell predicates for the first probe, with the original clock and ordinary dyads. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Spectral
open QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (clockParticles carrierE goodClock clockGroup)

namespace QG.Scalar.Fields

set_option autoImplicit false

open private measurable_frequencyAt measurable_carrierEnergy measurable_clockParticles from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceWindow
open private clockCharge clockCharge_perm clockCharge_update_tt from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceClockSpectrum

open private clock_map filtered_card from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalAllowedSamples

private theorem update_tt_scalar_iff {n : ℕ} (j : Spins n) (i l : Fin n) (p q : Fin 3) :
    Function.update j i (tt p q) l = sc ↔ Function.update j i (tt 0 0) l = sc := by
  by_cases h : l = i
  · subst l
    simp [tt, sc]
  · simp [Function.update_of_ne h]

private theorem goodClock_measurable (c : Constants) (R : ℝ) {n : ℕ} (j : Spins n) :
    Measurable (fun k : Shell n => goodClock c R k j) :=
  (measurable_of_countable (fun I : Finset (Fin n) =>
    (I.filter fun i => j i ≠ sc).card = 16 ∧ (I.filter fun i => j i = sc).card ≤ 1)).comp
      (measurable_clockParticles c R j)

private theorem goodClock_perm (c : Constants) (R : ℝ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (k : Shell n) (j : Spins n) :
    goodClock c R (k ∘ π) (j ∘ π) ↔ goodClock c R k j := by
  let I := clockParticles c R (k ∘ π) (j ∘ π)
  let J := clockParticles c R k j
  have h := clock_map (c := c) R k j π
  have ht : (I.filter fun l => j (π l) ≠ sc).card = (J.filter fun l => j l ≠ sc).card :=
    filtered_card π I J h _ _ (fun _ => Iff.rfl)
  have hs : (I.filter fun l => j (π l) = sc).card = (J.filter fun l => j l = sc).card :=
    filtered_card π I J h _ _ (fun _ => Iff.rfl)
  change ((I.filter fun l => j (π l) ≠ sc).card = 16 ∧
      (I.filter fun l => j (π l) = sc).card ≤ 1) ↔
    ((J.filter fun l => j l ≠ sc).card = 16 ∧ (J.filter fun l => j l = sc).card ≤ 1)
  rw [ht, hs]

private theorem goodClock_update (c : Constants) (R : ℝ) {n : ℕ}
    (k : Shell n) (j : Spins n) (i : Fin n) (p q : Fin 3) :
    goodClock c R k (Function.update j i (tt p q)) ↔
      goodClock c R k (Function.update j i (tt 0 0)) := by
  let I := clockParticles c R k (Function.update j i (tt 0 0))
  have he : clockParticles c R k (Function.update j i (tt p q)) = I := by
    unfold I clockParticles
    apply Finset.filter_congr
    intro l _
    unfold clockGroup
    simp_rw [Ne, update_tt_scalar_iff j i _ p q]
  have ht : (I.filter fun l => Function.update j i (tt p q) l ≠ sc) =
      (I.filter fun l => Function.update j i (tt 0 0) l ≠ sc) :=
    Finset.filter_congr fun l _ => not_congr (update_tt_scalar_iff j i l p q)
  have hs : (I.filter fun l => Function.update j i (tt p q) l = sc) =
      (I.filter fun l => Function.update j i (tt 0 0) l = sc) :=
    Finset.filter_congr fun l _ => update_tt_scalar_iff j i l p q
  unfold goodClock
  rw [he]
  change ((I.filter fun l => Function.update j i (tt p q) l ≠ sc).card = 16 ∧
      (I.filter fun l => Function.update j i (tt p q) l = sc).card ≤ 1) ↔
    ((I.filter fun l => Function.update j i (tt 0 0) l ≠ sc).card = 16 ∧
      (I.filter fun l => Function.update j i (tt 0 0) l = sc).card ≤ 1)
  rw [ht, hs]

private theorem maxTT_measurable (c : Constants) {I : Set ℝ} (hI : MeasurableSet I)
    {n : ℕ} (j : Spins n) : MeasurableSet {k : Shell n | ResponseMaxTTIn c I k j} := by
  have hEq : {k : Shell n | ResponseMaxTTIn c I k j} = ⋃ i : Fin n,
      ({k : Shell n | j i ≠ sc} ∩ ((fun k => frequency c (k i)) ⁻¹' I ∩
        ⋂ l : Fin n, ({k | j l = sc} ∪ {k | frequency c (k l) ≤ frequency c (k i)}))) := by
    ext k
    simp only [ResponseMaxTTIn, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
      mem_iInter, mem_union]
    constructor
    · rintro ⟨i, hi, hI, hMax⟩
      exact ⟨i, hi, hI, fun l => or_iff_not_imp_left.mpr (hMax l)⟩
    · rintro ⟨i, hi, hI, hMax⟩
      exact ⟨i, hi, hI, fun l => or_iff_not_imp_left.mp (hMax l)⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun i =>
    (measurable_const (a := j i ≠ sc)).setOf.inter ((hI.preimage (measurable_frequencyAt c i)).inter
      (MeasurableSet.iInter fun l => ((measurable_const (a := j l = sc)).setOf).union
        (measurableSet_le (measurable_frequencyAt c l) (measurable_frequencyAt c i))))

private theorem maxTT_perm (c : Constants) (I : Set ℝ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (k : Shell n) (j : Spins n) :
    ResponseMaxTTIn c I (k ∘ π) (j ∘ π) ↔ ResponseMaxTTIn c I k j := by
  constructor
  · rintro ⟨i, hi, hI, hm⟩
    refine ⟨π i, hi, hI, fun l hl => ?_⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      hm (π.symm l) (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hl)
  · rintro ⟨i, hi, hI, hm⟩
    refine ⟨π.symm i, ?_, ?_, fun l hl => ?_⟩
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hI
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hm (π l) hl

private theorem maxTT_update (c : Constants) (I : Set ℝ) {n : ℕ}
    (k : Shell n) (j : Spins n) (i : Fin n) (p q : Fin 3) :
    ResponseMaxTTIn c I k (Function.update j i (tt p q)) ↔
      ResponseMaxTTIn c I k (Function.update j i (tt 0 0)) := by
  unfold ResponseMaxTTIn
  simp_rw [Ne, update_tt_scalar_iff j i _ p q]

private theorem energy_measurable (c : Constants) (n : ℕ) :
    Measurable (fun k : Shell n => Body.energy c k) :=
  Finset.measurable_sum _ (fun i _ => measurable_frequencyAt c i)

private theorem energy_perm (c : Constants) {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Shell n) :
    Body.energy c (k ∘ π) = Body.energy c k :=
  Equiv.sum_comp π (fun i => frequency c (k i))

/-- The rest energy in the same frequency units as the clock and the paper's ordinary dyad. -/
def responseRestEnergy (c : Constants) (R : ℝ) {n : ℕ} (k : Shell n) (j : Spins n) : ℝ :=
  ∑ i ∈ (clockParticles c R k j)ᶜ, frequency c (k i)

private theorem rest_eq (c : Constants) (R : ℝ) {n : ℕ} (k : Shell n) (j : Spins n) :
    responseRestEnergy c R k j = Body.energy c k - carrierE c R k j := by
  have h := Finset.sum_compl_add_sum (clockParticles c R k j) (fun i => frequency c (k i))
  exact eq_sub_of_add_eq h

private theorem rest_measurable (c : Constants) (R : ℝ) {n : ℕ} (j : Spins n) :
    Measurable (fun k : Shell n => responseRestEnergy c R k j) := by
  simp_rw [rest_eq]
  exact (energy_measurable c n).sub (measurable_carrierEnergy c R j)

private theorem rest_perm (c : Constants) (R : ℝ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (k : Shell n) (j : Spins n) :
    responseRestEnergy c R (k ∘ π) (j ∘ π) = responseRestEnergy c R k j := by
  simp only [rest_eq, energy_perm]
  exact congrArg (fun a => Body.energy c k - a.1) (clockCharge_perm c R π k j)

private theorem rest_update (c : Constants) (R : ℝ) {n : ℕ}
    (k : Shell n) (j : Spins n) (i : Fin n) (p q : Fin 3) :
    responseRestEnergy c R k (Function.update j i (tt p q)) =
      responseRestEnergy c R k (Function.update j i (tt 0 0)) := by
  simp only [rest_eq]
  exact congrArg (fun a => Body.energy c k - a.1) (clockCharge_update_tt c R k j i p q 0 0)

/-- Every positive rest energy has a unique half-open dyad at a fixed clock scale. -/
theorem responseRestEnergy_dyad (c : Constants) (R : ℝ) {n : ℕ} (k : Shell n) (j : Spins n)
    (h : 0 < responseRestEnergy c R k j) :
    ∃! i : ℤ, responseRestEnergy c R k j ∈ Ico ((2 : ℝ) ^ i) (2 * (2 : ℝ) ^ i) := by
  have hTop (i : ℤ) : 2 * (2 : ℝ) ^ i = (2 : ℝ) ^ (i + 1) := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  simp_rw [hTop]
  obtain ⟨i, hi⟩ := exists_mem_Ico_zpow h (by norm_num : (1 : ℝ) < 2)
  refine ⟨i, hi, fun l hl => ?_⟩
  by_contra! hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (not_lt_of_ge ((zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show l + 1 ≤ i by omega)).trans hi.1)) hl.2
  · exact (not_lt_of_ge ((zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show i + 1 ≤ l by omega)).trans hl.1)) hi.2

/-- One label for each of the two old increases and each carrying row.
The first index is its original price index. The second is the ordinary dyad. -/
abbrev ResponseRetainedRow := Fin 3 × ℕ × ℤ

/-- The two central-band sums read all particles in physical frequency units. -/
def responseBandSums (c : Constants) (I : Set ℝ) {n : ℕ} (k : Shell n) : ℝ × ℝ :=
  (∑ i, if frequency c (k i) ∈ I then 0 else frequency c (k i),
   ∑ i, if frequency c (k i) ∈ I then frequency c (k i) ^ 2 else 0)

private theorem bandSums_measurable (c : Constants) {I : Set ℝ} (hI : MeasurableSet I) (n : ℕ) :
    Measurable (fun k : Shell n => responseBandSums c I k) := by
  apply Measurable.prodMk
  · exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (hI.preimage (measurable_frequencyAt c i)) measurable_const
        (measurable_frequencyAt c i)
  · exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (hI.preimage (measurable_frequencyAt c i))
        ((measurable_frequencyAt c i).pow_const 2) measurable_const

private theorem bandSums_perm (c : Constants) (I : Set ℝ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (k : Shell n) : responseBandSums c I (k ∘ π) = responseBandSums c I k := by
  apply Prod.ext
  · exact Equiv.sum_comp π (fun i => if frequency c (k i) ∈ I then 0 else frequency c (k i))
  · exact Equiv.sum_comp π (fun i => if frequency c (k i) ∈ I then frequency c (k i) ^ 2 else 0)

private def centralBand (C d : ℝ) : Set ℝ :=
  Icc (d ^ (-49 / 200 : ℝ) / C) (C * d ^ (-29 / 200 : ℝ))

private def filling (C d : ℝ) (b : ℝ × ℝ) : Prop :=
  b.1 ≤ C * d ^ (79 / 100 : ℝ) ∧ b.2 ≤ C * d ^ (17 / 20 : ℝ)

private def ttWindow (C R : ℝ) : Set ℝ :=
  Icc (R / Real.sqrt (Real.log R) / C) (C * (R / Real.sqrt (Real.log R)))

private def hardEnergy (c : Constants) {n : ℕ} (I : Finset (Fin n)) (k : Shell n) : ℝ :=
  ∑ i ∈ I, frequency c (k i)

/-- The old hard-patch enclosure keeps five or six scalar legs with the
original hard-group fractions, and bounds the total remaining energy. -/
def responseOldHardTest (c : Constants) (C d : ℝ) {n : ℕ} (k : Shell n) (j : Spins n) : Prop :=
  ∃ I : Finset (Fin n), (I.card = 5 ∨ I.card = 6) ∧
    (∀ i ∈ I, j i = sc ∧ frequency c (k i) ∈
      Ioo ((1 / 10 : ℝ) * hardEnergy c I k) ((6 / 25 : ℝ) * hardEnergy c I k)) ∧
    Body.energy c k - hardEnergy c I k ≤ C * d ^ (2 / 5 : ℝ)

private theorem oldHard_measurable (c : Constants) (C d : ℝ) {n : ℕ} (j : Spins n) :
    MeasurableSet {k : Shell n | responseOldHardTest c C d k j} := by
  have hEq : {k : Shell n | responseOldHardTest c C d k j} =
      ⋃ I : Finset (Fin n), ({k : Shell n | I.card = 5 ∨ I.card = 6} ∩
        ((⋂ i : I, {k : Shell n | j i = sc ∧ frequency c (k i) ∈
          Ioo ((1 / 10 : ℝ) * hardEnergy c I k) ((6 / 25 : ℝ) * hardEnergy c I k)}) ∩
         {k | Body.energy c k - hardEnergy c I k ≤ C * d ^ (2 / 5 : ℝ)})) := by
    ext k
    simp only [responseOldHardTest, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter,
      Subtype.forall]
  rw [hEq]
  refine MeasurableSet.iUnion fun I => (measurable_const (a := I.card = 5 ∨ I.card = 6)).setOf.inter ?_
  have hH : Measurable (hardEnergy c I) :=
    Finset.measurable_sum _ (fun i _ => measurable_frequencyAt c i)
  refine (MeasurableSet.iInter fun i : I => ?_).inter
    (measurableSet_le ((energy_measurable c n).sub hH) measurable_const)
  have hf := measurable_frequencyAt c i.val
  exact (measurable_const.and
    ((measurableSet_lt (hH.const_mul (1 / 10)) hf).mem.and
      (measurableSet_lt hf (hH.const_mul (6 / 25))).mem)).setOf

private theorem oldHard_perm (c : Constants) (C d : ℝ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (k : Shell n) (j : Spins n) :
    responseOldHardTest c C d (k ∘ π) (j ∘ π) ↔ responseOldHardTest c C d k j := by
  have forward (ρ : Equiv.Perm (Fin n)) (k' : Shell n) (j' : Spins n)
      (h : responseOldHardTest c C d (k' ∘ ρ) (j' ∘ ρ)) :
      responseOldHardTest c C d k' j' := by
    obtain ⟨I, hc, legs, hr⟩ := h
    have he : hardEnergy c (I.map ρ.toEmbedding) k' = hardEnergy c I (k' ∘ ρ) := by
      unfold hardEnergy
      rw [Finset.sum_map]
      rfl
    refine ⟨I.map ρ.toEmbedding, by simpa only [Finset.card_map] using hc, ?_, ?_⟩
    · intro i hi
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hi
      rw [he]
      exact legs l hl
    · rw [he, ← energy_perm c ρ k']
      exact hr
  constructor
  · exact forward π k j
  · intro h
    apply forward π.symm (k ∘ π) (j ∘ π)
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using h

private theorem oldHard_update (c : Constants) (C d : ℝ) {n : ℕ}
    (k : Shell n) (j : Spins n) (i : Fin n) (p q : Fin 3) :
    responseOldHardTest c C d k (Function.update j i (tt p q)) ↔
      responseOldHardTest c C d k (Function.update j i (tt 0 0)) := by
  unfold responseOldHardTest
  simp_rw [update_tt_scalar_iff j i _ p q]

/-- The old hard enclosure also reads the supplied installed patch tests.
The central-band enclosure and the carrying tests are explicit. -/
def responseRetainedTest (c : Constants) (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (a : ResponseRetainedRow) {n : ℕ} (k : Shell n) (j : Spins n) : Prop :=
  let R := r a.2.1
  let d : ℝ := 2 ^ a.2.2
  let band := filling C d (responseBandSums c (centralBand C d) k)
  R₀ ≤ R ∧
    if a.1 = 2 then
      1 < R ∧ d ^ (3 / 5 : ℝ) ≤ C * R ∧ R ≤ C * d ^ (2 / 3 : ℝ) ∧
      goodClock c R k j ∧ responseRestEnergy c R k j ∈ Ico d (2 * d) ∧
      ResponseMaxTTIn c (ttWindow C R) k j ∧ band
    else
      d / C ≤ R ^ (5 / 3 : ℝ) ∧ R ^ (5 / 3 : ℝ) ≤ C * d ∧
      Body.energy c k ∈ Icc (d / C) (C * d) ∧
      ¬ ResponseMaxTTIn c (Ioi (d ^ (3 / 20 : ℝ))) k j ∧
      (band ∨ (responseOldHardTest c C d k j ∧ patch.value k j a))

private theorem retained_measurable (c : Constants) (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (a : ResponseRetainedRow) {n : ℕ} (j : Spins n) :
    MeasurableSet {k : Shell n | responseRetainedTest c C R₀ patch a k j} := by
  let R := r a.2.1
  let d : ℝ := 2 ^ a.2.2
  have hB := bandSums_measurable c (measurableSet_Icc (a := d ^ (-49 / 200 : ℝ) / C)
    (b := C * d ^ (-29 / 200 : ℝ))) n
  have hFill : Measurable (fun k : Shell n =>
      filling C d (responseBandSums c (centralBand C d) k)) :=
    (measurableSet_le hB.fst measurable_const).mem.and (measurableSet_le hB.snd measurable_const).mem
  have hPatch : Measurable (fun k : Shell n => patch.value k j a) :=
    (measurable_pi_apply a).comp (patch.measurable j)
  apply Measurable.setOf
  unfold responseRetainedTest
  by_cases h : a.1 = 2
  · simp only [h, ite_true]
    exact measurable_const.and (measurable_const.and (measurable_const.and
      (measurable_const.and ((goodClock_measurable c R j).and
        ((measurableSet_Ico.preimage (rest_measurable c R j)).mem.and
          ((maxTT_measurable c measurableSet_Icc j).mem.and hFill))))))
  · simp only [h, ite_false]
    exact measurable_const.and (measurable_const.and (measurable_const.and
      ((measurableSet_Icc.preimage (energy_measurable c n)).mem.and
        ((maxTT_measurable c measurableSet_Ioi j).compl.mem.and (hFill.or ((oldHard_measurable c C d j).mem.and hPatch))))))

private theorem retained_perm (c : Constants) (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (a : ResponseRetainedRow) {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Shell n) (j : Spins n) :
    responseRetainedTest c C R₀ patch a (k ∘ π) (j ∘ π) ↔
      responseRetainedTest c C R₀ patch a k j := by
  simp only [responseRetainedTest, bandSums_perm, goodClock_perm, rest_perm, maxTT_perm, energy_perm, oldHard_perm, patch.perm]

private theorem retained_update (c : Constants) (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (a : ResponseRetainedRow) {n : ℕ} (k : Shell n) (j : Spins n) (i : Fin n) (p q : Fin 3) :
    responseRetainedTest c C R₀ patch a k (Function.update j i (tt p q)) ↔
      responseRetainedTest c C R₀ patch a k (Function.update j i (tt 0 0)) := by
  simp only [responseRetainedTest, goodClock_update, rest_update, maxTT_update, oldHard_update, patch.tt]

/-- The ordinary graph coordinate is the original total-energy spectral coordinate.
The other coordinates record each candidate retained mask independently. -/
def responseRetainedObservable (c : Constants) (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop)) :
    SpinShellObservable (ℝ × (ResponseRetainedRow → Prop)) where
  value k j := ((freeTotal c.hbar k).1, fun a => responseRetainedTest c C R₀ patch a k j)
  measurable := fun j =>
    (by
      simp only [freeTotal_time]
      exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i).norm :
        Measurable (fun k => (freeTotal c.hbar k).1)).prodMk
      (Measurable.of_eval fun a => (retained_measurable c C R₀ patch a j).mem)
  perm := fun π k j => by
    apply Prod.ext
    · simp only [freeTotal_time, Function.comp_apply]
      exact Equiv.sum_comp π (fun i => c.hbar * ‖k i‖)
    · exact funext fun a => propext (retained_perm c C R₀ patch a π k j)
  tt := fun k j i p q => Prod.ext rfl (funext fun a =>
    propext (retained_update c C R₀ patch a k j i p q))

end QG.Scalar.Fields
