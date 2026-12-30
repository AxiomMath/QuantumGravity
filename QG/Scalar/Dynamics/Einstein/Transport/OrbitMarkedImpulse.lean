import QG.Scalar.Geometry.Spacetime.Restart
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry

/-! Uniform broad-entry estimates for the impulses of marked histories. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Boson.Labels Radiation
open private weighted_amplitude_norm_continuous from QG.Boson.LabelBounds
open private prefixAt_eq from QG.Scalar.Geometry.Spacetime.Restart
open private broad_energy_amplitude from QG.Scalar.Dynamics.Radiation.Trials.LargeBroadShearIntervals

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private theorem marked_impulse_compact_labels {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {U : Set History} {d h : ℕ → History}
    (hU : Canonical.GoodFamily e U) (hd : ∀ n, d n ∈ U)
    (hm : ∀ n, Mark (d n) (h n)) (i : ℕ) :
    ∃ K : Set Label, IsCompact K ∧ ∀ n, ((h n)[i]?.getD (0, 0)).1 ∈ K := by
  have hShape : ∃ N : ℕ, ∃ A : Set (Fin N → Label × ℝ), IsCompact A ∧ U = List.ofFn '' A := by
    rcases hU with hCompact | ⟨d₀, _, rfl⟩
    · exact hCompact.1
    · refine ⟨d₀.length, {fun j => d₀[j]}, isCompact_singleton, ?_⟩
      rw [image_singleton]
      exact congrArg (fun a : History => ({a} : Set History)) (List.ofFn_getElem (xs := d₀)).symm
  obtain ⟨N, A, hA, hShape⟩ := hShape
  let K : Set Label := insert 0 (⋃ j : Fin N, (fun a : Fin N → Label × ℝ => (a j).1) '' A)
  have hK : IsCompact K :=
    (isCompact_iUnion fun j : Fin N => hA.image (continuous_apply j).fst).insert 0
  have hMem (n : ℕ) {p : Label × ℝ} (hp : p ∈ d n) : p.1 ∈ K := by
    have hn := hd n
    rw [hShape] at hn
    obtain ⟨a, ha, hEq⟩ := hn
    rw [← hEq] at hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨j, mem_image_of_mem _ ha⟩)
  refine ⟨K, hK, fun n => ?_⟩
  by_cases hi : i < (h n).length
  · let p : Label × ℝ := (h n)[i]'hi
    have hp : p ∈ h n := List.getElem_mem hi
    have hLabel : ((h n)[i]?.getD (0, 0)).1 = p.1 := by simp [p, hi]
    rw [hLabel]
    rcases hm n with hEmpty | ⟨j, hj, s, _, hMark⟩
    · simp [hEmpty] at hi
    rw [hMark, prefixAt_eq (d n) hj s] at hp
    rcases List.mem_append.mp hp with hTake | hLast
    · exact hMem n (List.mem_of_mem_take hTake)
    · rw [congrArg Prod.fst (List.mem_singleton.mp hLast)]
      exact hMem n (p := (d n)[j]) (List.getElem_mem hj)
  · have hZero : (0 : Label) ∈ K := mem_insert _ _
    simpa only [List.getElem?_eq_none (le_of_not_gt hi), Option.getD_none] using hZero

private theorem compact_label_energy_sup (c : Constants) {K : Set Label} (hK : IsCompact K) :
    ∃ D ≥ (0 : ℝ), ∀ z ∈ K, ∀ k i, ‖toEnergy c (amplitude c.hbar z) k i‖ ≤ D := by
  let P (z : Label) (i : Component) :=
    SchwartzMap.seminorm ℝ 1 0 (transformSchwartz (sliceComponent i z.1)) +
    SchwartzMap.seminorm ℝ 0 0 (transformSchwartz (sliceComponent i z.2))
  have hP (i : Component) : Continuous (fun z => P z i) := by
    apply Continuous.add
    · exact ((schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm (1, 0)).comp
        (transformSchwartz.continuous.comp ((sliceComponent i).continuous.comp continuous_fst))
    · exact ((schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm (0, 0)).comp
        (transformSchwartz.continuous.comp ((sliceComponent i).continuous.comp continuous_snd))
  have hNonneg (z : Label) (i : Component) : 0 ≤ P z i :=
    add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  obtain ⟨D, hD⟩ := (hK.image (continuous_finsetSum _ fun i _ => hP i)).bddAbove
  refine ⟨max 0 D, le_max_left _ _, fun z hz k i => ?_⟩
  have hSum : P z i ≤ max 0 D :=
    (Finset.single_le_sum (fun j _ => hNonneg z j) (Finset.mem_univ i)).trans
      ((hD (mem_image_of_mem _ hz)).trans (le_max_right _ _))
  refine le_trans ?_ hSum
  by_cases hk : k = 0
  · subst k
    simp only [toEnergy, weightedAmp, norm_zero, mul_zero, Real.sqrt_zero, zero_smul, Pi.zero_apply]
    exact hNonneg z i
  have ht : 0 < c.hbar * ‖k‖ := mul_pos c.quantum (norm_pos_iff.mpr hk)
  have hRatio : Real.sqrt (c.hbar * ‖k‖) / Real.sqrt (2 * c.hbar * ‖k‖) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by linarith only [ht] : 0 < 2 * c.hbar * ‖k‖))]
    exact Real.sqrt_le_sqrt (by linarith only [ht])
  simp only [toEnergy, weightedAmp, amplitude, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_div, Complex.norm_real]
  rw [mul_div_left_comm]
  have hNum : ‖(‖k‖ : ℂ) * fourierSlice z.1 k i + Complex.I * fourierSlice z.2 k i‖ ≤ P z i := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k), Complex.norm_I,
      one_mul, fourierSlice_component, P]
    exact add_le_add (by simpa only [pow_one, norm_iteratedFDeriv_zero] using
      SchwartzMap.le_seminorm ℝ 1 0 (transformSchwartz (sliceComponent i z.1)) k)
      (SchwartzMap.norm_le_seminorm ℝ _ _)
  exact (mul_le_of_le_one_right (norm_nonneg _) hRatio).trans hNum

/-- The impulse selected from a marked history has uniform broad-entry
bounds at unit strength, with the absent impulse represented by zero. -/
theorem orbit_marked_impulses {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {U : Set History} {L : ℕ → ℝ} {d h : ℕ → History} (hU : Canonical.GoodFamily e U)
    (hL : Tendsto L atTop atTop) (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n))
    (i : ℕ) : BroadEntry c L (fun _ => 1) (fun n => amplitude c.hbar ((h n)[i]?.getD (0, 0)).1) := by
  let z (n : ℕ) : Label := ((h n)[i]?.getD (0, 0)).1
  obtain ⟨K, hK, hz⟩ := marked_impulse_compact_labels hU hd hm i
  have hValid (n : ℕ) := amplitude_valid c.quantum (z n)
  have hWeighted (n m : ℕ) := weighted_amplitude_valid m c.quantum (z n)
  refine ⟨⟨hValid, hWeighted, ?_⟩, ?_⟩
  · intro m
    obtain ⟨D, hD⟩ := (hK.image (weighted_amplitude_norm_continuous m c.quantum)).bddAbove
    refine ⟨max 0 D, le_max_left _ _, Eventually.of_forall fun n => ?_⟩
    rw [abs_one, mul_one]
    exact (hD (mem_image_of_mem _ (hz n))).trans (le_max_right _ _)
  · obtain ⟨D, hD, hSup⟩ := compact_label_energy_sup c hK
    refine ⟨D, hD, ?_⟩
    filter_upwards [hL.eventually (opening_interval_norm c), hL.eventually_ge_atTop 1]
      with n hInterval hOne lo hi hlo hOrder hHi hWidth
    have hy := broad_energy_amplitude c (hValid n) (hWeighted n 1)
    have hNorm := hInterval lo hi hlo hOrder hHi hWidth hy hD
      (ae_of_all _ fun k _ j => hSup (z n) (hz n) k j)
    refine hNorm.trans ?_
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)) hD

end QG.Scalar.Dynamics.Einstein
