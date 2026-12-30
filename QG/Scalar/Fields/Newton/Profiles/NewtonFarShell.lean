import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellOperator

/-! The trial shells away from the incident energy band. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering QG.Spectral

set_option autoImplicit false

/-- At most five dyadic trial shells can meet the closed incident band.
The part of the trial interaction outside these shells is controlled
by the free graph vector on the complement of the band. -/
theorem newton_far_shell {H : Hilbert} {E : Spectrum H} {a ζ : ℝ} {C : ℕ → Op H}
    (D : TrialShellBounds E C a ζ) {t : ℝ} (ht : 0 < t) :
    ∃ I : Finset ℕ, I.card ≤ 5 ∧
      (∀ j, j ∈ I ↔ t / 4 ≤ a * (2 : ℝ) ^ j ∧ a * (2 : ℝ) ^ j ≤ 4 * t) ∧
      ∀ {v w : H.E}, Graph E.operator v w →
        ‖(∑' j, C j v) - ∑ j ∈ I, C j v‖ ≤ ζ * ‖w - E.P (Icc (t / 2) (2 * t)) w‖ := by
  classical
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4 * t / a) (by norm_num : (1 : ℝ) < 2)
  have hN' : 4 * t < a * (2 : ℝ) ^ N := by
    rw [mul_comm a]
    exact (div_lt_iff₀ D.scale_pos).mp hN
  let I := (Finset.range N).filter fun j => t / 4 ≤ a * (2 : ℝ) ^ j ∧
    a * (2 : ℝ) ^ j ≤ 4 * t
  have hI (j : ℕ) : j ∈ I ↔ t / 4 ≤ a * (2 : ℝ) ^ j ∧ a * (2 : ℝ) ^ j ≤ 4 * t := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨And.right, fun hj => ⟨?_, hj⟩⟩
    by_contra! hNj
    have hPower : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hNj
    exact hN'.not_ge ((mul_le_mul_of_nonneg_left hPower D.scale_pos.le).trans hj.2)
  have hCard : I.card ≤ 5 := by
    by_cases hNonempty : I.Nonempty
    · let k := I.min' hNonempty
      have hk := (hI k).mp (I.min'_mem hNonempty)
      have hSpan : I ⊆ Finset.Icc k (k + 4) := by
        intro j hj
        refine Finset.mem_Icc.mpr ⟨I.min'_le j hj, ?_⟩
        by_contra! hFar
        have hjUpper := ((hI j).mp hj).2
        have hPower : (2 : ℝ) ^ (k + 5) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hSpread : 32 * (a * (2 : ℝ) ^ k) ≤ a * (2 : ℝ) ^ j := calc
          _ = a * (2 : ℝ) ^ (k + 5) := by
            rw [pow_add, show (2 : ℝ) ^ 5 = 32 by norm_num]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hPower D.scale_pos.le
        nlinarith only [hSpread, hk.1, hjUpper, ht]
      have hCount := Finset.card_le_card hSpan
      rw [Nat.card_Icc] at hCount
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNonempty]
      simp
  refine ⟨I, hCard, hI, ?_⟩
  intro v w hv
  let B := Icc (t / 2) (2 * t)
  let P := E.P B
  let far (j : ℕ) : Op H := if j ∈ I then 0 else C j
  have hBand : MeasurableSet B := measurableSet_Icc
  have hProj : Graph E.operator (P v) (P w) := by
    change Graph (E.mult freq) (E.P B v) (E.P B w)
    rw [← boundedInd E hBand]
    exact boundedPreserves freqMeas (indBB hBand) hv
  have hOff : Graph E.operator (v - P v) (w - P w) :=
    graphMem.mpr (E.operator.graph.sub_mem (graphMem.mp hv) (graphMem.mp hProj))
  have hDisjoint (j : ℕ) (hj : j ∉ I) : trialShell a j ∩ B = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr (fun e he => hj ((hI j).mpr ?_))
    have hShellLower : a * (2 : ℝ) ^ j / 2 ≤ e := he.1.1
    have hShellUpper : e ≤ 2 * a * (2 : ℝ) ^ j := he.1.2
    have hBandLower : t / 2 ≤ e := he.2.1
    have hBandUpper : e ≤ 2 * t := he.2.2
    exact ⟨by nlinarith only [hShellUpper, hBandLower],
      by linarith only [hShellLower, hBandUpper]⟩
  have hEmpty : E.P (∅ : Set ℝ) = 0 := by
    ext u : 1
    exact (lawZero E MeasurableSet.empty u).mp measure_empty
  have hKill (j : ℕ) (hj : j ∉ I) : C j * P = 0 := calc
    _ = (C j * E.P (trialShell a j)) * P := by rw [(D.support j).2]
    _ = _ := by
      change (C j * E.P (trialShell a j)) * E.P B = 0
      rw [mul_assoc, ← E.inter _ _ (show MeasurableSet (trialShell a j) from measurableSet_Icc)
        hBand, hDisjoint j hj, hEmpty, mul_zero]
  have hFarSupport (j : ℕ) :
      E.P (trialShell a j) * far j = far j ∧ far j * E.P (trialShell a j) = far j := by
    by_cases hj : j ∈ I
    · simp [far, hj]
    · simpa only [far, ite_eq_right hj] using D.support j
  have hFarPrice (j : ℕ) : ‖far j‖ ≤ ζ * a * (2 : ℝ) ^ j / 6 := by
    have hζ := D.price_nonneg
    have ha := D.scale_pos
    by_cases hj : j ∈ I
    · simp only [far, ite_eq_left hj, norm_zero]
      positivity
    · simpa only [far, ite_eq_right hj] using D.price j
  have hTail := (trialShellSum_relative D.scale_pos D.price_nonneg E far hFarSupport hFarPrice hOff).2
  have hSum := D.summable (⟨v, hv.choose⟩ : E.operator.domain)
  have hSplit : (∑' j, C j v) - ∑ j ∈ I, C j v = ∑' j, far j (v - P v) := by
    change Summable (fun j => C j v) at hSum
    rw [← hSum.sum_add_tsum_subtype_compl I, add_sub_cancel_left]
    change (∑' j : ↥((I : Set ℕ)ᶜ), C j v) = _
    rw [tsum_subtype (I : Set ℕ)ᶜ (fun j => C j v)]
    apply tsum_congr
    intro j
    by_cases hj : j ∈ I
    · simp [Set.indicator, far, hj]
    · have hZero : C j (P v) = 0 := DFunLike.congr_fun (hKill j hj) v
      simp [Set.indicator, far, hj, map_sub, hZero]
  rw [hSplit]
  exact hTail

end QG.Scalar.Fields
