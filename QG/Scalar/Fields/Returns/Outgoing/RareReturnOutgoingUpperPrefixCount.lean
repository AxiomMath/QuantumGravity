import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper

/-! Removing the bounded upper pulse and exchange by occupation, with the
fitted source projection retained as the separate physical condition. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Canonical.RadialDelay Scattering QG.Spectral
open private delay_stage_sqrt_bound delay_window_count
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper
open private energy_bounded_wave from QG.Boson.JointFlight

variable {c : Constants} {x : Realized c} {factors : Factors x}
  {pack : Packets x} {collision : CollisionData}

set_option maxHeartbeats 1400000 in
/-- On a capped upper graph, large ordinary occupation removes the
signed pulse and the three-particle exchange target. Outside the
actual fitted source the radial map reduces to the original insertion
on both entries of the graph. -/
theorem rareReturn_outgoing_upper_prefix_of_count
    (R : RadialProduct.Data pack collision factors) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) :
    ∃ C > (0 : ℝ), ∀ {a : ℝ} {v y : x.H.E},
      x.F.energy.P (Icc (c.mass*R.M.B) (c.mass*a)) v = v →
      x.F.number.P (Ioi (max 3 (C^2*a^4))) v = v → R.upper.fit.X v = 0 →
      Graph x.F.energy.operator v y →
      factors.radial v = R.upper.insert.run 1 v ∧ factors.radial y = R.upper.insert.run 1 y := by
  obtain ⟨C, hC, hStage⟩ := delay_stage_sqrt_bound R.d.windows
  refine ⟨C, hC, ?_⟩
  intro a v y hv hN hX hy
  let E := x.F.energy
  let cap := Icc (c.mass*R.M.B) (c.mass*a)
  let K := max 3 (C^2*a^4)
  have hCap : MeasurableSet cap := measurableSet_Icc
  have hyCap : E.P cap y = y := by
    have hp := projectionGraph hCap freqMeas hy
    rw [show E.P cap v = v from hv] at hp
    exact graphUnique hp hy
  have hyS : Graph ((S.fock c.hbar).energy.mult freq) v y := by rwa [← hF]
  have hEnergy (n : ℕ) := (S.energy_graph (hbar := c.hbar) freqMeas v y).mp hyS n
  have hZero (n : ℕ) : S.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa using S.wave_smul n (0 : ℂ) v
  have hCount (z : x.H.E) (hz : x.F.number.P (Ioi K) z = z) {n : ℕ} (hn : (n : ℝ) ≤ K) :
      S.wave n z =ᵐ[volume] 0 := by
    have hw := x.F.count (Ioi K) measurableSet_Ioi n z
    rw [hz, hF] at hw
    change S.wave n z =ᵐ[volume] (fun k => if (n : ℝ) ∈ Ioi K then S.wave n z k else 0) at hw
    filter_upwards [hw] with k hk
    change S.wave n z k = 0
    simpa only [mem_Ioi, not_lt.mpr hn, ite_false] using hk
  have hSupportV : ∀ n : ℕ, (n : ℝ) ≤ K → S.wave n v =ᵐ[volume] 0 :=
    fun _ hn => hCount v hN hn
  have hSupportY (n : ℕ) (hn : (n : ℝ) ≤ K) : S.wave n y =ᵐ[volume] 0 := by
    filter_upwards [hSupportV n hn, hEnergy n] with k hk he
    change S.wave n v k = 0 at hk
    change S.wave n y k = 0
    rw [he, hk, smul_zero]
  let Fit := R.upper.fit
  have hFitWave (n : ℕ) (z : x.H.E) :
      S.wave n (Fit.X z) =ᵐ[volume] fun k =>
        if UpperClock.freeReserve c R.V.blocks k ∨ k ∈ CellRegion.activeSet c R.d.windows
          Fit.region.profiles R.V.blocks.a Fit.region.carrierStart R.V.blocks.trialPower n
        then S.wave n z k else 0 := by
    classical
    have hW := Fit.union n z
    have hW' := Fit.region.wave n z
    rw [hF] at hW hW'
    change S.wave n (Fit.X z) =ᵐ[volume] fun k =>
      if UpperClock.freeReserve c R.V.blocks k then S.wave n z k else S.wave n (Fit.region.active z) k at hW
    change S.wave n (Fit.region.active z) =ᵐ[volume] fun k =>
      if k ∈ CellRegion.activeSet c R.d.windows Fit.region.profiles R.V.blocks.a
        Fit.region.carrierStart R.V.blocks.trialPower n then S.wave n z k else 0 at hW'
    filter_upwards [hW, hW'] with k hk hk'
    rw [hk, hk']
    by_cases h : UpperClock.freeReserve c R.V.blocks k <;> simp [h]
  have hyX : Fit.X y = 0 := by
    apply S.ext
    intro n
    have hvX := hFitWave n v
    rw [show Fit.X v = 0 from hX] at hvX
    filter_upwards [hvX, hFitWave n y, hEnergy n, hZero n] with k hvy hyw he h0
    change S.wave n 0 k = 0 at h0
    rw [h0] at hvy ⊢
    rw [hyw]
    split <;> rename_i hk
    · rw [ite_eq_left hk] at hvy
      rw [he, ← hvy, smul_zero]
    · rfl
  have hFix (z : x.H.E) (hz : E.P cap z = z) (hzX : Fit.X z = 0)
      (hzCount : ∀ n : ℕ, (n : ℝ) ≤ K → S.wave n z =ᵐ[volume] 0) :
      factors.radial z = R.upper.insert.run 1 z := by
    have hPulse := rareReturn_outgoing_pulse_fixes_off_windows R.pulse (v := z) (by
      intro n
      have hW := energy_bounded_wave S (h := c.hbar) (indBB hCap) n z
      rw [boundedInd _ hCap, ← hF, hz] at hW
      by_cases hSmall : (n : ℝ) ≤ K
      · rw [hF]
        exact (hzCount n hSmall).mono (fun _ hk _ => hk)
      · rw [hF]
        filter_upwards [hW] with k hk hw
        change S.wave n z k = 0
        by_contra hNonzero
        have hIn : (freeTotal c.hbar k).1 ∈ cap := by
          by_contra hOut
          apply hNonzero
          rw [hk]
          simp only [ind, indicator_of_notMem hOut, zero_smul]
        have hUpper : energy c k ≤ a := (div_le_iff₀ (planck_pos c)).mpr (by
          simpa only [mul_comm] using hIn.2)
        exact hSmall ((delay_window_count R.d.windows hC hStage hw hUpper).trans (le_max_right _ _)))
    have hFit : Fit.map z = z := by simpa only [hzX, sub_zero] using Fit.support z
    have hThree : CellFrame.numberAt x 3 z = 0 := by
      apply S.ext
      intro n
      have hW := x.F.count ({(3 : ℝ)} : Set ℝ) (measurableSet_singleton _) n z
      change x.F.wave n (CellFrame.numberAt x 3 z) =ᵐ[volume] _ at hW
      rw [hF] at hW
      change S.wave n (CellFrame.numberAt x 3 z) =ᵐ[volume] (fun k =>
        if (n : ℝ) ∈ ({3} : Set ℝ) then S.wave n z k else 0) at hW
      by_cases hn : (n : ℝ) = 3
      · have hSmall : (n : ℝ) ≤ K := hn.le.trans (le_max_left _ _)
        filter_upwards [hW, hzCount n hSmall, hZero n] with k hw hk h0
        change S.wave n z k = 0 at hk
        simp only [hw, mem_singleton_iff, hn, ite_true, hk]
        exact h0.symm
      · filter_upwards [hW, hZero n] with k hw h0
        simp only [hw, mem_singleton_iff, hn, ite_false]
        exact h0.symm
    have hSwap := rareReturn_outgoing_high_frame_swap_fixes R.upper.frame hzX hThree
    have hOutside : E.P (Ioo 0 (c.mass*R.M.B))ᶜ z = z := calc
      _ = E.P (Ioo 0 (c.mass*R.M.B))ᶜ (E.P cap z) :=
        congrArg (E.P (Ioo 0 (c.mass*R.M.B))ᶜ) hz.symm
      _ = E.P cap z := by
        change (E.P (Ioo 0 (c.mass*R.M.B))ᶜ * E.P cap) z = E.P cap z
        rw [← E.inter _ _ measurableSet_Ioo.compl hCap,
          inter_eq_right.mpr (show cap ⊆ (Ioo 0 (c.mass*R.M.B))ᶜ from fun _ h g => h.1.not_gt g.2)]
      _ = z := hz
    obtain ⟨hShift, hInsert⟩ := R.lowOutside z
    rw [hOutside] at hShift hInsert
    have hLower : R.low.apply z = z := by
      change R.low.insert.run 1 (R.low.shift.run 1 z) = z
      rw [hShift, hInsert]
    rw [R.product, hPulse, hFit, hLower, hSwap]
  exact ⟨hFix v hv hX hSupportV, hFix y hyCap hyX hSupportY⟩


end QG.Scalar.Fields
