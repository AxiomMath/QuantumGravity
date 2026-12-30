import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardSupport
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredBoundedUpper

/-! The actual upper radial prefix reduces to the installed insertion on the strict square cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Canonical.RadialDelay Canonical.CellRegion
open Fields Scattering QG.Spectral
open private softGuard_window softGuard_active softGuard_wave_support from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardSupport
open private delay_stage_sqrt_bound from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper
open private outgoing_high_fit_no_reserve outgoing_high_three_empty
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingHighFitSupport

variable {c : Constants} {x : Realized c} {factors : Factors x}
  {pack : Packets x} {collision : CollisionData}

set_option maxHeartbeats 1300000 in
/-- The strict dimensionless square cap simultaneously excludes the pulse
windows, the active fit and reserve, and the three-sector exchange.
The same exclusions hold on the free-energy graph image. -/
theorem softGuard_upperPrefix (R : RadialProduct.Data pack collision factors)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {v : x.H.E}, x.F.energy.P (Icc (c.mass*R.M.B) (c.mass*L^3)) v = v →
      QG.Scalar.Integration.SquareCap x (Real.sqrt (δ/(1+(R.d.windows.stage (L^5) : ℝ)))) v →
      factors.radial v = R.upper.insert.run 1 v ∧
        ∀ {y : x.H.E}, Graph x.F.energy.operator v y →
          factors.radial y = R.upper.insert.run 1 y := by
  let a := R.V.blocks.a
  have ha : 0 < a := R.upper.fit.region.a_pos
  let δ := min 1 (min ((R.M.B/16)^2) (a/16))
  have hB : 0 < R.M.B := R.M.low
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left ..
  have hδB : δ ≤ (R.M.B/16)^2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδa : δ ≤ a/16 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C, hC, hStage⟩ := delay_stage_sqrt_bound R.d.windows
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C^2),
    eventually_ge_atTop (2/a)] with L hL hCL hLa
  intro v hv hs
  let E := x.F.energy
  let I := Icc (c.mass*R.M.B) (c.mass*L^3)
  let q := δ/(1+(R.d.windows.stage (L^5) : ℝ))
  let b := Real.sqrt δ
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hqδ : q ≤ δ := div_le_self hδ.le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hbB : 8*b < R.M.B := by
    have h := Real.sqrt_le_sqrt hδB
    rw [Real.sqrt_sq (by positivity : 0 ≤ R.M.B/16)] at h
    dsimp only [b]
    linarith
  have hCpow : C^2 ≤ L^8 := by
    apply hCL.trans
    simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ (8 : ℕ))
  have hScale : 2*L^3/a ≤ L^5 := by
    have h : L ≤ L^2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ (2 : ℕ))
    calc
      _ = (2/a)*L^3 := by ring
      _ ≤ L^2*L^3 := mul_le_mul_of_nonneg_right (hLa.trans h) (by positivity)
      _ = _ := by ring
  have hSupportV := softGuard_wave_support S hF hv hq hs
  have hFix (z : x.H.E) (hz : E.P I z = z)
      (hSupport : ∀ n, ∀ᵐ k ∂volume, S.wave n z k ≠ 0 →
        R.M.B ≤ energy c k ∧ energy c k ≤ L^3 ∧ ∑ i, (legEnergy c (k i))^2 < q) :
      factors.radial z = R.upper.insert.run 1 z := by
    have hLeg {n : ℕ} {k : Shell n} (hSquare : ∑ i, (legEnergy c (k i))^2 < q)
        (i : Fin n) : legEnergy c (k i) ≤ b := by
      have hh : (legEnergy c (k i))^2 ≤ b^2 := by
        rw [Real.sq_sqrt hδ.le]
        exact (Finset.single_le_sum (fun l _ => sq_nonneg (legEnergy c (k l)))
          (Finset.mem_univ i)).trans (hSquare.le.trans hqδ)
      exact (sq_le_sq₀ (legEnergy_nonneg c (k i)) hb).1 hh
    have hPulse := rareReturn_outgoing_pulse_fixes_off_windows R.pulse (v := z) (by
      intro n
      rw [hF]
      filter_upwards [hSupport n] with k hk hw
      by_contra hn
      exact softGuard_window R.d.windows hC hStage hL hCpow hδ₁ (hk hn).2.1 (hk hn).2.2 hw)
    let Fit := R.upper.fit
    have hZero (n : ℕ) : S.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
      simpa using S.wave_smul n (0 : ℂ) z
    have hActive : Fit.region.active z = 0 := by
      apply S.ext
      intro n
      have hw := Fit.region.wave n z
      rw [hF] at hw
      change S.wave n (Fit.region.active z) =ᵐ[volume] (fun k =>
        if k ∈ activeSet c R.d.windows Fit.region.profiles a Fit.region.carrierStart R.V.blocks.trialPower n
        then S.wave n z k else 0) at hw
      filter_upwards [hw, hSupport n, hZero n] with k hw hs h0
      rw [hw, h0]
      split
      · rename_i hIn
        by_contra hn
        exact softGuard_active R.d.windows Fit.region.profiles ha Fit.region.stage_min hScale hδa
          (hs hn).2.1 (hs hn).2.2 hIn
      · rfl
    have hX : Fit.X z = 0 := by
      apply S.ext
      intro n
      have hw := Fit.union n z
      rw [hF] at hw
      change S.wave n (Fit.X z) =ᵐ[volume] (fun k =>
        if UpperClock.freeReserve c R.V.blocks k then S.wave n z k
        else S.wave n (Fit.region.active z) k) at hw
      filter_upwards [hw, hSupport n, hZero n] with k hw hs h0
      rw [hw, hActive]
      split
      · rename_i hIn
        rw [h0]
        by_contra hn
        obtain ⟨j, _, _, hj⟩ := hIn
        exact outgoing_high_fit_no_reserve (hbB.trans_le (hs hn).1)
          (hLeg (hs hn).2.2) (R.V.blocks.d j) hj
      · rfl
    have hFit : Fit.map z = z := by simpa only [hX, sub_zero] using Fit.support z
    have hThree := outgoing_high_three_empty S hF hb
      (fun n => (hSupport n).mono fun _ hs hn => ⟨hbB.trans_le (hs hn).1, hLeg (hs hn).2.2⟩)
    have hSwap := rareReturn_outgoing_high_frame_swap_fixes R.upper.frame hX hThree
    have hOutside : E.P (Ioo 0 (c.mass*R.M.B))ᶜ z = z := by
      nth_rw 1 [← hz]
      change (E.P (Ioo 0 (c.mass*R.M.B))ᶜ * E.P I) z = z
      rw [← E.inter _ _ measurableSet_Ioo.compl measurableSet_Icc,
        inter_eq_right.mpr (show I ⊆ (Ioo 0 (c.mass*R.M.B))ᶜ from fun _ h he => h.1.not_gt he.2), hz]
    obtain ⟨hShift, hInsert⟩ := R.lowOutside z
    rw [hOutside] at hShift hInsert
    have hLower : R.low.apply z = z := by
      change R.low.insert.run 1 (R.low.shift.run 1 z) = z
      rw [hShift, hInsert]
    rw [R.product, hPulse, hFit, hLower, hSwap]
  refine ⟨hFix v hv hSupportV, fun {y} hy => ?_⟩
  have hyCap : E.P I y = y := by
    have hp := projectionGraph (show MeasurableSet I from measurableSet_Icc) freqMeas hy
    rw [show E.P I v = v from hv] at hp
    exact graphUnique hp hy
  have hyS : Graph ((S.fock c.hbar).energy.mult freq) v y := by rwa [← hF]
  apply hFix y hyCap
  intro n
  filter_upwards [hSupportV n, (S.energy_graph (hbar := c.hbar) freqMeas v y).mp hyS n] with k hs hk hn
  apply hs
  intro hvZero
  exact hn (by rw [hk, hvZero, smul_zero])

/-- On the strict square cap the graph defect is the actual upper insertion
defect, with the uniform inverse-occupation price of the registered gain. -/
theorem softGuard_upperDefect (R : RadialProduct.Data pack collision factors)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (gain : RareReturnUpperInsertionGain R S) :
    ∃ δ > (0 : ℝ), ∀ m : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {v y : x.H.E}, x.F.energy.P (Icc (c.mass*R.M.B) (c.mass*L^3)) v = v →
      QG.Scalar.Integration.SquareCap x (Real.sqrt (δ/(1+(R.d.windows.stage (L^5) : ℝ)))) v →
      Graph x.F.energy.operator v y →
      ∃ e, Graph x.F.energy.operator (factors.radial v) (factors.radial y + e) ∧
        ‖e‖ ≤ K*‖closingInverseNumber S c.hbar m v‖ := by
  obtain ⟨δ, hδ, hPrefix⟩ := softGuard_upperPrefix R S hF
  refine ⟨δ, hδ, fun m => ?_⟩
  obtain ⟨K, hK, hGain⟩ := gain m
  refine ⟨K, hK, ?_⟩
  filter_upwards [hPrefix] with L hL
  intro v y hv hs hy
  obtain ⟨e, he, hn⟩ := hGain hv hy
  obtain ⟨hV, hY⟩ := hL hv hs
  rw [hV, hY hy]
  exact ⟨e, he, hn⟩

end QG.Scalar.Dynamics.Radiation
