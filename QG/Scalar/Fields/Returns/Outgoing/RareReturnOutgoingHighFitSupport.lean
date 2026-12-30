import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingHighNumber
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma

/-! The original fitted identification fixes sufficiently soft bounded-energy inputs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Canonical.CellRegion Canonical.RadialDelay Scattering QG.Spectral
open private omega_eq_scale_legEnergy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma
open private energy_bounded_wave from QG.Boson.JointFlight

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}

private theorem outgoing_high_fit_no_reserve {n : ℕ} {k : Shell n} {b : ℝ}
    (hLow : 8*b < energy c k) (hLeg : ∀ i, legEnergy c (k i) ≤ b)
    (d : ℝ) : ¬CellRegion.reserve c d k := by
  intro hRes
  rcases hRes with hFour | ⟨m, hCount, _, hTiny, _, hHard⟩
  · have hSum : energy c k ≤ (n : ℝ)*b := by
      unfold energy legEnergy at *
      rw [freeTotal_time, Finset.sum_div]
      calc
        _ ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun i _ => hLeg i
        _ = _ := by simp [mul_comm]
    have hb : 0 ≤ b := (legEnergy_nonneg c (k ⟨0, by omega⟩)).trans (hLeg ⟨0, by omega⟩)
    have hn : (n : ℝ) = 4 := by exact_mod_cast hFour
    linarith [mul_le_mul_of_nonneg_right hn.le hb]
  · have hAll : ∀ i : Fin n, i ∈ Finset.univ.filter
        (fun l => legEnergy c (k l) < d ^ (-4 : ℤ)) := by
      intro i
      by_contra hi
      have hFast := (hHard i hi).1
      linarith [hLeg i]
    have hEq : Finset.univ.filter (fun l : Fin n => legEnergy c (k l) < d ^ (-4 : ℤ)) =
        Finset.univ := Finset.eq_univ_of_forall hAll
    rw [hEq, Finset.card_univ, Fintype.card_fin] at hTiny
    omega

private theorem outgoing_high_fit_no_active (W : Windows) (F : Profiles) {a A b start : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r)
    (hGuard : 2*(W.stage (2*A/a) : ℝ)*(2*A/a)*b ≤ 1)
    {n : ℕ} {k : Shell n} (hUpper : energy c k ≤ A) (hLeg : ∀ i, legEnergy c (k i) ≤ b)
    (p : ℕ) : k ∉ activeSet c W F a start p n := by
  rintro ⟨i, _, hDyad⟩
  let r := scale i
  let j := W.stage r
  have hr : 0 < r := by dsimp [r, scale]; positivity
  have hrBound : r ≤ 2*A/a := by
    have hIn : a/2 ≤ energy c k/r := hDyad.2.2.2.1.1
    have h := (le_div_iff₀ hr).mp hIn
    apply (le_div_iff₀ ha).mpr
    nlinarith
  have hj : (j : ℝ) ≤ W.stage (2*A/a) := by exact_mod_cast W.increasing hrBound
  have hSmall : (2*(j : ℝ))*r*b ≤ 1 := by
    have h : (2*(j : ℝ))*r*b ≤ (2*(W.stage (2*A/a) : ℝ))*(2*A/a)*b := by
      gcongr
    exact h.trans hGuard
  have hLambda (l : Fin n) : F.lambda j (omega c r (k l)) = 0 := by
    by_contra hne
    have hm := F.lambdaSupport j (hStage r hr) (subset_tsupport _ hne)
    have hPos : 0 < 2*(j : ℝ) := by
      have hmin : (3 : ℝ) ≤ j := by exact_mod_cast hStage r hr
      positivity
    have hArg : omega c r (k l) ≤ r*b := by
      rw [omega_eq_scale_legEnergy]
      exact mul_le_mul_of_nonneg_left (hLeg l) hr.le
    have hLarge := (div_lt_iff₀ hPos).mp (show 1 / (2*(j : ℝ)) < omega c r (k l) by
      simpa only [one_div] using hm.1)
    have hLe := mul_le_mul_of_nonneg_right hArg hPos.le
    linarith only [hLarge, hLe, hSmall, show (2*(j : ℝ))*r*b = r*b*(2*(j : ℝ)) by ring]
  have hZero : U c F j r k = 0 := by
    unfold U weightedEnergy
    simp only [hLambda, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, zero_div]
  have hActive : a/8 ≤ U c F j r k := hDyad.2.2.2.2.1
  rw [hZero] at hActive
  linarith

/-- The literal upper fit fixes the full signed input on a bounded
laboratory-energy annulus whenever the one-leg cap clears the reserve
and active-support floors. The same statement applies to the free
generator image when it has that support. -/
theorem rareReturn_outgoing_high_fit_fixes
    {design : Design c M} {V : CellReserve.Data x M ϑ} (F : UpperClock.Fit design V)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {a b : ℝ} (hb : 0 ≤ b)
    (hGuard : 2*(design.windows.stage (2*a/V.blocks.a) : ℝ)*(2*a/V.blocks.a)*b ≤ 1)
    {v : x.H.E}
    (hSupport : ∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
      8*b < energy c k ∧ energy c k ≤ a ∧ ∀ i, legEnergy c (k i) ≤ b) :
    F.X v = 0 ∧ F.map v = v := by
  have hActive : F.region.active v = 0 := by
    apply S.ext
    intro n
    have hz : S.wave n 0 =ᵐ[volume] 0 := by simpa using S.wave_smul n (0 : ℂ) v
    have hWave := F.region.wave n v
    rw [hF] at hWave
    change S.wave n (F.region.active v) =ᵐ[volume] fun k =>
      if k ∈ activeSet c design.windows F.region.profiles V.blocks.a F.region.carrierStart V.blocks.trialPower n
      then S.wave n v k else 0 at hWave
    filter_upwards [hWave, hz, hSupport n] with k hw hz' hs
    rw [hw, hz']
    split
    · by_contra hNe
      obtain ⟨_, hUpper, hLeg⟩ := hs hNe
      exact (outgoing_high_fit_no_active design.windows F.region.profiles F.region.a_pos hb
        F.region.stage_min hGuard hUpper hLeg V.blocks.trialPower) ‹_›
    · rfl
  have hX : F.X v = 0 := by
    apply S.ext
    intro n
    have hz : S.wave n 0 =ᵐ[volume] 0 := by simpa using S.wave_smul n (0 : ℂ) v
    have hWave := F.union n v
    rw [hF] at hWave
    change S.wave n (F.X v) =ᵐ[volume] fun k =>
      if UpperClock.freeReserve c V.blocks k then S.wave n v k else S.wave n (F.region.active v) k at hWave
    filter_upwards [hWave, hz, hSupport n] with k hw hz' hs
    rw [hw, hz', hActive]
    split
    · by_contra hNe
      obtain ⟨hLow, _, hLeg⟩ := hs hNe
      obtain ⟨j, _, _, hRes⟩ := ‹UpperClock.freeReserve c V.blocks k›
      exact outgoing_high_fit_no_reserve hLow hLeg (V.blocks.d j) hRes
    · exact hz'
  exact ⟨hX, by simpa only [hX, sub_zero] using F.support v⟩



private theorem outgoing_high_three_empty (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {b : ℝ} (hb : 0 ≤ b) {v : x.H.E}
    (hSupport : ∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
      8*b < energy c k ∧ ∀ i, legEnergy c (k i) ≤ b) :
    CellFrame.numberAt x 3 v = 0 := by
  apply S.ext
  intro n
  have hN := x.F.count ({(3 : ℝ)} : Set ℝ) (measurableSet_singleton _) n v
  change x.F.wave n (CellFrame.numberAt x 3 v) =ᵐ[volume] fun k =>
    if (n : ℝ) ∈ ({(3 : ℝ)} : Set ℝ) then x.F.wave n v k else 0 at hN
  rw [hF] at hN
  change S.wave n (CellFrame.numberAt x 3 v) =ᵐ[volume] fun k =>
    if (n : ℝ) ∈ ({(3 : ℝ)} : Set ℝ) then S.wave n v k else 0 at hN
  have hz : S.wave n 0 =ᵐ[volume] 0 := by simpa using S.wave_smul n (0 : ℂ) v
  filter_upwards [hN, hz, hSupport n] with k hNum hz' hSupp
  rw [hNum, hz']
  split
  · by_contra hne
    obtain ⟨hLow,hLeg⟩ := hSupp hne
    have hSum : energy c k ≤ (n : ℝ)*b := by
      unfold energy legEnergy at *
      rw [freeTotal_time, Finset.sum_div]
      calc
        _ ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun i _ => hLeg i
        _ = _ := by simp [mul_comm]
    have hn : (n : ℝ) = 3 := ‹(n : ℝ) ∈ ({(3 : ℝ)} : Set ℝ)›
    linarith [mul_le_mul_of_nonneg_right hn.le hb]
  · rfl

/-- The fitted map can be removed on both entries of the projected
maximal graph. This is an exact support exclusion for the fit, with the
actual physical energy projection and the original one-leg support. -/
theorem rareReturn_outgoing_high_fit_fixes_projection
    {design : Design c M} {V : CellReserve.Data x M ϑ} (F : UpperClock.Fit design V)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {d a B : ℝ} (hB : 0 ≤ B) (hReserve : 8*(B/c.mass) ≤ d)
    (hGuard : 2*(design.windows.stage (2*a/V.blocks.a) : ℝ)*(2*a/V.blocks.a)*(B/c.mass) ≤ 1)
    {v y : x.H.E} (hy : Graph x.F.energy.operator v y)
    (hSoft : ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, B < c.hbar * ‖k i‖) → S.wave n v k = 0) :
    let P := x.F.energy.P (Ioc (c.mass*d) (c.mass*a))
    (F.X (P v) = 0 ∧ F.map (P v) = P v ∧ CellFrame.numberAt x 3 (P v) = 0) ∧
    (F.X (P y) = 0 ∧ F.map (P y) = P y ∧ CellFrame.numberAt x 3 (P y) = 0) := by
  let I := Ioc (c.mass*d) (c.mass*a)
  let P := x.F.energy.P I
  change (F.X (P v) = 0 ∧ F.map (P v) = P v ∧ CellFrame.numberAt x 3 (P v) = 0) ∧
    (F.X (P y) = 0 ∧ F.map (P y) = P y ∧ CellFrame.numberAt x 3 (P y) = 0)
  have hI : MeasurableSet I := measurableSet_Ioc
  have hMass := planck_pos c
  have hP : ∀ n, ∀ᵐ k ∂volume, S.wave n (P v) k ≠ 0 →
      8*(B/c.mass) < energy c k ∧ energy c k ≤ a ∧ ∀ i, legEnergy c (k i) ≤ B/c.mass := by
    intro n
    have hE := energy_bounded_wave S (h := c.hbar) (indBB hI) n v
    rw [boundedInd _ hI, ← hF] at hE
    filter_upwards [hE, hSoft n] with k he hs hv
    change S.wave n (P v) k = _ at he
    have hIn : (freeTotal c.hbar k).1 ∈ I := by
      by_contra hOut
      apply hv
      rw [he]
      simp [ind, hOut]
    obtain ⟨hLo, hHi⟩ := hIn
    have hLeg (i : Fin n) : c.hbar * ‖k i‖ ≤ B := by
      by_contra! hHard
      apply hv
      rw [he, hs ⟨i,hHard⟩, smul_zero]
    refine ⟨hReserve.trans_lt ((lt_div_iff₀ hMass).mpr (by simpa only [mul_comm] using hLo)),
      (div_le_iff₀ hMass).mpr (by simpa only [mul_comm] using hHi), fun i =>
        div_le_div_of_nonneg_right (hLeg i) hMass.le⟩
  have hyP : Graph ((S.fock c.hbar).energy.mult freq) (P v) (P y) := by
    rw [← hF]
    exact projectionGraph hI freqMeas hy
  have hY : ∀ n, ∀ᵐ k ∂volume, S.wave n (P y) k ≠ 0 →
      8*(B/c.mass) < energy c k ∧ energy c k ≤ a ∧ ∀ i, legEnergy c (k i) ≤ B/c.mass := by
    intro n
    filter_upwards [hP n, (S.energy_graph (hbar := c.hbar) freqMeas (P v) (P y)).mp hyP n] with k hv hg hNonzero
    apply hv
    intro hz
    exact hNonzero (by rw [hg, hz, smul_zero])
  have hb := div_nonneg hB hMass.le
  have hp := rareReturn_outgoing_high_fit_fixes F S hF hb hGuard hP
  have hq := rareReturn_outgoing_high_fit_fixes F S hF hb hGuard hY
  have hLowV : ∀ n, ∀ᵐ k ∂volume, S.wave n (P v) k ≠ 0 →
      8*(B/c.mass) < energy c k ∧ ∀ i, legEnergy c (k i) ≤ B/c.mass :=
    fun n => (hP n).mono fun _ h hne => ⟨(h hne).1, (h hne).2.2⟩
  have hLowY : ∀ n, ∀ᵐ k ∂volume, S.wave n (P y) k ≠ 0 →
      8*(B/c.mass) < energy c k ∧ ∀ i, legEnergy c (k i) ≤ B/c.mass :=
    fun n => (hY n).mono fun _ h hne => ⟨(h hne).1, (h hne).2.2⟩
  exact ⟨⟨hp.1, hp.2, outgoing_high_three_empty S hF hb hLowV⟩,
    ⟨hq.1, hq.2, outgoing_high_three_empty S hF hb hLowY⟩⟩


/-- The literal exchange fixes every vector outside the fitted projector
and the three-particle sector. The first exclusion removes its source
projection and the second removes the target projection. -/
theorem rareReturn_outgoing_high_frame_swap_fixes
    {X : Op x.H} (F : CellFrame.Data x M X) {v : x.H.E}
    (hX : X v = 0)
    (hThree : CellFrame.numberAt x 3 v = 0) : F.swap v = v := by
  have hQa : F.Qa v = 0 := by
    have h := DFunLike.congr_fun F.subprojection.2 v
    change F.Qa (X v) = F.Qa v at h
    rwa [hX, map_zero, eq_comm] at h
  have hP : IsSelfAdjoint (CellFrame.numberAt x 3) :=
    x.F.number.symm _ (measurableSet_singleton (3 : ℝ))
  have hRight : F.Pa * CellFrame.numberAt x 3 = F.Pa := by
    simpa only [star_mul, F.activeProjection.1.star_eq, hP.star_eq] using congrArg star F.activeCount
  have hPa : F.Pa v = 0 := by
    have h := DFunLike.congr_fun hRight v
    change F.Pa (CellFrame.numberAt x 3 v) = F.Pa v at h
    rwa [hThree, map_zero, eq_comm] at h
  simp only [F.swap_apply, hQa, hPa, map_zero, sub_zero, add_zero, zero_add]

end QG.Scalar.Fields
