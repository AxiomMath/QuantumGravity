import QG.Scalar.Scattering.Shifts.HardShiftReverseSpinBound
import QG.Scalar.Scattering.PhaseSpace.PairRestMeasure

/-! Quantitative margins on the active positive-energy spatial slab. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift

open private hardShiftShifted_jitter from QG.Scalar.Scattering.Shifts.HardShiftReverseRow
open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow

/-- Nonzero reverse coefficients on a positive outgoing slab keep both
Cartesian endpoints and the outgoing recoil separated from the cone
and zero-leg boundaries. -/
theorem late_spatial_margins (c : Constants) {B ε : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hε : 0 < ε)
    {v : Space3} {i : Fin 2} {a : Spins 3} {s : Spins 2}
    {o : HardShiftOutgoingFibre} {z : Sample} (he : ε ≤ o.1)
    (hne : hardShiftReverseCoeff c B c.mass v i a s o z ≠ 0) :
    let k := hardShiftOutputMap (hardShiftToOutput v o)
    let p := hardShiftIncomingPair v z
    let ρ := ε*(ε/c.mass)^6
    total k = (o.1,v) ∧ total p = (z.1,v) ∧ o.1 < B/2 ∧
      o.1/2 ≤ z.1 ∧ z.1 ≤ 2*o.1 ∧ 4*ρ ≤ o.1-‖v‖ ∧ ρ ≤ z.1-‖v‖ ∧
      2*ρ ≤ (total k-nullVec (k 2)).1-‖(total k-nullVec (k 2)).2‖ ∧
      (∀ j, ρ ≤ ‖k j‖) ∧ (∀ j, ρ/2 ≤ ‖p j‖) ∧
      1 ≤ 1+⟪direction k,z.2.val⟫_ℝ := by
  intro k p ρ
  let u := hardShiftToJitter c k i z
  have hguard : hardShiftToOutput v o ∈ hardShiftOutputDomain ∧ massShell k ∧
      hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass ∧
      activeSample k u ∧ future (shifted c k i u.1) := by
    by_contra hn
    exact hne (ite_eq_right hn)
  obtain ⟨hout, hk, hm, _, hu, _⟩ := hguard
  have hkTotal : total k = (o.1,v) := hardShiftTriple_total hout.1 hout.2 o.2.2
  have hE : energy k = o.1 := congrArg Prod.fst hkTotal
  have hεk : ε ≤ energy k := hE.symm ▸ he
  have hρ : 0 < ρ := mul_pos hε (pow_pos (div_pos hε (hardShift_mass_pos c)) _)
  have hr : ρ ≤ radius k := hardShiftReverseSlab_lower_le_radius c hB hε hk hm hεk
  have hWin : arguments k ∈ positiveWindow :=
    ⟨hε.trans_le hεk, hk.2, norm_pos_iff.mpr (hk.1 2)⟩
  have hcap : energy k < B/2 := (hardShiftMask_support c hB ⟨subset_tsupport _ hm, hWin⟩).1
  obtain ⟨_, ⟨hzlo, hzhi⟩, _⟩ := hardShiftReverseCoeff_incomingSupport c hB hb hne
  obtain ⟨hGap, hRecoil, hShift⟩ := hardShiftReverseSlab_timelike_margins
    c hB hb hε hk hm hεk i hu.1.le
  change 4*ρ ≤ (total k).1-‖(total k).2‖ at hGap
  rw [hkTotal] at hGap
  change (3/2)*ρ ≤ (shifted c k i u.1).1-‖(shifted c k i u.1).2‖ at hShift
  rw [hardShiftShifted_jitter c k (hk.1 2) i z, hkTotal] at hShift
  have hzGap : ρ ≤ z.1-‖v‖ := by
    change (3/2)*ρ ≤ z.1-‖v‖ at hShift
    linarith only [hρ, hShift]
  have hzFuture : ‖v‖ < z.1 := by linarith only [hρ, hzGap]
  have hpTotal : total p = (z.1,v) := total_boostedRestPair (z.1,v) hzFuture z.2
  have hGeo := hardShiftMask_geometry c hB hb k hk hm
  have hOutLeg (j : Fin 3) : ρ ≤ ‖k j‖ :=
    Fin.lastCases hr (fun l => hr.trans (hGeo.1.2.2.2 l).le) j
  have hpEnergy : ‖p 0‖ + ‖p 1‖ = z.1 := by
    simpa only [total, nullVec, Fin.sum_univ_two, Prod.fst_add] using congrArg Prod.fst hpTotal
  have hpSpace : p 0 + p 1 = v := by
    simpa only [total, nullVec, Fin.sum_univ_two, Prod.snd_add] using congrArg Prod.snd hpTotal
  have hLegTriangle {x y : Space3} (hxy : x+y = v) : ‖y‖ ≤ ‖v‖+‖x‖ := by
    simpa only [← hxy, add_sub_cancel_left] using norm_sub_le v x
  have hInLeg (j : Fin 2) : ρ/2 ≤ ‖p j‖ := by
    fin_cases j
    · exact (show ρ/2 ≤ ‖p 0‖ by linarith only [hzGap, hpEnergy, hLegTriangle hpSpace])
    · have h := hLegTriangle (show p 1 + p 0 = v by rw [add_comm, hpSpace])
      exact (show ρ/2 ≤ ‖p 1‖ by linarith only [hzGap, hpEnergy, h])
  have hAngle : 1 ≤ 1+⟪direction k,z.2.val⟫_ℝ := by
    have hSample : 1 - ⟪direction k,z.2.val⟫_ℝ < Canonical.HardShift.ratio k^2 := hu.2
    have hRatio : Canonical.HardShift.ratio k^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hGeo.2.1.1.le hGeo.2.1.2.le 2
    linarith only [hSample, hRatio]
  exact ⟨hkTotal, hpTotal, hE ▸ hcap, hzlo, hzhi, hGap, hzGap, hRecoil,
    hOutLeg, hInLeg, hAngle⟩

end QG.Scalar.Scattering
