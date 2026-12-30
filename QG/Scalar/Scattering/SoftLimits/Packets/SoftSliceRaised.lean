import QG.Scalar.Scattering.SoftLimits.Packets.SoftSlice
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRaisingEntry
import QG.Scalar.Scattering.SoftLimits.Packets.FastTrialCut
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketCut
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkedSymmetry
import QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian
import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
import QG.Scalar.Scattering.Collision.Angular.MixedChartInjection
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp
import QG.Scalar.Scattering.SoftLimits.Packets.BracketScale

/-! The count-three raised wave on the hard pair cut at a fixed soft
spectator label, with the spectator share of the free phase and Jacobian. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical Canonical.HardShift

open private softRaising_pair_wave from QG.Scalar.Scattering.SoftLimits.Packets.SoftRaisingEntry
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private softPacket_energy_le from QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketCut
open private permutedShellSet_perm_mem from QG.Scalar.Scattering.SoftLimits.Packets.CollisionReachability
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp
open private forward_energy_add from QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase

private theorem softSlice_append_swap {α : Type*} (q : Fin 2 → α) (k : Fin 1 → α) :
    Fin.append (q ∘ Equiv.swap 0 1) k = Fin.append q k ∘ Equiv.swap 0 1 := by
  funext i
  fin_cases i <;> rfl

private theorem softSlice_append_dilate {a : ℝ} (ha : 0 < a) (q : Shell 2) (k : Shell 1) :
    (![a • (Fin.append (a⁻¹ • q) k) 0, a • (Fin.append (a⁻¹ • q) k) 1,
      a^6 • (Fin.append (a⁻¹ • q) k) 2] : Shell 3) = Fin.append q (a^6 • k) := by
  funext i
  fin_cases i
  · change a • (a⁻¹ • q 0) = q 0
    exact smul_inv_smul₀ ha.ne' _
  · change a • (a⁻¹ • q 1) = q 1
    exact smul_inv_smul₀ ha.ne' _
  · rfl

private theorem softSlice_jac_append (c : Constants) (q : Shell 2) (k : Shell 1) :
    jac c (Fin.append q k) = jac c q * jac c k := by
  unfold jac
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem softSlice_image_apply (c : Constants) (B a t : ℝ) (u : Sector 2)
    (q : Shell 2) (k : Shell 1) (i : Spins 2) (j : Spins 1) :
    softSlice (softShiftImage c B c.mass a t u) k j q i =
      (a : ℂ)^7 * hardShiftFreeMarked c B c.mass t (rescalePacket a u)
        (Fin.append (a • q) (a^6 • k)) (Fin.append i j) := by
  have hd : softShiftShell a (firstTwo (Fin.append q k)) (Fin.append q k 2) =
      Fin.append (a • q) (a^6 • k) := by
    rw [softShiftShell_apply]
    funext l
    fin_cases l <;> rfl
  simp only [softSlice, softShiftImage, hd]

set_option maxHeartbeats 1500000 in
/-- The restricted raised slice equals the free active modulation of the
symmetrized, rescaled observation at every signed date. -/
theorem softSlice_raised {c : Constants} {x : Realized c} (p : Packets x)
    {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass / 2)
    {U V P : Set (Shell 2)} (h : Hard U V) (hP : Hard P V)
    {r R : ℝ} (hr : 0 < r) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ {u : Sector 2}, supported U u → ∀ (t s : ℝ) (j : Spins 1),
      ∀ᵐ k : Shell 1 ∂volume, ‖k 0‖ ∈ Icc r R →
        let X := delayFreeConjugate x (hardShiftGatedRaising hB hb) t (p.trial a u)
        let f := softSlice (softShiftImage c B c.mass a t (symmetrize u)) k j
        (softSliceCut a (permutedShellSet P)).indicator
            (spectator (r := 2) x (x.F.free s X) ((c.hbar⁻¹*a^6) • k) j)
          =ᵐ[volume] ((a : ℂ) * softSliceWeight c a s k) •
            softSliceTimed c a s ((permutedShellSet P).indicator f) := by
  let Q := permutedShellSet P
  have hQ := hard_permutedShellSet hP
  obtain ⟨δ, hδ, hleg, _, _⟩ := h.2.2
  obtain ⟨d, hd, hOut, _, _⟩ := hQ.2.2
  let M := max R 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hLeg (q : Shell 2) (hq : q ∈ U) (i : Fin 2) : δ ≤ ‖q i‖ := (hleg q hq).1 i
  have hE : Continuous (fun q : Shell 2 => (total q).1) := by
    unfold total nullVec
    fun_prop
  obtain ⟨D₀, hD₀⟩ := hQ.1.bddAbove_image hE.continuousOn
  let D := max (D₀ + R) 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  let C := c.mass * Real.exp (-((3 : ℝ)^2))
  have hC : 0 < C := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) (Real.exp_pos _)
  filter_upwards [fastTrial_free_cut p (by decide : 2 ≤ 2) h.1 hδ hLeg hB,
    Ioo_mem_nhdsGT (div_pos hd hM),
    Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos (lt_min hB hC) hD))]
    with a hTrial hSmall ha
  have ha₁ : a ≤ 1 := ha.2.le.trans (min_le_left _ _)
  have hCap : a * D < min B C := (lt_div_iff₀ hD).mp (ha.2.trans_le (min_le_right _ _))
  have ha₀ : 0 < a := ha.1
  have haC := Complex.ofReal_ne_zero.mpr ha₀.ne'
  intro u hu t s j
  have huOrd := ordered_cartesian_supported c h.1
    (fun q hq i => norm_pos_iff.mp (hδ.trans_le (hLeg q hq i))) hu
  have hCuts := (hTrial u hu huOrd t).2.2
  let X := delayFreeConjugate x (hardShiftGatedRaising hB hb) t (p.trial a u)
  let Y := x.F.free (-t) (hardShiftPairOperator p hB hb (x.F.free t (p.trial a u)))
  let T := hardShiftFreeMarked c B c.mass t (rescalePacket a (symmetrize u))
  have hX : X = LowerClock.cut x B 3 Y := by
    dsimp only [X, Y]
    rw [delayFreeConjugate_apply, fastShift_pair_eq p hB hb (hCuts 2 (by decide)).1,
      (hCuts 3 (by decide)).2, lowerClock_cut_free]
  have hCommute : symmetrize (rescalePacket a u) = rescalePacket a (symmetrize u) :=
    funext fun q => funext (symmetrize_rescalePacket a u q)
  have hY : x.F.wave 3 Y =ᵐ[volume] (Real.sqrt 3 : ℂ) • cartesian c (symmetrize T) := by
    simpa only [Y, T, Packets.trial, hCommute] using
      softRaising_pair_wave p hB hb t (ordered_rescale c a ha₀ u huOrd)
  have hWave : ∀ᵐ z : Shell 3 ∂volume, x.F.wave 3 (x.F.free s X) z =
      forward c.hbar s (freeTotal c.hbar z).1 •
        (if (freeTotal c.hbar z).1 ∈ LowerClock.energySlice c B 3
          then (Real.sqrt 3 : ℂ) • cartesian c (symmetrize T) z else 0) := by
    filter_upwards [fock_energy_bounded_wave x.F (forwardBB c.hbar s) 3 X,
      LowerClock.cut_wave x B 3 3 Y, hY] with z hz hcut hy
    change x.F.wave 3 (x.F.free s X) z =
      forward c.hbar s (freeTotal c.hbar z).1 • x.F.wave 3 X z at hz
    have hn : 3 ∈ Finset.Icc (2 : ℕ) 3 := by decide
    simpa only [hX, hcut, hy, Pi.smul_apply, hn, true_and] using hz
  let lift (z : Shell 1 × Shell 2) :=
    Fin.append (c.hbar⁻¹ • z.2) ((c.hbar⁻¹*a^6) • z.1)
  have hScale : Measure.QuasiMeasurePreserving
      (fun z : Shell 1 × Shell 2 => ((c.hbar⁻¹*a^6) • z.1, c.hbar⁻¹ • z.2))
      ((volume : Measure (Shell 1)).prod volume) ((volume : Measure (Shell 1)).prod volume) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap
      (Measure.quasiMeasurePreserving_smul _
        (mul_ne_zero (inv_ne_zero c.quantum.ne') (pow_ne_zero _ ha₀.ne')))
      (Measure.quasiMeasurePreserving_smul _ (inv_ne_zero c.quantum.ne'))
  have hLift : Measure.QuasiMeasurePreserving lift
      ((volume : Measure (Shell 1)).prod volume) (volume : Measure (Shell 3)) :=
    (append_swap_volume_preserving 2 1).quasiMeasurePreserving.comp hScale
  have hFibres := Measure.ae_ae_of_ae_prod (hLift.ae hWave)
  filter_upwards [hFibres] with k hk hBand
  let f := softSlice (softShiftImage c B c.mass a t (symmetrize u)) k j
  have hk₀ : 0 < ‖k 0‖ := hr.trans_le hBand.1
  have hkLeg (l : Fin 1) : (a^6 • k) l ≠ 0 := by
    fin_cases l
    exact smul_ne_zero (pow_ne_zero _ ha₀.ne') (norm_pos_iff.mp hk₀)
  have hkJac := Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hkLeg).ne'
  filter_upwards [hk, ae_shell_leg_ne_zero 2] with q hq hqLeg
  change (softSliceCut a Q).indicator
      (spectator (r := 2) x (x.F.free s X) ((c.hbar⁻¹*a^6) • k) j) q =
    (((a : ℂ) * softSliceWeight c a s k) • softSliceTimed c a s (Q.indicator f)) q
  let q₀ := a⁻¹ • q
  let q₃ := Fin.append q (a^6 • k)
  let z := lift (k, q)
  have hPhysical : c.hbar • lift (k, q) = Fin.append q (a^6 • k) := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [lift, Pi.smul_apply, Fin.append_left, smul_inv_smul₀ c.quantum.ne']
    · simp only [lift, Pi.smul_apply, Fin.append_right, mul_smul, smul_inv_smul₀ c.quantum.ne']
  have hSwapMem := permutedShellSet_perm_mem P (Equiv.swap 0 1) q₀
  have hActivePhase : forward c.hbar s (total q).1 = cis (-(s / c.hbar * (total q).1)) := by
    unfold forward cis
    congr 1
    push_cast
    ring
  by_cases hqQ : q₀ ∈ Q
  · have hqSwap : q₀ ∘ Equiv.swap 0 1 ∈ Q := hSwapMem.mpr hqQ
    have hDilate := softSlice_append_dilate ha₀ q k
    have hOrder : ∀ i : Fin 2, ‖q₃ 2‖ < ‖q₃ i.castSucc‖ := by
      intro i
      have hRecover : a • q₀ = q := smul_inv_smul₀ ha₀.ne' _
      have hq₃ : q₃ i.castSucc = (a • q₀) i := by
        rw [hRecover]
        fin_cases i <;> rfl
      have hk₃ : q₃ 2 = a^6 • k 0 := rfl
      have hpow : a^5 ≤ a := by
        simpa only [pow_one] using pow_le_pow_of_le_one ha₀.le ha₁ (show (1 : ℕ) ≤ 5 by decide)
      have hmk : ‖k 0‖ ≤ M := hBand.2.trans (le_max_left _ _)
      rw [hq₃, hk₃, Pi.smul_apply, norm_smul, norm_smul,
        Real.norm_of_nonneg (pow_nonneg ha₀.le _), Real.norm_of_nonneg ha₀.le, pow_succ', mul_assoc]
      apply mul_lt_mul_of_pos_left _ ha₀
      exact ((mul_le_mul hpow hmk (norm_nonneg _) ha₀.le).trans_lt
        ((lt_div_iff₀ hM).mp hSmall.2)).trans_le ((hOut q₀ hqQ).1 i)
    have hTotalBound : (total (Fin.append q₀ k)).1 ≤ D := by
      rw [total_append, Prod.fst_add]
      have hqle : (total q₀).1 ≤ D₀ := hD₀ (mem_image_of_mem _ hqQ)
      have hkle : (total k).1 ≤ R := by
        simpa only [total, Fin.sum_univ_one, nullVec] using hBand.2
      exact (add_le_add hqle hkle).trans (le_max_left _ _)
    have hUpper : (total q₃).1 < min B C := by
      have hh := softPacket_energy_le ha₀.le ha₁ (Fin.append q₀ k)
      rw [hDilate] at hh
      exact (hh.trans (mul_le_mul_of_nonneg_left hTotalBound ha₀.le)).trans_lt hCap
    have hPos : 0 < (total q₃).1 := by
      change 0 < (total (Fin.append q (a^6 • k))).1
      rw [total_append, Prod.fst_add]
      apply add_pos_of_nonneg_of_pos
      · simp only [total, Prod.fst_sum, nullVec]
        exact Finset.sum_nonneg fun i _ => norm_nonneg (q i)
      · simp only [total, Fin.sum_univ_one, nullVec]
        exact norm_pos_iff.mpr (hkLeg 0)
    have hEnergy : (total q₃).1 ∈ LowerClock.energySlice c B 3 := by
      rw [LowerClock.energySlice_eq B 3 (by decide)]
      exact ⟨⟨hPos, hUpper.trans_le (min_le_left _ _)⟩, hUpper.le.trans (min_le_right _ _)⟩
    change x.F.wave 3 (x.F.free s X) z = _ at hq
    rw [freeTotal_eq_total c, hPhysical, ite_eq_left hEnergy] at hq
    have hqJac := Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hqLeg).ne'
    rw [indicator_of_mem (show q ∈ softSliceCut a Q from hqQ)]
    funext i
    have hSym : symmetrize (Q.indicator f) q₀ i =
        (a : ℂ)^7 * 3 * symmetrize T q₃ (Fin.append i j) := by
      rw [symmetrize_two_slots, indicator_of_mem hqQ, indicator_of_mem hqSwap,
        hardShiftFreeMarked_symmetrize c hB hb t _ _ hOrder]
      have hRecover : a • q₀ = q := smul_inv_smul₀ ha₀.ne' _
      have hRecoverSwap : a • (q₀ ∘ Equiv.swap 0 1) = q ∘ Equiv.swap 0 1 := by
        change (a • q₀) ∘ Equiv.swap 0 1 = _
        rw [hRecover]
      simp only [f, softSlice_image_apply, hRecover, hRecoverSwap,
        softSlice_append_swap, q₃]
      ring
    change (jac c q : ℂ) * x.F.wave 3 (x.F.free s X) z (Fin.append i j) = _
    rw [hq]
    simp only [Pi.smul_apply, smul_eq_mul, cartesian, hPhysical, softSlice_jac_append,
      total_append, Prod.fst_add, forward_energy_add, hActivePhase,
      softSliceTimed, labTimedSector, rescalePacket, softSliceWeight]
    change symmetrize (Q.indicator f) (a⁻¹ • q) i = _ at hSym
    rw [hSym]
    push_cast
    field_simp
    ring
  · have hnSwap : q₀ ∘ Equiv.swap 0 1 ∉ Q := fun hm => hqQ (hSwapMem.mp hm)
    rw [indicator_of_notMem (show q ∉ softSliceCut a Q from hqQ)]
    funext i
    have hSym : symmetrize (Q.indicator f) q₀ i = 0 := by
      rw [symmetrize_two_slots, indicator_of_notMem hqQ, indicator_of_notMem hnSwap]
      simp
    change symmetrize (Q.indicator f) (a⁻¹ • q) i = _ at hSym
    simp only [softSliceTimed, labTimedSector, rescalePacket, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, hSym, mul_zero]

end QG.Scalar.Scattering
