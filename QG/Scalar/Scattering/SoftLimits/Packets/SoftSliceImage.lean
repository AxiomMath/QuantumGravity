import QG.Scalar.Scattering.SoftLimits.Packets.SoftSlice
import QG.Scalar.Scattering.Shifts.SoftShiftAE
import QG.Scalar.Scattering.Shifts.HardShiftCartesianBound
import QG.Scalar.Scattering.Radial.RadialSpectator
import QG.Scalar.Scattering.LowerClock.LowerClockLiftLinearity

/-! The unaveraged marked wave restricts to ordered active sections. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_cartesian_congr hardShift_ae_invariant_cartesian_volume from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private ordered_of_ae_eq from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private softDilation softDilation_apply softDilation_symm_apply softPacket_pullback
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation
open private lowerClock_ordered_smul from QG.Scalar.Scattering.LowerClock.LowerClockLiftLinearity
open private spectralNormalization from QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian
open private append_swap_volume_preserving append_update_left from QG.Scalar.Scattering.Radial.RadialSpectator
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

private theorem softSliceImage_ordered (c : Constants) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hb : B ≤ c.mass / 2) {u : Sector 2} (hu : Ordered (cartesian c u)) (t : ℝ) :
    Ordered (cartesian c (softShiftImage c B c.mass a t u)) := by
  obtain ⟨v, huv, hv, hs, hvo⟩ := softShift_representative c hu
  let V := rescalePacket a v
  have hVm (i : Spins 2) : Measurable (fun q => V q i) :=
    measurable_const.mul ((hv i).comp (measurable_const_smul _))
  have hVs (q : Shell 2) : SpinScreened q (V q) :=
    spinScreened_const_mul _ ((spinScreened_smul_momenta_iff (inv_ne_zero ha.ne')).mp
      (hs (a⁻¹ • q)))
  have hVo : Ordered (cartesian c V) := ordered_rescale c a ha v hvo
  have hF : (∫⁻ p, hardShiftSpinSquare V p ∂occupationSpectralMeasure 0) < ⊤ := by
    rw [lintegral_hardShiftCartesian_spinSq c hVm,
      lintegral_finsetSum' _ (fun i _ =>
        (hVo.1 i).aestronglyMeasurable.aemeasurable.norm.pow_const 2 |>.ennreal_ofReal)]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun i _ => ?_)
    have hI := (memLp_two_iff_integrable_sq_norm (hVo.1 i).aestronglyMeasurable).mp (hVo.1 i)
    have hL := hI.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hL
    simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hL
  let W := hardShiftFreeMarked c B c.mass t V
  have hW : Ordered (cartesian c W) :=
    hardShiftFreeMarked_cartesian_ordered c hB hb (planck_pos c) le_rfl hVm hVs hF t
  have hi := inv_pos.mpr ha
  have hD (q : Shell 3) : (softDilation hi).symm q = softDilation ha q := by
    rw [softDilation_symm_apply, softDilation_apply]
    simp only [inv_inv, inv_pow]
  let C : ℝ := Real.sqrt 3 * (a⁻¹)^(-8 : ℤ)
  have hC : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero
    (Real.sqrt_pos.2 (by norm_num)).ne' (zpow_ne_zero _ (inv_ne_zero ha.ne')))
  let z : ℂ := (a : ℂ)^7 / (C : ℂ)
  have he : cartesian c (softShiftImage c B c.mass a t v) =
      z • cartesian c (softPacket a⁻¹ W) := by
    funext q i
    rw [softShiftImage_dilation c ha]
    simp only [cartesian, softPacket_pullback hi, hD, Pi.smul_apply, smul_eq_mul]
    change (a : ℂ)^7 * W (softDilation ha (c.hbar • q)) i / _ =
      ((a : ℂ)^7 / (C : ℂ)) * ((C : ℂ) * W (softDilation ha (c.hbar • q)) i / _)
    rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hC]
  have hImage : Ordered (cartesian c (softShiftImage c B c.mass a t v)) := by
    rw [he]
    exact lowerClock_ordered_smul z (ordered_softPacket c hi W hW)
  have hEq : softShiftImage c B c.mass a t u =ᵐ[volume] softShiftImage c B c.mass a t v := by
    simpa only [softShiftImage_dilation c ha] using softShift_ae c ha hB hb c.mass t huv
  exact ordered_of_ae_eq hImage (hardShift_cartesian_congr c hEq.symm)

private theorem softSliceImage_slice_ordered (c : Constants) {v : Sector 3}
    (hv : Ordered (cartesian c v)) (j : Spins 1) :
    ∀ᵐ k : Shell 1 ∂volume, Ordered (cartesian c (softSlice v k j)) := by
  let F (k : Shell 1) : Sector 2 :=
    fun q i => cartesian c v (Fin.append q k) (Fin.append i j)
  have hLp : ∀ᵐ k : Shell 1 ∂volume, ∀ i, MemLp (fun q => F k q i) 2 volume := by
    rw [ae_all_iff]
    intro i
    let g (z : Shell 1 × Shell 2) := F z.1 z.2 i
    have hp : MemLp g 2 ((volume : Measure (Shell 1)).prod volume) :=
      (hv.1 (Fin.append i j)).comp_measurePreserving (append_swap_volume_preserving 2 1)
    have hm := hp.aestronglyMeasurable
    have hI := (memLp_two_iff_integrable_sq_norm hm).mp hp
    filter_upwards [hm.prodMk_left, hI.prod_right_ae] with k hk hki
    exact (memLp_two_iff_integrable_sq_norm hk).mpr hki
  have hScr := Measure.ae_ae_of_ae_prod
    ((append_swap_volume_preserving 2 1).quasiMeasurePreserving.ae hv.2)
  have hOrdered : ∀ᵐ k : Shell 1 ∂volume, Ordered (F k) := by
    filter_upwards [hLp, hScr] with k hkLp hkScr
    refine ⟨hkLp, ?_⟩
    filter_upwards [hkScr] with q hq i l
    have hs := hq (Fin.append i j) (Fin.castAdd 1 l)
    simpa only [Fin.append_left, F, append_update_left] using hs
  have hScale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 1))
    (inv_ne_zero c.quantum.ne')
  filter_upwards [hScale.ae hOrdered, ae_shell_leg_ne_zero 1] with k hk hkLeg
  have hJ : (jac c k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hkLeg).ne'
  have hEq : cartesian c (softSlice v k j) = (jac c k : ℂ) • F (c.hbar⁻¹ • k) := by
    funext q i
    have hMomentum : c.hbar • Fin.append q (c.hbar⁻¹ • k) = Fin.append (c.hbar • q) k := by
      funext l
      refine Fin.addCases (fun m => ?_) (fun m => ?_) l
      · simp only [Pi.smul_apply, Fin.append_left]
      · simp only [Pi.smul_apply, Fin.append_right, smul_inv_smul₀ c.quantum.ne']
    have hJac : jac c (Fin.append (c.hbar • q) k) = jac c (c.hbar • q) * jac c k := by
      simp only [jac, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    simp only [softSlice, F, Pi.smul_apply, smul_eq_mul, cartesian, hMomentum, hJac, Complex.ofReal_mul]
    rw [← mul_div_assoc, mul_comm (jac c (c.hbar • q) : ℂ) (jac c k : ℂ),
      mul_div_mul_left _ _ hJ]
  rw [hEq]
  exact lowerClock_ordered_smul _ hk

private theorem softSliceImage_supported_indicator (c : Constants) {v : Sector 2} {Q : Set (Shell 2)}
    (hQ : IsCompact Q) (hv : Ordered (cartesian c v)) :
    supported Q (Q.indicator v) := by
  let f := cartesian c v
  have hJac : Continuous (fun q : Shell 2 => (jac c q : ℂ)) := by
    unfold jac
    exact Complex.continuous_ofReal.comp (continuous_finsetProd _ fun l _ =>
      Real.continuous_sqrt.comp ((continuous_const.mul (continuous_apply l).norm).div_const _))
  obtain ⟨B, hB⟩ := hQ.bddAbove_image hJac.norm.continuousOn
  have hScale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2))
    (inv_ne_zero c.quantum.ne')
  have hOrd : Ordered (Q.indicator (invariant c f)) := by
    refine ⟨fun i => ?_, ?_⟩
    · have hComp : MemLp (fun q : Shell 2 => f (c.hbar⁻¹ • q) i) 2 volume := by
        apply MemLp.comp_of_map (g := fun q => f q i) _
          (measurable_const_smul c.hbar⁻¹).aemeasurable
        rw [Measure.map_addHaar_smul volume (inv_ne_zero c.quantum.ne')]
        exact (hv.1 i).smul_measure ENNReal.ofReal_ne_top
      have he : (fun q => Q.indicator (invariant c f) q i) =
          Q.indicator (fun q => (jac c q : ℂ) * f (c.hbar⁻¹ • q) i) := by
        funext q
        by_cases hq : q ∈ Q <;> simp [hq, invariant]
      rw [he]
      refine hComp.of_le_mul (c := max B 0)
        ((hJac.aestronglyMeasurable.mul hComp.aestronglyMeasurable).indicator hQ.measurableSet) ?_
      apply Eventually.of_forall
      intro q
      by_cases hq : q ∈ Q
      · rw [indicator_of_mem hq, norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((hB (mem_image_of_mem _ hq)).trans (le_max_left _ _)) (norm_nonneg _)
      · rw [indicator_of_notMem hq, norm_zero]
        exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
    · filter_upwards [hScale.ae hv.2] with q hq i l
      by_cases hmem : q ∈ Q
      · rw [show Q.indicator (invariant c f) q = invariant c f q from indicator_of_mem hmem _]
        have he : (fun b => invariant c f q (Function.update i l b)) =
            (jac c q : ℂ) • (fun b => f (c.hbar⁻¹ • q) (Function.update i l b)) := by
          funext b
          simp only [invariant, Pi.smul_apply, smul_eq_mul]
        rw [he]
        exact Boson.screen_smul (jac c q : ℂ) (screen_of_smul (inv_ne_zero c.quantum.ne') (hq i l))
      · rw [show Q.indicator (invariant c f) q = 0 from indicator_of_notMem hmem _]
        exact Boson.screen_zero (q l)
  have he : Q.indicator (invariant c f) =ᵐ[volume] Q.indicator v := by
    filter_upwards [hardShift_ae_invariant_cartesian_volume c v] with q hq
    change invariant c f q = v q at hq
    by_cases hmem : q ∈ Q <;> simp [hmem, hq]
  exact ⟨ordered_of_ae_eq hOrd he, Eventually.of_forall fun q hq => indicator_of_notMem hq _⟩

set_option maxHeartbeats 1000000 in
/-- At every positive dilation and signed date, the marked image gives an
ordered active pair after a measurable compact cut for a.e. spectator.
The argument uses the marked wave before any output symmetrization. -/
theorem softSlice_image_supported (c : Constants) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hb : B ≤ c.mass / 2) {u : Sector 2} (hu : Ordered (cartesian c u)) (t : ℝ)
    {Q : Set (Shell 2)} (hQ : IsCompact Q) (j : Spins 1) :
    ∀ᵐ k : Shell 1 ∂volume,
      supported Q (Q.indicator (softSlice (softShiftImage c B c.mass a t u) k j)) :=
  (softSliceImage_slice_ordered c (softSliceImage_ordered c ha hB hb hu t) j).mono fun _ hk =>
    softSliceImage_supported_indicator c hQ hk

end QG.Scalar.Scattering
