import QG.Scalar.Scattering.SoftLimits.Packets.Dilation
import QG.Scalar.Scattering.Shifts.HardShiftSectionNorm
import QG.Scalar.Scattering.Shifts.SoftShiftAE

/-! Subtraction for the literal pullback of the marked section on ordered
inputs. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private sectorDiag_ofReal' from QG.Scalar.Scattering.Shifts.HardShiftSectionNorm
open private softDilation map_softDilation_symm from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

private theorem softShift_rescaled_input (c : Constants) {a : ℝ} (ha : 0 < a)
    {u : Sector 2} (hu : ∀ j, Measurable (fun p => u p j))
    (hs : ∀ p, SpinScreened p (u p)) (hU : Ordered (cartesian c u)) :
    (∀ j, Measurable (fun p => rescalePacket a u p j)) ∧
      (∀ p, SpinScreened p (rescalePacket a u p)) ∧
      (∫⁻ p, hardShiftSpinSquare (rescalePacket a u) p ∂occupationSpectralMeasure 0) < ⊤ := by
  have hMeas (j : Spins 2) : Measurable (fun p => rescalePacket a u p j) :=
    measurable_const.mul ((hu j).comp (measurable_const_smul _))
  have hScreen (p : Shell 2) : SpinScreened p (rescalePacket a u p) :=
    spinScreened_const_mul _ ((spinScreened_smul_momenta_iff (inv_ne_zero ha.ne')).mp
      (hs (a⁻¹ • p)))
  have hRescale := ordered_rescale c a ha u hU
  refine ⟨hMeas, hScreen, ?_⟩
  rw [lintegral_hardShiftCartesian_spinSq c hMeas, ← sectorDiag_ofReal' hRescale.1]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem softShiftSample_sub (c : Constants) (k : Shell 3) (i : Fin 2) (s : Spins 2)
    (u v : Sector 2) (z : Sample) :
    sample c k i s (u - v) z = sample c k i s u z - sample c k i s v z := by
  rw [show u - v = u + (-1 : ℂ) • v by rw [neg_one_smul, sub_eq_add_neg],
    hardShiftSample_add, hardShiftSample_smul, neg_one_mul, ← sub_eq_add_neg]

private theorem softShiftFreeMarked_ae_sub (c : Constants) {B : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass / 2) (D t : ℝ) {u v : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) (hv : ∀ j, Measurable (fun p => v p j))
    (hsu : ∀ p, SpinScreened p (u p)) (hsv : ∀ p, SpinScreened p (v p))
    (hU : (∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) < ⊤)
    (hV : (∫⁻ p, hardShiftSpinSquare v p ∂occupationSpectralMeasure 0) < ⊤) :
    hardShiftFreeMarked c B D t (u - v) =ᵐ[volume]
      hardShiftFreeMarked c B D t u - hardShiftFreeMarked c B D t v := by
  have hMass := planck_pos c
  have hAc := volume_ac_occupationSpectralMeasure 1
  have hRowU := hAc.ae_le (ae_hardShiftRowSquare_lt_top c hB hsmall hMass le_rfl hu hU)
  have hRowV := hAc.ae_le (ae_hardShiftRowSquare_lt_top c hB hsmall hMass le_rfl hv hV)
  filter_upwards [hRowU, hRowV] with k hkU hkV
  funext j
  by_cases hk : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D
  · have he : 0 < energy k := (norm_nonneg _).trans_lt (future_total_of_massShell hk.1)
    have hp : arguments k ∈ positiveWindow := ⟨he, hk.1.2, norm_pos_iff.mpr (hk.1.1 2)⟩
    have hOuter := (hardShiftMask_support c hB ⟨subset_tsupport _ hk.2.1, hp⟩).1
    change energy k < B / 2 at hOuter
    have hEnergy : energy k ≤ c.mass := by linarith only [hOuter, hsmall, hMass]
    have hIntegral (i : Fin 2) :
        (∫ z, hardShiftFreePhase c t k i z *
          sample c k i (fun l => j l.castSucc) (u - v) z ∂sampleMeasure) =
        (∫ z, hardShiftFreePhase c t k i z *
          sample c k i (fun l => j l.castSucc) u z ∂sampleMeasure) -
        (∫ z, hardShiftFreePhase c t k i z *
          sample c k i (fun l => j l.castSucc) v z ∂sampleMeasure) := by
      have hIu := (hardShiftFreeSample_pointwise c hB hsmall hk.1 hk.2.1 t i
        (fun l => j l.castSucc) hu hsu).2 (hkU hk.1 hk.2.1 hEnergy i)
      have hIv := (hardShiftFreeSample_pointwise c hB hsmall hk.1 hk.2.1 t i
        (fun l => j l.castSucc) hv hsv).2 (hkV hk.1 hk.2.1 hEnergy i)
      simp_rw [softShiftSample_sub, mul_sub]
      exact integral_sub hIu hIv
    simp only [Pi.sub_apply, hardShiftFreeMarked, ite_eq_left hk, hIntegral, mul_sub,
      Finset.sum_sub_distrib]
  · simp only [Pi.sub_apply, hardShiftFreeMarked, ite_eq_right hk, sub_zero]

/-- Subtraction passes through the rescaled marked section for ordered
Cartesian inputs, at every signed time and output energy ceiling. -/
theorem softShift_sub (c : Constants) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (D t : ℝ) {u v : Sector 2}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) :
    let T (w : Sector 2) : Sector 3 := fun k j => (a : ℂ) ^ 7 *
      hardShiftFreeMarked c B D t (rescalePacket a w) (softDilation ha k) j
    T (u - v) =ᵐ[volume] T u - T v := by
  let E := softDilation ha
  let T (w : Sector 2) : Sector 3 := fun k j => (a : ℂ) ^ 7 *
    hardShiftFreeMarked c B D t (rescalePacket a w) (E k) j
  obtain ⟨U, huU, hUm, hUs, hU⟩ := softShift_representative c hu
  obtain ⟨V, hvV, hVm, hVs, hV⟩ := softShift_representative c hv
  obtain ⟨hUam, hUas, hUa⟩ := softShift_rescaled_input c ha hUm hUs hU
  obtain ⟨hVam, hVas, hVa⟩ := softShift_rescaled_input c ha hVm hVs hV
  have hRescale : rescalePacket a (U - V) = rescalePacket a U - rescalePacket a V := by
    funext p j
    simp only [rescalePacket, Pi.sub_apply, mul_sub]
  have hMarked := softShiftFreeMarked_ae_sub c hB hsmall D t hUam hVam hUas hVas hUa hVa
  rw [← hRescale] at hMarked
  have hAc : (volume : Measure (Shell 3)) ≪ (volume : Measure (Shell 3)).map E.symm := by
    rw [show (volume : Measure (Shell 3)).map E.symm = _ from map_softDilation_symm ha]
    exact Measure.AbsolutelyContinuous.rfl.smul_right (ENNReal.ofReal_pos.mpr (pow_pos ha 24)).ne'
  have hPull := hAc.ae_le ((E.symm.quasiMeasurePreserving_symm volume).ae hMarked)
  have hRepU : T u =ᵐ[volume] T U := softShift_ae c ha hB hsmall D t huU
  have hRepV : T v =ᵐ[volume] T V := softShift_ae c ha hB hsmall D t hvV
  have hRepSub : T (u - v) =ᵐ[volume] T (U - V) :=
    softShift_ae c ha hB hsmall D t (huU.sub hvV)
  change T (u - v) =ᵐ[volume] T u - T v
  filter_upwards [hRepSub, hRepU, hRepV, hPull] with k hsub hku hkv hp
  change T (u - v) k = T u k - T v k
  rw [hsub, hku, hkv]
  funext j
  change hardShiftFreeMarked c B D t (rescalePacket a (U - V)) (E k) =
    hardShiftFreeMarked c B D t (rescalePacket a U) (E k) -
      hardShiftFreeMarked c B D t (rescalePacket a V) (E k) at hp
  dsimp only [T]
  simp only [hp, Pi.sub_apply, mul_sub]

end QG.Scalar.Scattering
