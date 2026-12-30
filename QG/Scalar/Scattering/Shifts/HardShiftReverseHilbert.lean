import QG.Scalar.Scattering.Shifts.HardShiftReversePairing
import QG.Scalar.Scattering.Shifts.HardShiftPairEntry
import QG.Scalar.Scattering.Shifts.HardShiftPairLimits
import QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
import QG.Scalar.Scattering.Delay.DelayQuarticFree

/-! Exact free-conjugated Hilbert matrix entry of the reverse hard shift. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShiftInvariant_free hardShiftFreeMultiply_congr
  from QG.Scalar.Scattering.Shifts.HardShiftPairLimits
open private hardShift_cartesian_congr hardShift_symmetricSector_congr
  from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree

private theorem volume_ac_hardShiftSector (n : ℕ) :
    (volume : Measure (Shell n)) ≪ sectorMeasure n := by
  unfold sectorMeasure
  apply withDensity_absolutelyContinuous'
  · exact (show Measurable (fun p : Shell n => ENNReal.ofReal (onShell p)) by
      unfold onShell legMeasure
      fun_prop).aemeasurable
  · filter_upwards [ae_shell_leg_ne_zero n] with p hp
    apply (ENNReal.ofReal_pos.mpr _).ne'
    exact Finset.prod_pos fun j _ => by unfold legMeasure; positivity [norm_pos_iff.mpr (hp j)]

private theorem invariant_free_rep {c : Constants} {x : Realized c} {n : ℕ}
    {u : x.H.E} {U : Sector n} (hU : invariant c (x.F.wave n u) =ᵐ[volume] U) (t : ℝ) :
    invariant c (x.F.wave n (x.F.free t u)) =ᵐ[volume] hardShiftFreeMultiply c t U :=
  (volume_ac_hardShiftSector n).ae_le
    ((hardShiftInvariant_free n t u).trans (hardShiftFreeMultiply_congr hU t))

private theorem free_rep_valid {c : Constants} {x : Realized c} {n : ℕ}
    {u : x.H.E} {U : Sector n} (hU : invariant c (x.F.wave n u) =ᵐ[volume] U) (t : ℝ) :
    SymmetricSector (cartesian c (hardShiftFreeMultiply c t U)) :=
  hardShift_symmetricSector_congr
    ((ae_cartesian_invariant c (x.F.wave n (x.F.free t u))).symm.trans
      (hardShift_cartesian_congr c (invariant_free_rep hU t))) (x.F.valid n _)

private theorem sectorInner_cartesian_hardShiftFreeMultiply {c : Constants} {n : ℕ}
    (t : ℝ) (w f : Sector n) :
    sectorInner (cartesian c (hardShiftFreeMultiply c t w)) (cartesian c f) =
      sectorInner (cartesian c w) (cartesian c (hardShiftFreeMultiply c (-t) f)) := by
  unfold sectorInner
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun a _ => ?_
  have hphase := congrFun (forward_star c.hbar (-t)) (total (c.hbar • k)).1
  change conj (forward c.hbar (-(-t)) (total (c.hbar • k)).1) = _ at hphase
  rw [neg_neg] at hphase
  simp only [cartesian, hardShiftFreeMultiply, mul_div_assoc, map_mul, hphase]
  ring

theorem hardShiftPairAdjoint_freeConjugate_sector_entry {c : Constants} {x : Realized c} {B : ℝ}
    (p : Packets x) (hB : 0 < B) (hsmall : B ≤ c.mass/2) (t : ℝ) (u w : x.H.E)
    {U : Sector 2} {W : Sector 3}
    (hU : invariant c (x.F.wave 2 u) =ᵐ[volume] U)
    (hW : invariant c (x.F.wave 3 w) =ᵐ[volume] W) :
    ⟪x.F.free (-t) ((hardShiftPairOperator p hB hsmall).adjoint (x.F.free t w)), u⟫_ℂ =
      (Real.sqrt 3 : ℂ) *
        sectorInner (cartesian c W) (cartesian c (hardShiftFreeMarked c B c.mass t U)) := by
  rw [← delay_free_adjoint t, adjoint_inner_left, adjoint_inner_left, hardShiftPairOperator_inner]
  rw [lowerClock_shiftPair_congr _ (invariant_free_rep hU t) (invariant_free_rep hW t)]
  unfold QG.Canonical.LowerClock.shiftPair
  rw [hardShift_cartesian_raise, sectorInner_const_smul_right,
    sectorInner_symmetrize_right (free_rep_valid hW t),
    sectorInner_cartesian_hardShiftFreeMultiply, ← hardShiftFreeMarked_eq_conjugate c hB hsmall]
  exact (hardShiftMarked_cartesian_ordered c hB hsmall (free_rep_valid hU t)).1

/-- The complex reverse rows are the Hilbert adjoint matrix entry on physical
test vectors, including the symmetric insertion and Fourier normalization. -/
theorem hardShiftPairAdjoint_freeConjugate_row_entry {c : Constants} {x : Realized c} {B : ℝ}
    (p : Packets x) (hB : 0 < B) (hsmall : B ≤ c.mass/2) (t : ℝ) (u w : x.H.E)
    {U : Sector 2} {W : Sector 3}
    (hU : invariant c (x.F.wave 2 u) =ᵐ[volume] U)
    (hW : invariant c (x.F.wave 3 w) =ᵐ[volume] W)
    (hu : ∀ s, Measurable (fun p => U p s)) (hw : ∀ a, Measurable (fun k => W k a))
    (hf : Integrable (fun k => ∑ a : Spins 3, conj (W k a) *
      hardShiftFreeMarked c B c.mass t U k a) (occupationSpectralMeasure 1))
    (hI : ∀ᵐ v : Space3 ∂volume, ∀ (a : Spins 3) (i : Fin 2) (s : Spins 2),
      Integrable (fun y : HardShiftOutgoingFibre × Sample =>
        conj (W (hardShiftOutputMap (hardShiftToOutput v y.1)) a) *
          (cis (t*(y.1.1-y.2.1)/c.hbar) *
            ((hardShiftReverseCoeff c B c.mass v i a s y.1 y.2 : ℂ) *
              U (hardShiftIncomingPair v y.2) s)))
        (hardShiftOutgoingFibreMeasure.prod sampleMeasure)) :
    ⟪x.F.free (-t) ((hardShiftPairOperator p hB hsmall).adjoint (x.F.free t w)), u⟫_ℂ =
      (Real.sqrt 3 : ℂ) * ((((2*Real.pi)^4)⁻¹ : ℝ) : ℂ) *
        ∫ v : Space3, ∑ a : Spins 3, ∑ i : Fin 2, ∑ s : Spins 2,
          ∫ z : Sample, conj (hardShiftReverseRow c B c.mass t v i a s W z) *
            U (hardShiftIncomingPair v z) s ∂sampleMeasure := by
  rw [hardShiftPairAdjoint_freeConjugate_sector_entry p hB hsmall t u w hU hW,
    hardShiftReverseRow_sector_pairing c B c.mass t hw hu hf hI, mul_assoc]

end QG.Scalar.Scattering
