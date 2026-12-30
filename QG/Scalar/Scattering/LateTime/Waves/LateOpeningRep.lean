import QG.Scalar.Scattering.Trees.Expansion.FastTreeShearWave
import QG.Scalar.Scattering.DatedPackets.DatedFlightMark
import QG.Scalar.Scattering.Collision.Angular.MixedChartInjection
import QG.Scalar.Scattering.LateTime.Waves.PairPolarMeasure

/-! Cartesian representatives for the marked two-particle shear wave. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private fastTreeShearRow_congr_ae from QG.Scalar.Scattering.Trees.Expansion.FastTreeShearWave
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private swapTwo from QG.Scalar.Scattering.Collision.Angular.MixedChartInjection
open private finTwoArrow_symm_eq from QG.Scalar.Scattering.LateTime.Waves.PairPolarMeasure

/-- One cut shear entry in its ordered Cartesian coordinates. -/
def lateShearEntry (c : Constants) (cut : ShearCut) (x y d : Component)
    (p : Space3 × Space3) : ℂ :=
  (cut.weight (planeTriple p) : ℂ) * fastTreeShear c x y d p

/-- The marked incident amplitude times the symmetrized shear kernel. -/
def lateOpeningRep (c : Constants) (cut : ShearCut) (j : MarkKind) (g : Amp)
    (i : Spins 2) (p : Space3 × Space3) : ℂ :=
  (∑ d : Component,
    (lateShearEntry c cut (i 0) (i 1) d p + lateShearEntry c cut (i 1) (i 0) d p.swap) *
      (datedFlightMark j d * g (p.1+p.2) d)) / 2

/-- The marked count-two wave has the Cartesian representative obtained by
averaging the two labelled slot orders and evaluating the mark at their total. -/
theorem late_opening_rep {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} {A : Shear c} {T : Op x.H}
    (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar)
    (j : MarkKind) {g : Amp} (hg : Amplitude g) (i : Spins 2) :
    (fun q : Space3 × Space3 => S.wave 2 (T (markComplex j (orderedShift S) g)) ![q.1,q.2] i)
      =ᵐ[(volume : Measure Space3).prod volume] lateOpeningRep c A.cut j g i := by
  let a : Amp := fun k d => datedFlightMark j d * g k d
  have hMark : Amplitude a ∧ markComplex j (orderedShift S) g = p.single a :=
    datedFlight_mark p S hF j hg
  have hOne : S.wave 1 (p.single a) =ᵐ[volume] oneBody a := by
    have h := single_wave p hMark.1
    rw [hF] at h
    exact h
  let r : ℂ := Real.sqrt 2
  have hRoot : r ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let e : Shell 2 ≃ᵐ Space3 × Space3 := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e.symm ((volume : Measure Space3).prod volume) volume :=
    (volume_preserving_finTwoArrow Space3).symm e
  rw [hMark.2]
  have hWave : S.wave 2 (T (p.single a)) =ᵐ[volume]
      r⁻¹ • symmetrize (fastTreeShearRow c A.cut (oneBody a)) :=
    (fastTreeShear_wave p hT hF (p.single a)).trans
      ((symmetrize_ae_congr (fastTreeShearRow_congr_ae c A.cut hOne)).const_smul r⁻¹)
  filter_upwards [he.quasiMeasurePreserving.ae hWave] with q hq
  calc
    _ = r⁻¹ * symmetrize (fastTreeShearRow c A.cut (oneBody a)) ![q.1,q.2] i := by
      simpa only [e, finTwoArrow_symm_eq, Pi.smul_apply, smul_eq_mul] using congrFun hq i
    _ = _ := by
      rw [symmetrize_two_slots]
      simp only [fastTreeShearRow, oneBody, Function.comp_apply, swapTwo,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one,
        lateOpeningRep, lateShearEntry, Prod.swap, a]
      rw [add_comm q.2 q.1, ← mul_add, ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hRoot,
        one_mul, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun d _ => (add_mul _ _ _).symm

end QG.Scalar.Scattering
