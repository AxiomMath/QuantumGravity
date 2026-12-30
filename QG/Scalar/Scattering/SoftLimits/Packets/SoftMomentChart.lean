import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentDecay
import QG.Scalar.Scattering.Radial.SoftRadialComponent
import QG.Scalar.Scattering.Radial.SoftRadialPull
import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentEntry

/-! Put the physical pair and its radial conjugate on the same angular
chart. The incoming direction is a unit-rest angle for both operators. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical.LogMass
open private softRestComponent_ae softRestComponent_return softComponent_density
  from QG.Scalar.Scattering.Radial.SoftRadialComponent
open private softMomentEntryFrame_preserving softMomentEntryFrame_shell
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentEntry

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

abbrev softMomentMeasure := ((volume : Measure Space3).prod phaseTwo).prod (volume : Measure ℝ)

def softMomentBase (z : Space3 × Angle) : Space3 × Shell 2 :=
  (z.1,boostedRestPair (1,0) z.2)

private theorem softMomentBase_preserving :
    MeasurePreserving softMomentBase ((volume : Measure Space3).prod phaseTwo)
      ((volume : Measure Space3).prod (occupationRestMeasure 0)) := by
  have h : MeasurePreserving (boostedRestPair (1,0)) phaseTwo (occupationRestMeasure 0) := by
    refine ⟨(show Measurable (Function.uncurry boostedRestPair) from
      measurable_boostedRestPair).of_uncurry_left,?_⟩
    have h0 : (1,0) ∈ futureCone := by
      change ‖(0:Space3)‖ < 1
      simp
    rw [occupationRestMeasure,occupationFibreMeasure,ite_eq_left h0]
  exact (MeasurePreserving.id _).prod h

private theorem softMomentBase_scaled :
    MeasurePreserving softMomentBase (ENNReal.ofReal ((1:ℝ)^2) •
      ((volume : Measure Space3).prod phaseTwo).restrict univ)
      ((volume : Measure Space3).prod (occupationRestMeasure 0)) := by
  simpa using softMomentBase_preserving

def softMomentPull :
    RadialProductL2 ((volume : Measure Space3).prod (occupationRestMeasure 0)) →ₗᵢ[ℂ]
      SoftMomentL2 :=
  softRadialPull one_pos MeasurableSet.univ softMomentBase_scaled

theorem softMomentPull_ae
    (f : RadialProductL2 ((volume : Measure Space3).prod (occupationRestMeasure 0))) :
    ∀ᵐ z ∂softMomentMeasure, softMomentPull f z = f (softMomentBase z.1,z.2) := by
  simpa only [softMomentPull,mem_univ,ite_true,Complex.ofReal_one,one_mul] using
    softRadialPull_ae one_pos MeasurableSet.univ softMomentBase_scaled f

theorem softMomentBase_ae {P : OccupationLogMassSpace 0 → Prop}
    (h : ∀ᵐ z ∂occupationLogMassProduct 0, P z) :
    ∀ᵐ z ∂softMomentMeasure, P (softMomentBase z.1,z.2) :=
  softMomentEntryFrame_preserving.quasiMeasurePreserving.ae h

theorem softMomentBase_shell (ϑ : Cutoff) (z : (Space3 × Angle) × ℝ) :
    occupationLogMassShell ϑ (n := 0) (softMomentBase z.1,z.2) =
      boostedRestPair (momentumAt ϑ z.1.1 z.2) z.1.2 :=
  softMomentEntryFrame_shell ϑ z

variable {c : Constants} {u : Sector 2} {w : ℝ}

def softMomentWave (ϑ : Cutoff) (hu : Ordered (cartesian c u)) (i : Spins 2) : SoftMomentL2 :=
  softMomentPull (softRestComponent ϑ (n := 0) hu i)

theorem softMomentWave_ae (ϑ : Cutoff) (hu : Ordered (cartesian c u)) (i : Spins 2) :
    ∀ᵐ z ∂softMomentMeasure, softMomentWave ϑ hu i z =
      restWave ϑ z.1.1 (boostedRestPair (1,0) z.1.2) u z.2 i := by
  filter_upwards [softMomentPull_ae (softRestComponent ϑ (n := 0) hu i),
    softMomentBase_ae (softRestComponent_ae ϑ (n := 0) hu i)] with z h h'
  exact h.trans h'

def SoftMomentRep (ϑ : Cutoff) (u : Sector 2) (F : Spins 2 → SoftMomentL2) : Prop :=
  ∀ i : Spins 2, ∀ᵐ z ∂softMomentMeasure,
    (halfDensity 2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1 : ℂ) *
      u (boostedRestPair (momentumAt ϑ z.1.1 z.2) z.1.2) i =
        ∑ b, fixedTotalSpinCoeff (momentumAt ϑ z.1.1 z.2)
          (boostedRestPair (1,0) z.1.2) b i * F b z

theorem softMomentWave_rep (ϑ : Cutoff) (hu : Ordered (cartesian c u)) :
    SoftMomentRep ϑ u (softMomentWave ϑ hu) := by
  intro i
  let F := softRestComponent ϑ (n := 0) hu
  filter_upwards [softMomentBase_ae (softRestComponent_return ϑ (n := 0) hu),
    ae_all_iff.mpr fun b => softMomentPull_ae (F b)] with z h hz
  let y : OccupationLogMassSpace 0 := (softMomentBase z.1,z.2)
  have hq : total y.1.2 = (1,0) := total_boostedRestPair _ (by simp) _
  have hr := softComponent_density ϑ (n := 0) hq h.1 (fun b => F b y) i
  rw [← softMomentBase_shell ϑ z,← h.2]
  simp only [softMomentWave]
  exact hr.trans (Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (hz b).symm)

def softMomentPV (ϑ : Cutoff) (w s : ℝ) (u : Sector 2) : Sector 2 :=
  labTimedSector (-s) (transform ϑ (some w) (labTimedSector s u))

theorem softMomentPV_rep (ϑ : Cutoff) (hw : WidthValid (some w))
    (hu : Ordered (cartesian c u)) (s : ℝ) :
    SoftMomentRep ϑ (softMomentPV ϑ w s u) (fun b =>
      productRadialConjugate ϑ measurable_fst (radialFourierOperator ϑ w) s
        (softMomentWave ϑ hu b)) := by
  intro i
  let F := softRestComponent ϑ (n := 0) hu
  let T := radialFourierOperator ϑ w
  let G b := productRadialConjugate ϑ measurable_fst T s (F b)
  have hG b : softMomentPull (G b) =
      productRadialConjugate ϑ measurable_fst T s (softMomentWave ϑ hu b) :=
    softRadialPull_conjugate one_pos MeasurableSet.univ softMomentBase_scaled ϑ
      measurable_fst T s (F b)
  have hr := softRestComponent_residual ϑ hw (n := 0) hu s 0 i
  simp only [timedActiveRadialResidual,zero_smul,sub_zero] at hr
  filter_upwards [softMomentBase_ae hr,ae_all_iff.mpr fun b => softMomentPull_ae (G b)]
    with z h hz
  rw [← softMomentBase_shell ϑ z]
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [← hG b,hz b]
  rfl

end QG.Scalar.Scattering
