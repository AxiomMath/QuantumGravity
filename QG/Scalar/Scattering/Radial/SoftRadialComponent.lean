import QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpinCoefficients
import QG.Scalar.Scattering.Radial.RadialMotionActive
import QG.Scalar.Scattering.Radial.OccupationRadialIntertwine

/-! Physical spin coordinates of a freely conjugated active remainder.
Only the incident vector in this formula has to be screened. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical.LogMass

open private ordered_screen from QG.Scalar.Scattering.Radial.RadialMotionActive
open private ordered_cartesian_labTimed from QG.Scalar.Scattering.Radial.FastRadialRescale
open private ae_occupationChart_cartesian from QG.Scalar.Scattering.Radial.OccupationRadialIntertwine
open private lintegral_spinColumn_norm_sq from QG.Scalar.Scattering.Radial.OccupationRadialBounds
open private lintegral_sector_norm_sq_eq_diag from QG.Scalar.Scattering.Radial.OccupationRadialSector
open private lowerClock_ordered_add lowerClock_ordered_smul lowerClock_cartesian_combination
  from QG.Scalar.Scattering.LowerClock.LowerClockLiftLinearity

variable {c : Constants} {n : ℕ} {u : Sector (2+n)} {w : ℝ}

def softRestComponent (ϑ : Cutoff) (hu : Ordered (cartesian c u)) (j : Spins (2+n)) :
    RadialProductL2 ((volume : Measure Space3).prod (occupationRestMeasure n)) :=
  (memLp_occupationRestWave_of_ordered c ϑ n hu j).toLp _

theorem softRestComponent_le (ϑ : Cutoff) (hu : Ordered (cartesian c u)) (j : Spins (2+n)) :
    ‖softRestComponent ϑ hu j‖ ≤ normSector (cartesian c u) := by
  have h := lintegral_occupationRestWave_cartesian_norm_sq c ϑ n hu
  rw [lintegral_spinColumn_norm_sq (memLp_occupationRestWave_of_ordered c ϑ n hu),
    lintegral_sector_norm_sq_eq_diag hu.1] at h
  have he : (∑ i, ‖softRestComponent ϑ hu i‖ ^ 2) = (sectorInner (cartesian c u) (cartesian c u)).re :=
    (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (sectorInner_diag_nonneg _)).mp h
  apply Real.le_sqrt_of_sq_le
  rw [← he]
  exact Finset.single_le_sum (f := fun i => ‖softRestComponent ϑ hu i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

private theorem softRestComponent_ae (ϑ : Cutoff) (hu : Ordered (cartesian c u)) (j : Spins (2+n)) :
    ∀ᵐ z ∂occupationLogMassProduct n, softRestComponent ϑ hu j z =
      restWave ϑ z.1.1 z.1.2 u z.2 j :=
  (memLp_occupationRestWave_of_ordered c ϑ n hu j).coeFn_toLp

private theorem softRestComponent_phase (ϑ : Cutoff) (hu : Ordered (cartesian c u)) (t : ℝ)
    (j : Spins (2+n)) :
    softRestComponent ϑ (ordered_cartesian_labTimed c t hu) j =
      productRadialPhase ϑ measurable_fst t (softRestComponent ϑ hu j) := by
  apply Lp.ext
  filter_upwards [softRestComponent_ae ϑ (ordered_cartesian_labTimed c t hu) j,
    productRadialPhase_ae ϑ measurable_fst t (softRestComponent ϑ hu j),
    ae_occupationLogMassProduct_restTotal n,softRestComponent_ae ϑ hu j] with z h₁ h₂ hq h₃
  rw [h₁,h₂,h₃,restWave_labTimed ϑ _ _ hq]
  rfl

theorem softLabResidual_ordered (ϑ : Cutoff) (hw : WidthValid (some w))
    (hu : Ordered (cartesian c u)) (t : ℝ) (σ : ℂ) :
    Ordered (cartesian c (labTimedSector (-t) (timedActiveRadialResidual ϑ (some w) t σ u))) := by
  have hv := ordered_cartesian_labTimed c t hu
  have hr : Ordered (cartesian c (transform ϑ (some w) (labTimedSector t u))) :=
    ⟨(occupationRadialTransform_memLp_norm c ϑ hw hv).1,
      (occupationRadialTransform_screen c ϑ hw hv).mono fun _ h i j => h j i⟩
  apply ordered_cartesian_labTimed
  rw [timedActiveRadialResidual,sub_eq_add_neg,← neg_smul,
    ← one_smul ℂ (transform ϑ _ _),lowerClock_cartesian_combination,one_smul]
  exact lowerClock_ordered_add hr (lowerClock_ordered_smul _ hv)

private theorem softRestComponent_return (ϑ : Cutoff) (hu : Ordered (cartesian c u)) :
    ∀ᵐ z ∂occupationLogMassProduct n,
      let p := occupationLogMassShell ϑ z
      massShell p ∧ radialReconstruct p (fun j => softRestComponent ϑ hu j z) = u p := by
  have hp : ∀ᵐ p ∂occupationPacketMeasure n, massShell p ∧ SpinScreened p (u p) :=
    ((ae_shell_massShell c (by omega : 2 ≤ 2+n)).and (ordered_screen hu)).filter_mono
      (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
        (fun p => ENNReal.ofReal (onShell p))).ae_le
  filter_upwards [(quasiMeasurePreserving_occupationLogMassShell ϑ n).ae hp,
    ae_all_iff.mpr (softRestComponent_ae ϑ hu),ae_occupationLogMassProduct_restTotal n]
    with z hz hf hq
  let p := occupationLogMassShell ϑ z
  have h := radialReconstruct_restWave_at_total ϑ hz.1 u hz.2
  change radialReconstruct p (restWave ϑ (occupationLogMassCoordinates ϑ p).1.1
    (occupationLogMassCoordinates ϑ p).1.2 u (occupationLogMassCoordinates ϑ p).2) = u p at h
  rw [show occupationLogMassCoordinates ϑ p = z from occupationLogMassCoordinates_shell ϑ z hq] at h
  exact ⟨hz.1,by rw [funext hf]; exact h⟩

private theorem softRestComponent_transform (ϑ : Cutoff) (hw : WidthValid (some w))
    (hu : Ordered (cartesian c u)) :
    ∀ᵐ z ∂occupationLogMassProduct n,
      let p := occupationLogMassShell ϑ z
      transform ϑ (some w) u p = radialReconstruct p (fun j =>
        radialProductOperator _ (radialFourierOperator ϑ w) (softRestComponent ϑ hu j) z) := by
  have h := (occupationRadialProduct_principal c ϑ hw u
    (memLp_occupationRestWave_of_ordered c ϑ n hu)).2
  filter_upwards [ae_occupationChart_cartesian c ϑ n h,ae_occupationLogMassProduct_restTotal n]
    with z hp hq
  simp only [smul_inv_smul₀ c.quantum.ne',occupationLogMassCoordinates_shell ϑ z hq] at hp
  exact hp

private theorem softComponent_density (ϑ : Cutoff) {z : OccupationLogMassSpace n}
    (hq : total z.1.2 = (1,0)) (hp : massShell (occupationLogMassShell ϑ z))
    (g : Spins (2+n) → ℂ) (i : Spins (2+n)) :
    (halfDensity (2+n) (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1 : ℂ) *
        radialReconstruct (occupationLogMassShell ϑ z) g i =
      ∑ j, fixedTotalSpinCoeff (momentumAt ϑ z.1.1 z.2) z.1.2 j i * g j := by
  let p := occupationLogMassShell ϑ z
  have hs : restShape p = z.1.2 := congrArg (fun w : OccupationLogMassSpace n => w.1.2)
    (occupationLogMassCoordinates_shell ϑ z hq)
  have ht : total p = momentumAt ϑ z.1.1 z.2 := total_shellAt_momentumAt ϑ _ hq _ _
  have hpos := halfDensity_total_pos hp
  change 0 < halfDensity (2+n) (invariantMass (total p)) (total p).1 at hpos
  rw [ht,invariantMass_momentumAt] at hpos
  rw [radialReconstruct,hs,ht,invariantMass_momentumAt,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  rfl

/-- The exact physical unreduced spin wave of the residual is a finite sum of
boosted scalar free conjugates, with the same signed constant in every spin. -/
theorem softRestComponent_residual (ϑ : Cutoff) (hw : WidthValid (some w))
    (hu : Ordered (cartesian c u)) (t : ℝ) (σ : ℂ) (i : Spins (2+n)) :
    ∀ᵐ z ∂occupationLogMassProduct n,
      (halfDensity (2+n) (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1 : ℂ) *
        labTimedSector (-t) (timedActiveRadialResidual ϑ (some w) t σ u)
          (occupationLogMassShell ϑ z) i =
      ∑ j, fixedTotalSpinCoeff (momentumAt ϑ z.1.1 z.2) z.1.2 j i *
        (productRadialConjugate ϑ measurable_fst (radialFourierOperator ϑ w) t
          (softRestComponent ϑ hu j) - σ • softRestComponent ϑ hu j) z := by
  let V := labTimedSector t u
  have hv : Ordered (cartesian c V) := ordered_cartesian_labTimed c t hu
  let F := softRestComponent ϑ hv
  let G (j) := radialProductOperator _ (radialFourierOperator ϑ w) (F j)
  have hG (j) : ∀ᵐ z ∂occupationLogMassProduct n,
      (productRadialConjugate ϑ measurable_fst (radialFourierOperator ϑ w) t
        (softRestComponent ϑ hu j) - σ • softRestComponent ϑ hu j) z =
      productRadialPhaseFactor ϑ Prod.fst (-t) z * (G j z - σ * F j z) := by
    have he : productRadialConjugate ϑ measurable_fst (radialFourierOperator ϑ w) t
        (softRestComponent ϑ hu j) - σ • softRestComponent ϑ hu j =
        productRadialPhase ϑ measurable_fst (-t) (G j - σ • F j) := by
      unfold G F
      rw [map_sub,map_smul,show softRestComponent ϑ hv j = _ from softRestComponent_phase ϑ hu t j,
        productRadialPhase_neg_apply]
      rfl
    rw [he]
    filter_upwards [productRadialPhase_ae ϑ measurable_fst (-t) (G j - σ • F j),
      Lp.coeFn_sub (G j) (σ • F j), Lp.coeFn_smul σ (F j)] with z h₁ h₂ h₃
    rw [h₁,h₂,Pi.sub_apply,h₃,Pi.smul_apply,smul_eq_mul]
  filter_upwards [ae_all_iff.mpr hG,softRestComponent_return ϑ hv,
    softRestComponent_transform ϑ hw hv,ae_occupationLogMassProduct_restTotal n]
    with z hg hr ht hq
  let p := occupationLogMassShell ϑ z
  have hp : total p = momentumAt ϑ z.1.1 z.2 := total_shellAt_momentumAt ϑ _ hq _ _
  have hv' : V p = radialReconstruct p (fun j => F j z) := hr.2.symm
  have ht' : transform ϑ (some w) V p = radialReconstruct p (fun j => G j z) := ht
  change _ * (cis (-(-t * (total p).1)) * (transform ϑ (some w) V p i - σ * V p i)) = _
  rw [ht',hv',hp,mul_left_comm,mul_sub,mul_left_comm _ σ,
    softComponent_density ϑ hq hr.1,softComponent_density ϑ hq hr.1,
    Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hg]
  unfold productRadialPhaseFactor
  ring

end QG.Scalar.Scattering
