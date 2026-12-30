import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleEnergy
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFockCarrier

/-! Exact transfer of a sorted rest-shape support restriction to the physical
three-particle wave, with the laboratory lower bound used on each layer. -/

noncomputable section
open Filter MeasureTheory Set Function
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame Canonical.LogMass

open private velocityCartesianMomentum cartesianVelocityCoordinates cartesianVelocityCoordinates_quasi
  ae_velocityCartesianMomentum_inverse fockVelocityLabAmbient_valid from QG.Scalar.Scattering.AnnularFrames.CellAnnularFockCarrier
open private ae_velocityLabLeg_ne_zero
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularScreenedCarrier
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

set_option maxHeartbeats 850000

/-- Pull the condition on the sorted chamber back to labelled Bose momenta. -/
def balancedTripleRestSupport : Set (Shell 3) :=
  {q | q ∘ tripleSort q ∈ balancedSortedTriplePatch}

theorem balancedTripleRestSupport_legs {q : Shell 3} (hq : q ∈ balancedTripleRestSupport) :
    ∀ i, (1/5 : ℝ) < ‖q i‖ := by
  intro i
  have hi := hq.2 ((tripleSort q).symm i)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi

theorem balancedTripleRestSupport_of_distinct {q : Shell 3}
    (h : Injective (fun i => ‖q i‖)) (hlegs : ∀ i, (1/5 : ℝ) < ‖q i‖) :
    q ∈ balancedTripleRestSupport :=
  ⟨tripleSort_strict h, fun i => hlegs (tripleSort q i)⟩

/-- The pointwise rest spin isometry preserves exact vanishing outside any
prescribed rest fibre set. -/
theorem fockVelocityRest_support_iff {c : Constants} (x : Realized c) (ϑ : Cutoff)
    (v : x.H.E) (U : Set (Shell 3)) :
    (∀ᵐ z ∂occupationVelocityProduct ϑ 1,
      z.2.2 ∉ U → (fockVelocityRest x ϑ 1 v).val z = 0) ↔
    (∀ᵐ z ∂occupationVelocityProduct ϑ 1,
      z.2.2 ∉ U → x.F.wave 3 v (velocityCartesianMomentum c ϑ z) = 0) := by
  have hlab := fockVelocityLabAmbient_valid x ϑ 1 v
  have hnorm : ∀ᵐ z ∂occupationVelocityProduct ϑ 1,
      ‖(fockVelocityRest x ϑ 1 v).val z‖ =
        ‖WithLp.toLp 2 (invariant c (x.F.wave 3 v) (occupationVelocityShell ϑ z))‖ := by
    filter_upwards [ae_fockVelocityRest x ϑ 1 v, ae_fockVelocityLabAmbient x ϑ 1 v,
      hlab.1, ae_velocityLabLeg_ne_zero ϑ 1] with z hr hl hs hp
    rw [hl] at hs
    rw [hr]
    exact norm_velocitySpinToRest ϑ z hp hs
  have hzero : ∀ᵐ z ∂occupationVelocityProduct ϑ 1,
      (fockVelocityRest x ϑ 1 v).val z = 0 ↔
        x.F.wave 3 v (velocityCartesianMomentum c ϑ z) = 0 := by
    filter_upwards [hnorm, ae_velocityLabLeg_ne_zero ϑ 1] with z he hp
    let p := occupationVelocityShell ϑ z
    have hj : (jac c p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hp).ne'
    rw [← norm_eq_zero, he, norm_eq_zero]
    change WithLp.toLp 2 ((jac c p : ℂ) • x.F.wave 3 v (velocityCartesianMomentum c ϑ z)) = 0 ↔ _
    rw [← WithLp.toLp_zero (p := 2) (V := Spins 3 → ℂ), (WithLp.toLp_injective 2).eq_iff]
    exact smul_eq_zero_iff_right hj
  constructor <;> intro h
  · filter_upwards [h, hzero] with z hz he hu
    exact he.mp (hz hu)
  · filter_upwards [h, hzero] with z hz he hu
    exact he.mpr (hz hu)

/-- If the rest-fibre carrier is supported in the sorted balanced patch
on the charge layer, then all three lab leg energies exceed `3R/50`.
The antecedent is voiced as an exact almost-everywhere support restriction,
so it can be supplied by a localized fibre unitary. -/
theorem fockVelocityRest_sorted_patch_layer {c : Constants} (x : Realized c) (ϑ : Cutoff)
    (v : x.H.E) (R : ℝ)
    (hs : ∀ᵐ z ∂occupationVelocityProduct ϑ 1,
      z.2.2 ∉ balancedTripleRestSupport → (fockVelocityRest x ϑ 1 v).val z = 0) :
    ∀ᵐ k : Shell 3 ∂volume,
      R/3 < (freeTotal c.hbar k).1 →
      ‖(freeTotal c.hbar k).2‖ < (freeTotal c.hbar k).1 / 10 →
      (∃ i, ‖c.hbar • k i‖ ≤ (3/50 : ℝ)*R) → x.F.wave 3 v k = 0 := by
  let Q := cartesianVelocityCoordinates_quasi c ϑ 1
  have hf := (fockVelocityRest_support_iff x ϑ v balancedTripleRestSupport).mp hs
  filter_upwards [Q.ae hf, Q.ae (ae_occupationVelocityShell_charge c ϑ 1),
    ae_velocityCartesianMomentum_inverse c ϑ 1] with k hk hcharge hinv hE hP hbad
  let z := cartesianVelocityCoordinates c ϑ (n := 1) k
  have hcart : velocityCartesianMomentum c ϑ z = k := hinv
  have hphys : occupationVelocityShell ϑ z = c.hbar • k := by
    rw [← hcart, velocityCartesianMomentum, smul_inv_smul₀ c.quantum.ne']
  change freeTotal c.hbar (velocityCartesianMomentum c ϑ z) = _ at hcharge
  rw [hcart] at hcharge
  rw [hcharge] at hE hP
  have hm := massAt_pos ϑ z.1
  have hP' : ‖z.2.1‖ < (velocityFour z.2.1).1 / 10 := by
    change ‖massAt ϑ z.1 • z.2.1‖ < (massAt ϑ z.1 * (velocityFour z.2.1).1) / 10 at hP
    rw [norm_smul, Real.norm_of_nonneg hm.le, mul_div_assoc] at hP
    exact (mul_lt_mul_iff_right₀ hm).mp hP
  have hout : z.2.2 ∉ balancedTripleRestSupport := by
    intro hz
    obtain ⟨i, hi⟩ := hbad
    have hl := occupationVelocityShell_leg_energy ϑ z (balancedTripleRestSupport_legs hz) hP' i
    have hki : occupationVelocityShell ϑ z i = c.hbar • k i := congrFun hphys i
    rw [hki] at hl
    linarith only [hl, hE, hi]
  have hh : x.F.wave 3 v (velocityCartesianMomentum c ϑ z) = 0 := hk hout
  simpa only [hcart] using hh

end QG.Scalar.Scattering.AnnularFrame
