import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationExterior
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSlots

/-! The ordered plane keeps three distinct incoming annuli. Its signed
phase and the quadratic phase add to the shift in the exterior pairing. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open Scattering.FittedTaylorWickSymmetry
open private einsteinInteriorAssigned from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledProfiles
open private spinDelta trialSignedTail_eq from QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetryKernel
open private localizedPair from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearPosition
open private trialSignedScalar from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization
open private cis_add_delay from QG.Scalar.Scattering.Delay.DelayPairPosition
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {j : ℕ} (B : Assignment j) {ℓ : ℝ} (e : {e // e ∈ terms c B})

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

def orbitGramDensity (c : Constants) (t : Index j) (ℓ : ℝ) (f : Amp) (p : Space3)
    (a b : Component) (z : Space3 × Space3) : ℂ :=
  cis ⟪p,z.2-z.1⟫_ℝ * localizedPair c (patch ℓ) (fun _ => 1) (pairTaper t) a b
    (fun k => (annulus t).indicator f k a) (fun k => (annulus t).indicator f k b) z

def orbitTaylorDensity (ℓ : ℝ) (f : Amp) (p : Space3) (d : Spins 3) (k : Shell 3) : ℂ :=
  cis ⟪p,∑ t, if e.val.1 t then k t else -k t⟫_ℝ *
    ((∏ t, trialSignedScalar (e.val.1 t) ((annulus (B.2.2 t)).indicator f (k t) (d t))) *
      trialLocalizedTaylorCoeff (patch_measurable ℓ) (measurable_const (a := (1:ℝ)))
        (bandMask_measurable j) (fun _ => ⟨zero_le_one,le_rfl⟩) (bandMask_bounds j)
        (bandMask_compact j) e.val.2 c d k)

private theorem orbit_assigned_unit {u : Shell (o+1)} {v : Shell (i+1)}
    (h : einsteinInteriorAssigned B e u v) :
    u ∈ trialLegSet (unitBand j) (o+1) ∧ v ∈ trialLegSet (unitBand j) (i+1) := by
  have hu (t : Fin 3) := annulus_subset_unitBand _ (h.2.2 t)
  constructor
  · intro t
    cases t using Fin.cases with
    | zero => exact annulus_subset_unitBand _ h.1
    | succ r =>
      have hr := hu (trialSignedSlots e.val.1 (Sum.inl r))
      simpa only [signedTail,Equiv.symm_apply_apply,Sum.elim_inl,Fin.tail] using hr
  · intro t
    cases t using Fin.cases with
    | zero => exact annulus_subset_unitBand _ h.2.1
    | succ r =>
      have hr := hu (trialSignedSlots e.val.1 (Sum.inr r))
      simpa only [signedTail,Equiv.symm_apply_apply,Sum.elim_inr,Fin.tail] using hr

private theorem orbit_taylor_zero (f : Amp) (p : Space3) (d : Spins 3) (k : Shell 3)
    (h : ¬∀ t, k t ∈ annulus (B.2.2 t)) :
    orbitTaylorDensity B e ℓ f p d k = 0 := by
  obtain ⟨t,ht⟩ := not_forall.mp h
  have hzero : (∏ s, trialSignedScalar (e.val.1 s)
      ((annulus (B.2.2 s)).indicator f (k s) (d s))) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    simp [indicator_of_notMem ht,trialSignedScalar]
  rw [orbitTaylorDensity,hzero,zero_mul,mul_zero]

theorem orbit_calibration_five (f : Amp) (p : Space3) (a : Spins (o+2)) (b : Spins (i+2))
    (u : Shell (o+1)) (v : Shell (i+1)) :
    cis ⟪(∑ t, v t) - ∑ t, u t,p⟫_ℝ * orbitInterior B e ℓ f a b (u,v) =
    spinDelta (a 0) (b 0) * (orbitGramDensity c B.2.1 ℓ f p (a 1) (b 1) (u 0,v 0) *
      orbitTaylorDensity B e ℓ f p (trialSignedTail e.val.1 a b)
        (signedTail e.val.1 (Fin.tail u) (Fin.tail v))) := by
  by_cases h : einsteinInteriorAssigned B e u v
  · obtain ⟨hu,hv⟩ := orbit_assigned_unit B e h
    have hcut (t : Fin 3) :=
      indicator_of_mem (h.2.2 t) f
    rw [real_inner_comm, ← orbit_five_sum e.val.1 u v, inner_add_right, cis_add_delay]
    simp only [orbitInterior, orbitInteriorInput, indicator_of_mem hu, indicator_of_mem hv,
      einsteinInteriorCoefficient, ite_eq_left h, orbitGramDensity, localizedPair,
      indicator_of_mem h.1, indicator_of_mem h.2.1, orbitTaylorDensity, hcut]
    have hprod := orbit_five_prod e.val.1 f (Fin.tail (Fin.tail a)) (Fin.tail (Fin.tail b))
      (Fin.tail u) (Fin.tail v)
    change (∏ t, trialSignedScalar (e.val.1 t) (f
      (signedTail e.val.1 (Fin.tail u) (Fin.tail v) t) (trialSignedTail e.val.1 a b t))) = _ at hprod
    rw [hprod, Fin.prod_univ_succ (fun t => f (u t) (Fin.tail a t)),
      Fin.prod_univ_succ (fun t => f (v t) (Fin.tail b t))]
    simp only [column, tailKernel, trialSignedTail_eq, Fin.tail, Fin.succ_zero_eq_one, map_mul]
    ring
  · simp only [orbitInterior,einsteinInteriorCoefficient,ite_eq_right h,mul_zero]
    unfold einsteinInteriorAssigned at h
    rcases not_and_or.mp h with hu|h
    · simp [orbitGramDensity,localizedPair,hu]
    rcases not_and_or.mp h with hv|h
    · simp [orbitGramDensity,localizedPair,hv]
    rw [orbit_taylor_zero B e f p _ _ h,mul_zero,mul_zero]

end QG.Scalar.Dynamics.Einstein
