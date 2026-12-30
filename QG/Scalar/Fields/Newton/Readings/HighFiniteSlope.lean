import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedGenerator

/-! The interaction slope and the exact label velocity at one finite-flight date. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow Geometry.Dirichlet Scattering QG.Scalar.Laboratory
open QG.Scalar.Geometry (coordinates_add coordinates_smul x_add x_smul toEnergy_X_two)
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private signed_label_to_energy from QG.Scalar.Laboratory.Newton.Shear.NewtonSignedGenerator

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

private theorem finite_free_label (c : Constants) (y : Amp) :
    Complex.I • weightAmp (fun k => c.hbar * ‖k‖) (toAmp c y) = newtonSignedLabel c y := by
  funext k
  let q := Real.sqrt (c.hbar * ‖k‖)
  have hq : q * q = c.hbar * ‖k‖ :=
    Real.mul_self_sqrt (mul_nonneg c.quantum.le (norm_nonneg _))
  have hqInv : (c.hbar * ‖k‖) * q⁻¹ = q := by
    by_cases hq₀ : q = 0
    · simp only [← hq, hq₀, zero_mul]
    · rw [← hq, mul_assoc, mul_inv_cancel₀ hq₀, mul_one]
  change Complex.I • (((c.hbar * ‖k‖ : ℝ) : ℂ) • (q⁻¹ • y k)) = Complex.I • (q • y k)
  rw [Complex.coe_smul, smul_smul, hqInv]

private theorem finite_signed_label_exact (c : Constants) (g : Amp) :
    -c.hbar • toAmp c (vectorField g) = newtonSignedLabel c g := by
  have hRound : toAmp c (toEnergy c (newtonSignedLabel c g)) = newtonSignedLabel c g := by
    funext k
    let q := Real.sqrt (c.hbar * ‖k‖)
    change q⁻¹ • (q • newtonSignedLabel c g k) = newtonSignedLabel c g k
    by_cases hq : q = 0
    · have hz : newtonSignedLabel c g k = 0 := by
        change Complex.I • (q • g k) = 0
        rw [hq, zero_smul, smul_zero]
      rw [hz, smul_zero, smul_zero]
    · exact inv_smul_smul₀ hq _
  rw [signed_label_to_energy] at hRound
  rw [← hRound]
  funext k
  change -c.hbar • ((Real.sqrt (c.hbar * ‖k‖))⁻¹ • vectorField g k) =
    (Real.sqrt (c.hbar * ‖k‖))⁻¹ • (-c.hbar • vectorField g k)
  exact smul_comm _ _ _

/-- Subtracting the free part from the full Hamiltonian gives the signed
interaction slope on every weighted label direction. Its signed label
together with the free label gives the full velocity, pointwise in momentum. -/
theorem high_finite_slope (c : Constants) (L : ℝ) {H : ↥freeSpace → ℝ} {a : Amp → ℝ}
    (hH : NewtonKernelPair H)
    (hVal : ∀ {f : Amp}, Amplitude f → ∀ hf : X 2 (toEnergy c f),
      H (trialStrongPoint hf) = normAmp (toEnergy c f)^2 + a f)
    {y g : Amp} (hy : X 2 y) (hf : Amplitude (toAmp c y)) (hg : X 2 g)
    (hGrad : newtonPoint g = newtonGradient H (newtonPoint y)) :
    let D := newtonSignedLabel c (g - y)
    Amplitude D ∧
      (∀ u : Amp, Amplitude u → (∀ k, Amplitude (weightAmp (labelWeight k) u)) →
        HasDerivAt (fun r : ℝ => a (toAmp c y + r • u)) (-2 * (pairAmp D u).im) 0) ∧
      ((-1 / c.hbar) * L) •
          (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) (toAmp c y) + D) =
        L • toAmp c (vectorField g) := by
  dsimp only
  have hDiff : X 2 (g - y) := x_sub hg hy
  refine ⟨amplitude_smul _ (toEnergy_X_two c hDiff).1, ?_, ?_⟩
  · intro u hu huW
    let f := toAmp c y
    have hRound : toEnergy c f =ᵐ[volume] y := toEnergy_toAmp c y
    have hy' : X 2 (toEnergy c f) := x_of_ae hy hRound.symm
    have hv : X 2 (toEnergy c u) := (newton_energy_label c 2 hu (huW 3)).1
    let x := trialStrongPoint hy'
    let v := trialStrongPoint hv
    have hx : x = newtonPoint y := by
      rw [newton_point_eq hy]
      exact Subtype.ext (SmallBranch.coordinates_congr hy' hy hRound)
    have hGrad' : newtonGradient H x = trialStrongPoint hg := by
      rw [hx, ← hGrad, newton_point_eq hg]
    have hSub : trialStrongPoint hg - x = trialStrongPoint hDiff := by
      rw [hx, newton_point_eq hy]
      exact Subtype.ext (coordinates_sub hg hy).symm
    have hDeriv : HasFDerivAt (fun p => H p - strongFree p)
        (trialWeakPhasePair (trialStrongPoint hDiff)) x := by
      have h := hH x
      rw [hGrad'] at h
      rw [← hSub, map_sub]
      exact h.fun_sub (strongFree_hasFDerivAt x)
    have hLine : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    have hd : HasDerivAt (fun r : ℝ => H (x + r • v) - strongFree (x + r • v))
        (trialWeakPhasePair (trialStrongPoint hDiff) (trialStrongPoint hv)) 0 :=
      hDeriv.comp_hasDerivAt_of_eq 0 hLine (by simp)
    rw [trialWeakPhasePair_physical, ← newton_signed_label_pair] at hd
    apply hd.congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ?_
    have hE : toEnergy c (f + t • u) = toEnergy c f + t • toEnergy c u := by
      funext k
      simp only [toEnergy, weightedAmp, Pi.add_apply, Pi.smul_apply, smul_add]
      rw [smul_comm (Real.sqrt (c.hbar * ‖k‖)) t]
    have ht : X 2 (toEnergy c (f + t • u)) := hE.symm ▸ x_add hy' (x_smul t hv)
    have hPoint : trialStrongPoint ht = x + t • v := by
      apply Subtype.ext
      change coordinates 2 (toEnergy c (f + t • u)) =
        coordinates 2 (toEnergy c f) + t • coordinates 2 (toEnergy c u)
      rw [hE, coordinates_add hy' (x_smul t hv), coordinates_smul t hv]
    change a (f + t • u) = H (x + t • v) - strongFree (x + t • v)
    rw [← hPoint, hVal (amplitude_add hf (line_valid hu t)) ht, strongFree_weakNorm,
      weakNorm_physical, add_sub_cancel_left]
  · have hSum : newtonSignedLabel c y + newtonSignedLabel c (g - y) = newtonSignedLabel c g := by
      funext k
      simp only [newtonSignedLabel, toEnergy, weightedAmp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_sub]
      abel
    have hScale : ((-1 / c.hbar) * L) * -c.hbar = L := by
      field_simp [c.quantum.ne']
    rw [finite_free_label, hSum, ← finite_signed_label_exact, smul_smul, hScale]

end QG.Scalar.Fields
