import QG.Scalar.Dynamics.Einstein.Opening.OpeningSymbol
import QG.Scalar.Dynamics.Einstein.Opening.OpeningScaled
import QG.Scalar.Dynamics.Einstein.Transport.OrbitCubicScale
import QG.Scalar.Dynamics.Einstein.Transport.OrbitProfileScale

/-! Homogeneity of the two parts of the classical speed when the
centre and both cutoffs are normalized together. This comparison
uses the same physical L and the same two finite lists. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {R : ℝ}

open private opening_scaled_pair from QG.Scalar.Dynamics.Einstein.Opening.OpeningScaled

variable (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (δ a : ℝ) (j : ℕ)
    {L : ℝ} {f : Amp}

private theorem orbit_profile_direction (hR : 0 < R) (u q z : ℝ) (X V : Amp) :
    broadProfileDirection (newtonColourLogFactor δ a u) (newtonColourAffineFactor δ u)
      (R^2*q) (R^2*z) (R • X) (R • V) =
    R⁻¹ • broadProfileDirection (newtonColourLogFactor (δ/R) a u)
      (newtonColourAffineFactor (δ/R) u) q z X V := by
  obtain ⟨hχ,hχ'⟩ := orbit_profile_log hR δ a u q
  obtain ⟨hψ,hψ'⟩ := orbit_profile_affine hR δ u z
  rw [broadProfileDirection,broadProfileDirection,hχ,hψ,← hχ',← hψ',smul_add,
    smul_smul,smul_smul,smul_smul,smul_smul]
  congr 2 <;> field_simp

private theorem orbit_near_scale (hR : 0 < R) (hL : 1 ≤ L) (hf : Amplitude f) (i : ℕ) :
    openingNearForce C w δ a j hL (line_valid hf R) i =ᵐ[volume]
        R^2 • openingNearForce C w (δ/R) a j hL hf i ∧
    broadNearDirection C w δ a j hL (line_valid hf R) i =ᵐ[volume]
        R^2 • broadNearDirection C w (δ/R) a j hL hf i := by
  let s := idealColourCutRadius w i
  let u := w.J i
  let q := newtonProfileCentre c L (r j) (1/s) f
  let z := newtonProfileCentre c L (r j) (u^32/s) f
  have hPair (t : ℝ) : newtonProfileCentre c L (r j) t (R • f) =
      R^2 * newtonProfileCentre c L (r j) t f := opening_scaled_pair R f _
  have hV (v : Space3 → ℝ) : Complex.I • weightAmp v (R • f) =
      R • (Complex.I • weightAmp v f) := by rw [weightAmp_real_smul,smul_comm]
  have hχ := (orbit_profile_log hR δ a u q).1
  have hψ := (orbit_profile_affine hR δ u z).1
  have hProf : openingProfile w δ a j L (R • f) i = openingProfile w (δ/R) a j L f i := by
    simp only [openingProfile,hPair]
    rw [hχ,hψ]
  have hVelocity := orbit_cubic_velocity C w i hL hf R
  constructor
  · rw [openingNearForce,openingNearForce,hProf,smul_comm (R^2)]
    exact hVelocity.const_smul _
  · simp only [broadNearDirection,newtonCubicDirection,hPair,hV]
    rw [orbit_profile_direction δ a hR,hχ,hψ,orbit_cubic_scalar C w i hL hf,
      smul_add,smul_smul,smul_smul]
    apply EventuallyEq.add
    · apply EventuallyEq.of_eq
      congr 1
      dsimp only [q,z,s,u]
      field_simp
    · rw [smul_comm (R^2)]
      exact hVelocity.const_smul _

theorem orbit_speed_scale (M T : Finset ℕ) (hR : 0 < R) (hL : 1 ≤ L) (hf : Amplitude f) :
    openingForce C w δ a j M T hL (line_valid hf R) =ᵐ[volume]
        R^2 • openingForce C w (δ/R) a j M T hL hf ∧
    openingSpeed C w δ a j M T hL (line_valid hf R) =ᵐ[volume]
        R^2 • openingSpeed C w (δ/R) a j M T hL hf := by
  have sumEq {u v : ℕ → Amp} {I : Finset ℕ}
      (h : ∀ i, u i =ᵐ[volume] R^2 • v i) :
      ∑ i ∈ I, u i =ᵐ[volume] R^2 • ∑ i ∈ I, v i := by
    rw [Finset.smul_sum]
    filter_upwards [(Finset.eventually_all I).mpr fun i _ => h i] with k hk
    rw [Finset.sum_apply,Finset.sum_apply]
    exact Finset.sum_congr rfl hk
  have hMiddle : middleSpeed C w T hL (line_valid hf R) =ᵐ[volume]
      R^2 • middleSpeed C w T hL hf := sumEq fun i => orbit_cubic_velocity C w i hL hf R
  have hNear := orbit_near_scale C w δ a j hR hL hf
  unfold openingForce openingSpeed
  rw [smul_add,smul_add]
  exact ⟨(sumEq fun i => (hNear i).1).add hMiddle,(sumEq fun i => (hNear i).2).add hMiddle⟩

end QG.Scalar.Dynamics.Einstein
