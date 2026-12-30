import QG.Scalar.Dynamics.Einstein.Response.ResponseHighWait
import QG.Scalar.Geometry.Dirichlet.StrongBounds

/-! `sp:II:dy:combined`. The coefficient of the radial increment is determined by the
actual gradient and the shear. Compare it with the retained rotation before taking the
limit, so that the logarithmic share need not converge. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open Canonical.BH.RegularFlow
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Geometry (coordinates_smul coordinates_add x_smul xNorm_le_coordinates xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (x_sub coordinates_sub)
open QG.Scalar.Laboratory (newton_energy_label)
open private toEnergy_add from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {Z : Realized c} {N j₀ : ℕ} {W : Windows}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {δ a : ℝ}
    {L b : ℕ → ℝ} {u : Amp} {q : ℕ → Amp}

theorem response_high_coefficient (e : Canonical.Background Z)
    (hw : Scheduled W j₀ w) (hc : ResponsePulseLimit e C w)
    (hL : Tendsto L atTop atTop) (T : ℝ)
    (hu : Amplitude u ∧ ∀ m, Amplitude (weightAmp (labelWeight m) u))
    (hq : ∀ n, X 0 (toEnergy c (q n)))
    (h : Tendsto (fun n => coordinates 0 (toEnergy c (q n)) -
      (1 - broadShare W δ a (L n) (b n)) •
        (responseFlightSource e u T - responseDriftPart c (L n) u T)) atTop (𝓝 0)) :
    Tendsto (fun n => xNorm 0 (toEnergy c
      (q n - broadShareComplement C w (broadShare W δ a (L n) (b n)) (L n) T u))) atTop (𝓝 0) := by
  let k (n : ℕ) := 1 - broadShare W δ a (L n) (b n)
  let D (n : ℕ) := broadFreeDrift (lateShear c) (L n)
  let A (n : ℕ) := broadFreeRotation C w (L n)
  let d (n : ℕ) := toEnergy c (freeFlight T (D n u) - D n (freeFlight T u))
  let v (n : ℕ) := freeFlight T (A n u) - A n (freeFlight T u)
  let P (n : ℕ) := coordinates 0 (toEnergy c (responseIncrement C w (L n) T u))
  let p := responseFlightSource e u T
  have limit : Tendsto P atTop (𝓝 p) := by
    obtain ⟨G,hG,hGeq,hGid⟩ := vacuum_gradient_extension e
    have hs (s : ℝ) := vacuumGradientSecond_eq_ray e hG hGeq
      (freeFlight_X s (newton_energy_label c 2 hu.1 (hu.2 3)).1)
    simpa only [p,responseFlightSource,P,responseIncrement,Function.comp_def,one_div,hs] using
      (response_primitive_limit e hG hGeq hGid C hw hc T hu.1 hu.2).comp hL
  have scaled : Tendsto (fun n => k n • (p - P n)) atTop (𝓝 0) := by
    have hd : Tendsto (fun n => ‖p - P n‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero] using (limit.const_sub p).norm
    refine squeeze_zero_norm (fun n => ?_) hd
    have hk := broad_share_unit W δ a (L n) (b n)
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ k n from sub_nonneg.mpr hk.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hk.1)
  obtain ⟨_,_,hD⟩ := response_drift_flight_bound (lateShear c) T
  obtain ⟨_,_,hA⟩ := response_rotation_bound C hw T
  let K := Real.sqrt (Fintype.card Component)
  have ha := ((h.add scaled).norm.const_mul K)
  rw [add_zero,norm_zero,mul_zero] at ha
  refine squeeze_zero' (.of_forall fun _ => xNorm_nonneg _ _) ?_ ha
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  have h₁ : X 0 (d n) := (hD hn hu.1 hu.1 hu.2 hu.2).1
  have h₂ : X 0 (toEnergy c (v n)) := (hA hn hu.1 hu.1 (hu.2 4) (hu.2 4)).1
  have hP : P n = coordinates 0 (d n) + coordinates 0 (toEnergy c (v n)) := by
    rw [← coordinates_add h₁ h₂]
    dsimp only [P,responseIncrement,broadFreePrimitive,d,v,D,A]
    rw [freeFlight_add_amp,← toEnergy_add]
    congr 2
    abel
  have hqv : toEnergy c (q n - k n • v n) =
      toEnergy c (q n) - k n • toEnergy c (v n) := by
    funext t
    simp only [toEnergy,weightedAmp,Pi.sub_apply,Pi.smul_apply,smul_sub]
    rw [smul_comm (Real.sqrt (c.hbar * ‖t‖)) (k n)]
  change xNorm 0 (toEnergy c (q n - k n • v n)) ≤
    K * ‖coordinates 0 (toEnergy c (q n)) - k n • (p - coordinates 0 (d n)) + k n • (p - P n)‖
  rw [hqv]
  apply (xNorm_le_coordinates (x_sub (hq n) (x_smul _ h₂))).trans_eq
  rw [coordinates_sub (hq n) (x_smul _ h₂),coordinates_smul _ h₂,hP,smul_sub,smul_sub,smul_add]
  congr 2
  abel

end QG.Scalar.Fields
