import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearZero
import QG.Scalar.Dynamics.Einstein.Transport.OrbitPassFit
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryKick

/-! Removing the physical shear after a signed colour pass.
Vanishing is tested in energy coordinates, allowing arbitrary
bounded infrared occupation at the entrance and exit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open MeasureTheory
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (xNorm_eq_of_ae xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add)
open QG.Scalar.Laboratory (newton_energy_label)
open private orbit_moment_bounds from QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {L : ℕ → ℝ} {x y : ℕ → Amp}

/-- The shift is unchanged by adding the drift configuration. -/
theorem orbit_undo_kick (A : Shear c) {l : ℝ} (hl : 0 < l) {g : Amp} (hg : Amplitude g) :
    responseUndo A l (scaleKickCentre A l g) = g := by
  let kick (f : Amp) := dilate l ((l : ℂ) • f)
  let drift := (A.form (shift (kick g))).drift (-1 / c.hbar)
  let q := (l⁻¹ : ℂ) • configuration ((dilationFrame hl).symm drift)
  have hKick {f : Amp} (hf : Amplitude f) : Amplitude (kick f) :=
    dilate_valid hl (amplitude_smul _ hf)
  have hConfig : kick q =ᵐ[volume] configuration drift := by
    dsimp only [kick,q]
    rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hl.ne'),one_smul]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (dilationFrame_configuration hl ((dilationFrame hl).symm drift)).symm
  have hAdd : kick (g + q) =ᵐ[volume] kick g + configuration drift := by
    have hEq : kick (g + q) = kick g + kick q := by
      funext k i
      simp [kick,dilate,mul_add]
    rw [hEq]
    exact EventuallyEq.rfl.add hConfig
  have hValid : Amplitude (g + q) := amplitude_add hg (amplitude_smul _ (config_valid _))
  have hShift : shift (kick (g + q)) = shift (kick g) := by
    have hDrift := config_valid drift
    rw [shift_congr (hKick hValid) (amplitude_add (hKick hg) hDrift) hAdd,
      shift_add (hKick hg) hDrift,shift_config,add_zero]
  have hFirst : scaleKickCentre A l g = g + q := by
    rw [scaleKickCentre,dite_eq_left hl]
    rfl
  rw [hFirst,responseUndo,scaleKickCentre,dite_eq_left hl,responseLargeKickCenterLabel]
  change g + q - (g + q + (l⁻¹ : ℂ) • configuration ((dilationFrame hl).symm
    ((A.form (shift (kick (g + q)))).drift (-1 / c.hbar))) - (g + q)) = g
  rw [hShift]
  change g + q - (g + q + q - (g + q)) = g
  abel

theorem orbit_entry_all_zero (W : Windows) (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x)
    (h₀ : Tendsto (fun n => normAmp (toEnergy c (x n))) atTop (𝓝 0)) :
    ∀ m, Tendsto (fun n => xNorm m (toEnergy c (x n))) atTop (𝓝 0) := by
  apply xNorm_tendsto_zero_of_normAmp (orbit_entry_labels W hL hx).1.smooth _ h₀
  intro m
  obtain ⟨B,_,hB⟩ := orbit_moment_bounds (orbit_bounded_input hx) (m+1)
  exact ⟨Real.sqrt c.hbar * B,fun n =>
    (newton_energy_label c m (hx.input.valid n) (hx.input.weighted n (m+1))).2.trans
      (mul_le_mul_of_nonneg_left (hB n) (Real.sqrt_nonneg _))⟩

theorem OrbitFit.zero_iff (h : OrbitFit c L x y) (hy : ∀ n, SmoothEnergy (y n)) (m : ℕ) :
    Tendsto (fun n => xNorm m (x n)) atTop (𝓝 0) ↔
      Tendsto (fun n => xNorm m (y n)) atTop (𝓝 0) := by
  have hs (n : ℕ) := h.fitted.smooth n m
  have hd (n : ℕ) := x_sub (hs n) (hy n m)
  constructor
  · intro hx
    have hSum := hx.add (h.close m)
    rw [add_zero] at hSum
    exact squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => by
      simpa only [sub_sub_cancel] using xNorm_sub_le_add (hs n) (hd n)) hSum
  · intro hz
    have hSum := (h.close m).add hz
    rw [add_zero] at hSum
    exact squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => by
      simpa only [sub_add_cancel] using xNorm_add_le (hd n) (hy n m)) hSum

end QG.Scalar.Dynamics.Einstein
