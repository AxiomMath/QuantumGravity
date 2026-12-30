import QG.Scalar.Dynamics.Einstein.Transport.OrbitPass
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitFit

/-! Each colour changes the energy coordinate by o(1) in every
fixed order, also when the limiting incoming energy is positive. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private pass_time from QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {W : Windows} {N j₀ : ℕ} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {δ a : ℝ} {j : ℕ → ℕ} {sign : Bool}
    {L : ℕ → ℝ} {x y : ℕ → Amp} {f : ℕ → ℝ → Amp}

open QG.Scalar.Geometry (xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open QG.Scalar.Laboratory (newton_energy_label)

theorem OrbitFit.trans {z : ℕ → Amp} (hxy : OrbitFit c L x y) (hyz : OrbitFit c L y z)
    (hz : ∀ n, SmoothEnergy (z n)) : OrbitFit c L x z := by
  refine ⟨hxy.fitted,fun m => ?_⟩
  have hAdd := (hxy.close m).add (hyz.close m)
  rw [add_zero] at hAdd
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hAdd
  have hy := hyz.fitted.smooth n m
  simpa only [sub_add_sub_cancel] using
    xNorm_add_le (x_sub (hxy.fitted.smooth n m) hy) (x_sub hy (hz n m))

theorem OrbitArc.fit (h : OrbitArc C w δ a j sign L x f)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) x)
    {t : ℝ} (ht : |t| ≤ 1) :
    OrbitFit c L (fun n => toEnergy c (f n t)) (fun n => toEnergy c (x n)) := by
  refine ⟨(orbit_entry_labels W hL (h.end_entry hw hL hx ht)).1,fun m => ?_⟩
  let g (n : ℕ) := f n t - x n
  have hW : Tendsto (fun n => normAmp (weightAmp (labelWeight (m+1)) (g n))) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => .of_forall fun _ => ha.trans_le (Real.sqrt_nonneg _),?_⟩
    intro ε hε
    obtain ⟨D,hD,hIn⟩ := (orbit_bounded_input hx).size (m+1+2)
    have hη := div_pos hε (by positivity : 0 < D+1)
    filter_upwards [hIn,h.drift (m+1) _ hη] with n hn hd
    rw [mul_one] at hn
    refine (hd t (abs_le.mp ht)).trans_lt ?_
    exact (mul_lt_mul_of_pos_left (hn.trans_lt (lt_add_one _)) hη).trans_eq
      (div_mul_cancel₀ ε (by positivity))
  have hp := hW.const_mul (Real.sqrt c.hbar)
  rw [mul_zero] at hp
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hp
  have he : toEnergy c (f n t) - toEnergy c (x n) = toEnergy c (g n) :=
    funext fun _ => (smul_sub _ _ _).symm
  have hg : Amplitude (weightAmp (labelWeight (m+1)) (g n)) := by
    dsimp only [g]
    rw [weightAmp_sub]
    exact amplitude_sub (h.weighted n t _) (hx.input.weighted n _)
  rw [he]
  exact (newton_energy_label c m (amplitude_sub (h.valid n t) (hx.input.valid n)) hg).2

theorem OrbitPass.fit (h : OrbitPass C w δ a j sign L x y)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) x) :
    OrbitFit c L (fun n => toEnergy c (y n)) (fun n => toEnergy c (x n)) := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  have ht := pass_time sign
  exact (hg.fit hw hL (hf.end_entry hw hL hx ht) ht).trans (hf.fit hw hL hx ht)
    (orbit_entry_labels W hL hx).1.smooth

end QG.Scalar.Dynamics.Einstein
