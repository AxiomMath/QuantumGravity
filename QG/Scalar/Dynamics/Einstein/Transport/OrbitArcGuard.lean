import QG.Scalar.Dynamics.Einstein.Transport.OrbitArc
import QG.Scalar.Dynamics.Einstein.Transport.OrbitForceGuard
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyReverse
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadEnergyDrift

/-! Frequency and energy margins along the bounded signed orbit. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private opening_energy_budget from QG.Scalar.Dynamics.Einstein.Opening.OpeningGrowth

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {W : Windows} {N j₀ : ℕ} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {δ a : ℝ} {j : ℕ → ℕ} {z : Bool}
    {L : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp} {A : ℝ}

/-- Absolute and relative margins for the moving guards. Both estimates
include the endpoints of either signed arc. -/
theorem OrbitArc.guard (h : OrbitArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hA : 0 < A) (hj : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (-1:ℝ) 1,
      normAmp (weightAmp (fun k => ‖k‖) (x n))^2 ≤
        4 * normAmp (weightAmp (fun k => ‖k‖) (f n t))^2 ∧
      |xNorm 0 (toEnergy c (f n t))^2 - xNorm 0 (toEnergy c (x n))^2| ≤
        ε * xNorm 0 (toEnergy c (x n))^2 := by
  let η := min (ε/6) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/2 := min_le_right ..
  obtain ⟨R,hR,hMotion⟩ := h.motion
  filter_upwards [hMotion,hj,hL.eventually
    (orbit_physical_force C hw measurable_norm (.inl rfl) hδ ha hA hR
      (by norm_num : (0:ℝ) < 1/4)),
    hL.eventually (orbit_physical_force C hw (ω := fun k => Real.sqrt (c.hbar * ‖k‖))
      (by fun_prop) (.inr rfl) hδ ha hA hR hη)]
    with n hMove hTop hForce hEnergy
  obtain ⟨hl,M,T,hRet,hMove⟩ := hMove
  let g (s : ℝ) := openingSpeed C w δ a (j n) M T hl (h.valid n s)
  let u (s : ℝ) := openingForce C w δ a (j n) M T hl (h.valid n s)
  have hg (s : ℝ) := opening_speed_support C w δ a (j n) M T hl (h.valid n s) (h.weighted n s)
  have hu (s : ℝ) := opening_force_valid C w δ a (j n) M T hl (h.valid n s) (h.weighted n s)
  have hF (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) :=
    hForce hl hRet hTop (h.valid n s) (h.weighted n s)
      (broad_frequency_valid (h.valid n s) (h.weighted n s 1)).1 (hMove s hs).1
  have hE (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) :=
    hEnergy hl hRet hTop (h.valid n s) (h.weighted n s)
      (opening_energy_budget c (h.valid n s) (h.weighted n s 1)).1 (hMove s hs).1
  have hDiag (s : ℝ) := opening_speed_diagonal C w δ a (j n) M T hl (h.valid n s)
  have hGrow := broad_frequency_reverse (zero_lt_one.trans_le hl) (g := g) (u := u)
    (h.valid n) (fun s => h.weighted n s 1) (fun s _ => (hg s).1)
    (fun s _ => (hg s).2.1 1) (fun s hs => (hF s hs).1)
    (fun s hs => (hMove s hs).2 1) (fun s _ => hDiag s) (fun s hs => (hF s hs).2)
  have hDrift := broad_energy_drift c (zero_lt_one.trans_le hl) hη hη' (g := g) (u := u)
    (h.valid n) (fun s => h.weighted n s 1) (fun s _ => (hg s).1)
    (fun s _ => (hg s).2.1 1) (fun s _ => (hu s).1) (fun s _ => (hu s).2 1)
    (fun s hs => (hMove s hs).2 1) (fun s _ => hDiag s) (fun s hs => (hE s hs).2)
  intro t ht
  constructor
  · have hS := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hGrow t ht) 2
    rw [h.start, mul_pow] at hS
    norm_num at hS
    exact hS
  · have hD := hDrift t ht
    rw [h.start] at hD
    let a := normAmp (toEnergy c (f n t))
    let b := normAmp (toEnergy c (x n))
    have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
    have hb₀ : 0 ≤ b := Real.sqrt_nonneg _
    have hM : a + b ≤ 3*b := by
      have hHalf := mul_le_mul_of_nonneg_right hη' hb₀
      change |a-b| ≤ 2 * η * b at hD
      linarith only [(abs_le.mp hD).2,hHalf]
    rw [xNorm_zero_eq_normAmp,xNorm_zero_eq_normAmp]
    change |a^2-b^2| ≤ ε * b^2
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg ha₀ hb₀)]
    calc
      _ ≤ 3*b*(2*η*b) := mul_le_mul hM hD (abs_nonneg _) (by positivity)
      _ = (6*η)*b^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [show η ≤ ε/6 from min_le_left ..])
        (sq_nonneg _)

/-- The radial part is imaginary and drops out. The small annular forcing
therefore controls the square without an infrared count cutoff. -/
theorem OrbitArc.frequency (h : OrbitArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hA : 0 < A) (hj : ∀ᶠ n in atTop, r (j n) ≤ A*L n) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (-1:ℝ) 1,
      normAmp (weightAmp (fun k => ‖k‖) (f n s))^2 ≤
        4 * normAmp (weightAmp (fun k => ‖k‖) (x n))^2 := by
  obtain ⟨R,hR,hMotion⟩ := h.motion
  filter_upwards [hMotion,hj,hL.eventually
    (orbit_physical_force C hw measurable_norm (.inl rfl) hδ ha hA hR
      (by norm_num : (0:ℝ) < 1/2))]
    with n hMove hTop hForce
  obtain ⟨hl,M,T,hRet,hMove⟩ := hMove
  let g (s : ℝ) := openingSpeed C w δ a (j n) M T hl (h.valid n s)
  let u (s : ℝ) := openingForce C w δ a (j n) M T hl (h.valid n s)
  have hg (s : ℝ) := opening_speed_support C w δ a (j n) M T hl (h.valid n s) (h.weighted n s)
  have hu (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) :=
    hForce hl hRet hTop (h.valid n s) (h.weighted n s)
      (broad_frequency_valid (h.valid n s) (h.weighted n s 1)).1 (hMove s hs).1
  have hGrow := broad_frequency_growth (zero_lt_one.trans_le hl) (g := g) (u := u)
    (h.valid n) (fun s => h.weighted n s 1) (fun s _ => (hg s).1)
    (fun s _ => (hg s).2.1 1) (fun s hs => (hu s hs).1)
    (fun s hs => (hMove s hs).2 1)
    (fun s _ => opening_speed_diagonal C w δ a (j n) M T hl (h.valid n s))
    (fun s hs => (hu s hs).2)
  intro s hs
  have hS := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hGrow s hs) 2
  rw [h.start, mul_pow] at hS
  norm_num at hS
  exact hS

end QG.Scalar.Dynamics.Einstein
