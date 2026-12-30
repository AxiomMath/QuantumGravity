import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFieldLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationStraightComparison
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFamily

/-! From the strong velocity limit to the signed endpoint. A possible
bad date is selected before extracting a compact subsequence. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open Scattering Scattering.ParticleCalibration
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (x_add x_smul)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {w : ℕ → ℝ} {hw : ∀ j, 0 < w j} {c : Constants}
    {W : Windows} {first i : ℕ} {start D : ℝ} {L : ℕ → ℝ}

open OrbitBank

local notation "Ical" => uIcc (0:ℝ) (-1)

theorem OrbitWidths.line_limit (h : OrbitWidths c hw)
    (cal : Calibration c W start D first (einsteinTable c w hw))
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    {r r' : ℝ} (hr : Small c r) (hle : r' ≤ r)
    {x a : ℕ → Amp} {y : ℕ → ℝ → Amp} (flow : Family (row W first i hw hl) c r' x y)
    (ha : ∀ n, X 2 (a n)) (hStart : Tendsto (fun n => normAmp (x n - a n)) atTop (𝓝 0))
    (v : Amp) :
    let M n := OrbitMask.bank W first i (hl n)
    let u n := orbitCorrection c (M n) v
    (∀ n, orbitCorrection c (M n) (a n) = u n) →
    (∀ n, ∀ t ∈ Ical, xNorm 2 (a n + t • u n) ≤ r) →
    (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ t : ℕ → ℝ, (∀ n, t n ∈ Ical) →
      ∀ hx : ∀ n, Amplitude (a (φ n) + t n • u (φ n)),
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ b : ↥screenSpace,
          Tendsto (fun n => orbitPoint (hx (ψ n))) atTop (𝓝 b)) →
    Tendsto (fun n => normAmp (y n (-1) - (a n - u n))) atTop (𝓝 0) := by
  intro M u hFix hCap hCompact
  let S := row W first i hw hl
  have hu (n : ℕ) : X 2 (u n) := orbit_correction_X c _ v
  have hX (n : ℕ) (t : ℝ) := x_add (ha n) (x_smul t (hu n))
  have hv (n : ℕ) (t : ℝ) := (amplitude_norm_of_order (hX n t)).1
  have hEq (n : ℕ) (t : ℝ) : orbitCorrection c (M n) (a n + t • u n) = u n :=
    (orbit_correction_add_configuration c (M n) (ha n) t _).trans (hFix n)
  refine tendsto_order.mpr ⟨fun _ h₀ => .of_forall fun _ => h₀.trans_le (Real.sqrt_nonneg _), ?_⟩
  intro ε hε
  have hUniform : ∀ᶠ n in atTop, ∀ t ∈ Ical,
      normAmp ((S n).field c (orbitPoint (hv n t)) - u n) ≤ ε/4 := by
    apply orbit_uniform_select
    intro φ hφ t ht
    obtain ⟨ψ,hψ,b,hb⟩ := hCompact φ hφ t ht (fun n => hv (φ n) (t n))
    have hLim := h.field_limit cal i ((hL.comp hφ).comp hψ.tendsto_atTop)
      (fun n => hl (φ (ψ n))) (fun n => hv (φ (ψ n)) (t (ψ n)))
      (fun n => hX (φ (ψ n)) (t (ψ n))) hb
      (fun n => hCap (φ (ψ n)) (t (ψ n)) (ht (ψ n)))
    obtain ⟨n,hn⟩ := (hLim.eventually_le_const (by positivity : 0 < ε/4)).exists
    refine ⟨ψ n,?_⟩
    change normAmp ((S (φ (ψ n))).field c (orbitPoint (hv (φ (ψ n)) (t (ψ n)))) -
      orbitCorrection c (M (φ (ψ n))) (a (φ (ψ n)) + t (ψ n) • u (φ (ψ n)))) ≤ ε/4 at hn
    rwa [hEq] at hn
  filter_upwards [flow.flow,hUniform,hStart.eventually_lt_const (by positivity : 0 < ε/4)]
    with n hn hRow hd
  exact (hn.straight hr hle (ha n) (hu n) (hCap n) (by positivity : 0 ≤ ε/4)
    (fun t ht _ => hRow t ht)).trans_lt (by linarith only [hd])

end QG.Scalar.Dynamics.Einstein
