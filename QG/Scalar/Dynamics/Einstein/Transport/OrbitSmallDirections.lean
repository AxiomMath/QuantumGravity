import QG.Scalar.Dynamics.Einstein.Transport.OrbitCompareNet
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFreeDirections
import QG.Scalar.Integration.Calibration.CutWeylDriftBudget

/-! Forward particle directions for a high wait at a vanishing centre. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (TangentBound tangentId)
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private kick_rotation_limit from QG.Scalar.Dynamics.Einstein.Transport.OrbitFreeDirections

set_option autoImplicit false

/-- Free comparison on fixed annular amplitudes gives the forward particle
comparison for a uniformly bounded high-wait tangent on the actual suffixes. -/
theorem particle_directions_small {c : Constants} {L : ℕ → ℝ} {y z : ℕ → Amp}
    {R V : ℕ → Tangent} (A : Shear c) (hl : ∀ n, 0 < L n)
    (hy : FittedCentre c L y) (hz : FittedCentre c L z)
    (hY : Tendsto (fun n => xNorm 2 (y n)) atTop (𝓝 0))
    (hZ : Tendsto (fun n => xNorm 2 (z n)) atTop (𝓝 0))
    (hR : RotationLimit R) (hV : RotationLimit V)
    (h : ℕ → History) (T : History → Tangent) (i : ℕ) (t : ℕ → ℝ)
    (hFlight : ∀ f, Probe c f →
      TotallyBounded (Set.range fun n => ampLp (suffixLabel T h i n f)) ∧
      TotallyBounded (Set.range fun n => ampLp (suffixLabel T h (i + 1) n f)) ∧
      Tendsto (fun n => normAmp (freeFlight (t n) (suffixLabel T h i n f) -
        suffixLabel T h (i + 1) n f)) atTop (𝓝 0))
    {W : ℕ → Tangent} (hW : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (W n))
    (hSmall : ∀ g, Annular g →
      Tendsto (fun n => normAmp ((W n).direct g - freeFlight (t n) g)) atTop (𝓝 0)) :
    ParticleDirections c T h i (particleTangent A hl y R) W (particleTangent A hl z V) := by
  have hBare : ParticleDirections c T h i (fun _ => tangentId) W (fun _ => tangentId) := by
    intro f hf
    let u (n : ℕ) := suffixLabel T h i n f
    let v (n : ℕ) := suffixLabel T h (i + 1) n f
    have hSuffix (j n : ℕ) : Amplitude (suffixLabel T h j n f) :=
      mapValid (T ((h n).take j)).continuous.1 (mapValid (T (h n)).continuous.2 hf.1)
    have hCompare : Tendsto (fun n => normAmp ((W n).direct (u n) - freeFlight (t n) (u n))) atTop (𝓝 0) :=
      orbit_compare_net (Q := fun n => freeCutTangent (t n)) hW
        ⟨1, Eventually.of_forall fun n => freeCutTangent_bound (t n)⟩ hSmall
        (hSuffix i) (hFlight f hf).1
    have hFlightLimit := (hFlight f hf).2.2
    change Tendsto (fun n => normAmp (freeFlight (t n) (u n) - v n)) atTop (𝓝 0) at hFlightLimit
    change Tendsto (fun n => normAmp ((W n).direct (u n) - v n)) atTop (𝓝 0)
    refine tendsto_order.mpr ⟨fun a ha => .of_forall fun n => ha.trans_le (Real.sqrt_nonneg _), ?_⟩
    intro ε hε
    filter_upwards [hCompare.eventually_lt_const (half_pos hε),
      hFlightLimit.eventually_lt_const (half_pos hε)] with n hFirst hSecond
    have hWValid : Amplitude ((W n).direct (u n)) := mapValid (W n).continuous.1 (hSuffix i n)
    have hFreeValid : Amplitude (freeFlight (t n) (u n)) := freeFlight_valid (t n) (hSuffix i n)
    have hExitValid : Amplitude (v n) := hSuffix (i + 1) n
    have hTriangle := normAmp_add_bound (amplitude_sub hWValid hFreeValid) (amplitude_sub hFreeValid hExitValid)
    rw [sub_add_sub_cancel] at hTriangle
    exact hTriangle.trans_lt ((add_lt_add hFirst hSecond).trans_eq (add_halves ε))
  have hEntry : RotationLimit (particleTangent A hl y R) :=
    (kick_rotation_limit A hl hy hY).trans hR
  have hExit : RotationLimit (particleTangent A hl z V) :=
    (kick_rotation_limit A hl hz hZ).trans hV
  have hFinal := hBare.rotation hEntry hExit hW (fun f hf => ⟨(hFlight f hf).1, (hFlight f hf).2.1⟩)
  exact hFinal

end QG.Scalar.Dynamics.Einstein
