import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Dynamics.Einstein.Transport.OrbitPositiveTangent

/-! The exact live tangent on a fixed annular probe at a positive limiting restart. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open QG.Scalar.Geometry (AmpCore boundedReal_congr)
open QG.Scalar.Geometry.DifferenceProof (normCongr)
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist

set_option autoImplicit false

theorem orbit_annular_core (c : Constants) {g : Amp} (hg : Annular g) : AmpCore c (toEnergy c g) :=
  ⟨fun m => (newton_energy_label c m hg.1 (response_annular_label_weight hg (m + 1))).1,
    amplitude_of_ae_eq hg.1 (toAmp_toEnergy c g).symm⟩

/-- On each fixed annular probe the exact live tangent converges in
amplitude to the physical tangent of the positive limiting restart. -/
theorem orbit_exact_probe {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {F : Geometry.EinsteinFlow c} {r : ℝ} {U : Set History} {d h : ℕ → History} {i : ℕ}
    (hs : OrbitStability e) (hC : OrbitTangentControl F r) (hδ : 2 * e.small ≤ r)
    (hτ : 4 * e.time ≤ F.time) (hU : Canonical.GoodFamily e U)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n)) (hi : ∀ n, i < (h n).length)
    {u : Amp} {t : ℝ} (hu : SmoothEnergy u) (hp : 0 < xNorm 6 u)
    (hSize : xNorm 6 u ≤ e.small) (hTime : |t| * xNorm 6 u ≤ e.time)
    (hExact : ∀ m, Tendsto (fun n => xNorm m (Canonical.restart e (h n) i - u)) atTop (𝓝 0))
    (ht : Tendsto (fun n => waitTime (h n) i) atTop (𝓝 t))
    {R : ℕ → Tangent} (hR : ∀ n v, AmpCore c v →
      (R n).direct (toAmp c v) =ᵐ[volume]
        toAmp c (F.tangent (Canonical.restart e (h n) i) v (waitTime (h n) i)))
    {g : Amp} (hg : Annular g) :
    Amplitude (toAmp c (F.tangent u (toEnergy c g) t)) ∧
      Tendsto (fun n => normAmp ((R n).direct g - toAmp c (F.tangent u (toEnergy c g) t))) atTop (𝓝 0) := by
  have hRound := toAmp_toEnergy c g
  have hCore := orbit_annular_core c hg
  obtain ⟨hLimit, hConv⟩ := orbit_positive_tangent hs hC hδ hτ hU hd hm hi hu hp hSize hTime hExact ht hCore
  refine ⟨hLimit.2, hConv.congr fun n => ?_⟩
  have hExactProbe := (boundedReal_congr (R n).continuous.1 hg.1 hCore.2 hRound.symm).trans (hR n _ hCore)
  exact normCongr (hExactProbe.symm.sub EventuallyEq.rfl)

end QG.Scalar.Dynamics.Einstein
