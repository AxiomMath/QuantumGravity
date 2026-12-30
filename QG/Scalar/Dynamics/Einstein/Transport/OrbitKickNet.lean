import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickTangentCompact
import QG.Scalar.Dynamics.Einstein.Transport.OrbitProbeNet

/-! Total boundedness for kicks with moving centres and probes. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist

set_option autoImplicit false

/-- Fixed annular centre and probe comparisons extend to a moving fitted
centre with a fixed annular approximation and a totally bounded probe range. -/
theorem orbit_kick_net {c : Constants} (A : Shear c) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n)
    {y v : ℕ → Amp} (hy : FittedCentre c L y) (hv : ∀ n, Amplitude (v n))
    (hyBound : ∃ M : ℝ, ∀ᶠ n in atTop, xNorm 2 (y n) ≤ M)
    (hc : ∃ B ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ f, Annular f ∧ normAmp f ≤ B ∧
      ∀ᶠ n in atTop, xNorm 2 (y n - toEnergy c f) ≤ ε)
    (hCompact : TotallyBounded (range fun n => ampLp (v n)))
    (hFixed : ∀ f g : Amp, Annular f → Annular g →
      TotallyBounded (range fun n => ampLp
        ((kickTangent A (hl n) (toAmp c (toEnergy c f))).direct g))) :
    TotallyBounded (range fun n => ampLp ((kickTangent A (hl n) (toAmp c (y n))).direct (v n))) := by
  obtain ⟨N, hN⟩ := hCompact.isBounded.exists_norm_le
  have hvBound : ∃ N : ℝ, ∀ᶠ n in atTop, normAmp (v n) ≤ N :=
    ⟨N, Eventually.of_forall fun n => (ampLp_norm (hv n)).symm.trans_le (hN _ (mem_range_self n))⟩
  refine kick_tangent_compact A hl hy hv hyBound hvBound ?_
  intro ε hε
  obtain ⟨_, _, hCentre⟩ := hc
  obtain ⟨f, hf, _, hCentreClose⟩ := hCentre ε hε
  obtain ⟨S, hFinite, hAnnular, hCover⟩ := orbit_probe_net hv hCompact hε
  have hProbe (n : ℕ) : ∃ g : S, normAmp (v n - g.val) ≤ ε := by
    obtain ⟨g, hg, hNear⟩ := hCover n
    exact ⟨⟨g, hg⟩, hNear⟩
  choose g hProbeClose using hProbe
  let : Finite S := hFinite
  have hEnergy := (newton_energy_label c 2 hf.1 (response_annular_label_weight hf 3)).1
  refine ⟨fun _ => toEnergy c f, fun n => (g n).val, fun _ => hEnergy,
    fun _ => (amplitude_congr (toAmp_toEnergy c f)).mpr hf.1,
    fun n => (hAnnular _ (g n).property).1, hCentreClose.mono (fun n hn => ⟨hn, hProbeClose n⟩), ?_⟩
  apply (totallyBounded_iUnion.mpr (fun a : S => hFixed f a.val hf (hAnnular _ a.property))).subset
  rintro _ ⟨n, rfl⟩
  exact mem_iUnion.mpr ⟨g n, mem_range_self n⟩

end QG.Scalar.Dynamics.Einstein
