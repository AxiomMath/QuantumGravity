import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarBank
import QG.Scalar.Fields.Energy.Traces.RegularEnergySignedLocalProbe

/-! Pay the two-profile Plancherel price on the existing depthwise probe bank. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)
open private exists_annular_energy_probe_bound from QG.Scalar.Geometry.Radial.Mesh.RadialActivationFractionCost

/-- The pointwise Fourier price used by the existing annular profile bound. -/
def registeredTraceAnnularPrice (p : Amp) : ℝ := by
  classical
  exact if h : Annular p then (exists_annular_energy_probe_bound h).choose else 0

theorem registeredTrace_annularPrice_spec {p : Amp} (h : Annular p) :
    0 ≤ registeredTraceAnnularPrice p ∧
      ∀ k, ‖p k sc‖ ≤ registeredTraceAnnularPrice p * Real.sqrt (units.hbar * ‖k‖) := by
  simpa [registeredTraceAnnularPrice, h] using
    (exists_annular_energy_probe_bound h).choose_spec

variable {s : Schedule} {j : ℕ}

/-- One price bounds the probe count, the stochastic probe norms, and the
two deterministic probe norms used before compression. -/
def registeredTraceProbePrice (S : Stage s j) : ℝ :=
  ∑ i, (1 + normAmp (S.probe i) + normAmp (toAmp units (S.probe i)) +
    registeredTraceAnnularPrice (S.probe i))

private theorem registeredTraceProbePrice_term_nonneg (S : Stage s j) (i : Fin S.count) :
    0 ≤ 1 + normAmp (S.probe i) + normAmp (toAmp units (S.probe i)) +
      registeredTraceAnnularPrice (S.probe i) := by
  have h := (registeredTrace_annularPrice_spec (S.probes i).1).1
  unfold normAmp
  positivity

theorem registeredTraceProbePrice_nonneg (S : Stage s j) : 0 ≤ registeredTraceProbePrice S :=
  Finset.sum_nonneg fun i _ => registeredTraceProbePrice_term_nonneg S i

theorem registeredTraceProbePrice_bound (S : Stage s j) :
    (S.count : ℝ) ≤ registeredTraceProbePrice S ∧
      ∀ i, normAmp (S.probe i) ≤ registeredTraceProbePrice S ∧
        normAmp (toAmp units (S.probe i)) ≤ registeredTraceProbePrice S ∧
        registeredTraceAnnularPrice (S.probe i) ≤ registeredTraceProbePrice S := by
  have h₁ (i : Fin S.count) : 0 ≤ normAmp (S.probe i) := Real.sqrt_nonneg _
  have h₂ (i : Fin S.count) : 0 ≤ normAmp (toAmp units (S.probe i)) := Real.sqrt_nonneg _
  have h₃ (i : Fin S.count) := (registeredTrace_annularPrice_spec (S.probes i).1).1
  refine ⟨?_, fun i => ?_⟩
  · unfold registeredTraceProbePrice
    rw [← show (∑ _i : Fin S.count, (1 : ℝ)) = (S.count : ℝ) by simp]
    exact Finset.sum_le_sum fun i _ => by linarith only [h₁ i, h₂ i, h₃ i]
  · have hTerm := Finset.single_le_sum
      (f := fun j => 1 + normAmp (S.probe j) + normAmp (toAmp units (S.probe j)) +
        registeredTraceAnnularPrice (S.probe j))
      (fun j _ => registeredTraceProbePrice_term_nonneg S j) (Finset.mem_univ i)
    change _ ≤ registeredTraceProbePrice S at hTerm
    exact ⟨by linarith only [hTerm, h₂ i, h₃ i],
      by linarith only [hTerm, h₁ i, h₃ i], by linarith only [hTerm, h₁ i, h₂ i]⟩

theorem registeredTraceProbePrice_match {t : Schedule} {k : ℕ}
    {S : Stage s j} {T : Stage t k} (h : RegularEnergyGateProbeMatch T S) :
    registeredTraceProbePrice S = registeredTraceProbePrice T := by
  classical
  unfold registeredTraceProbePrice
  refine Finset.sum_equiv (finCongr h.count) (by simp) ?_
  intro i _
  rw [h.probe]
  rfl

/-- The paid bank controls each actual Lebesgue Plancherel profile and
its pointwise deterministic energy price. -/
theorem registeredTrace_installed_annular_profile (S : Stage s j) (i : Fin S.count)
    {z : Amp} (hz : Amplitude z) (he : Amplitude (toEnergy units (scalar z))) :
    let f (y : Space3) := pairAmp (S.probe i) (scalar (DS.translate y z))
    let K := registeredTraceProbePrice S
    MemLp f 2 volume ∧
      (∀ y, ‖f y‖ ≤ K * normAmp (toEnergy units (scalar z))) ∧
      (∫ y, ‖f y‖ ^ (2 : ℕ)) ≤
        (2 * Real.pi) ^ (3 : ℕ) * (K ^ 2 * normAmp (toEnergy units (scalar z)) ^ 2) := by
  intro f K
  obtain ⟨hNorm, hPoint, hL₂⟩ := signedLocal_annular_profile (S.probes i).1 hz he
    (registeredTrace_annularPrice_spec (S.probes i).1).2
  obtain ⟨_, hE, hFourier⟩ := registeredTraceProbePrice_bound S |>.2 i
  refine ⟨hNorm, fun y => (hPoint y).trans (mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg _)),
    hL₂.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (registeredTrace_annularPrice_spec (S.probes i).1).1 hFourier 2)
    (sq_nonneg _)) (by positivity)

end QG.Scalar.Fields
