import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyCoherent
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
import QG.Scalar.Fields.Returns.Laws.CoherentPowers
import QG.Canonical.CarrierLabels

/-! Exact calibration of the ordinary coherent entrance against the quadratic
    energy of the original Schwartz label. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Geometry QG.Scalar.Geometry.Dirichlet
open private energyWeight energyWeight_valid expVec_energy_bound
  from QG.Scalar.Fields.Returns.Laws.CoherentPowers
open private pair_weight_squared from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
open private energyData_amplitude from QG.Scalar.Geometry.Normalization.LabelHessian

/-- The root energy square of the ordinary vacuum line is precisely the
    original free energy, including at arbitrarily small signed strength. -/
theorem relativeEntry_ordinary_root {H : Hilbert} (c : Constants) (S : Sectors H)
    (z : Label) (b : ℝ) :
    ∃ q, Graph (S.fock c.hbar).energy.root
      (S.displacement (b • amplitude c.hbar z) S.vac) q ∧
      ‖q‖ ^ 2 = b ^ 2 * freeEnergy z := by
  let a := b • z
  let f := amplitude c.hbar a
  let E := (S.fock c.hbar).energy
  have hf : Amplitude f := amplitude_valid c.quantum a
  have hs : SmoothEnergy (toEnergy c f) := Canonical.CarrierLabels.smoothLabels c a
  have hE := (S.energyScale c.quantum).nonnegative
  have hw := energyWeight_valid c hf hs 1
  have hw' : Amplitude (weightAmp (fun k => c.hbar * ‖k‖) f) := by
    have he : weightAmp (fun k => c.hbar * ‖k‖) f = energyWeight c 1 f + (-1 : ℂ) • f := by
      funext k i
      simp only [energyWeight, weightedAmp, weightAmp, pow_one, Pi.add_apply, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [he]
    exact amplitude_add hw (amplitude_smul _ hf)
  obtain ⟨u, hu, _⟩ := expVec_energy_bound c S 1 hf hw
  have hu' : Graph (E.power 1) (S.expVec f) u := by simpa only [Nat.cast_one] using hu
  have hg : Graph E.operator (S.expVec f) (u - S.expVec f) := by
    apply (shiftGraph E 1 _ _).mp
    simpa only [Spectrum.power, powerSymbol, Real.rpow_one, add_comm (1 : ℝ), one_smul,
      sub_add_cancel] using hu'
  let α := Complex.exp (-pairAmp f f / 2)
  have hp : Graph E.operator (S.displacement f S.vac) (α • (u - S.expVec f)) := by
    rw [Sectors.vac, S.displacement_vac hf]
    exact graphMem.mpr (E.operator.graph.smul_mem α (graphMem.mp hg))
  obtain ⟨q, hq⟩ := graphExists.mp (operatorToRoot hE hp.choose)
  have hNorm := rootMoment hE hq
  rw [← operatorPair hp, Sectors.vac, S.displacement_vac hf, inner_smul_left, inner_smul_right,
    coherent_energy_pair S c.hbar hf hf hw' hg] at hNorm
  have hPair := (pair_weight_squared c.quantum.le f f).symm
  have he : weightAmp (fun k => Real.sqrt (c.hbar * ‖k‖)) f = energyData c a := rfl
  rw [hPair, he] at hNorm
  have hfact : starRingEnd ℂ α * α * Complex.exp (pairAmp f f) = 1 := by
    dsimp only [α]
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, pair_norm_sq hf]
    have ht : starRingEnd ℂ (-((normAmp f : ℝ) : ℂ) ^ 2 / 2) +
        -((normAmp f : ℝ) : ℂ) ^ 2 / 2 + ((normAmp f : ℝ) : ℂ) ^ 2 = 0 := by
      simp only [map_div₀, map_neg, map_pow, Complex.conj_ofReal, map_ofNat]
      ring
    rw [ht, Complex.exp_zero]
  have hAmp : Amplitude (energyData c a) := energyData_amplitude c a
  rw [← mul_assoc, mul_comm (pairAmp (energyData c a) (energyData c a)), ← mul_assoc,
    hfact, one_mul, pair_norm_sq hAmp] at hNorm
  refine ⟨q, ?_, ?_⟩
  · simpa only [a, f, amplitude_smul_label] using hq
  · rw [← Complex.ofReal_pow, Complex.ofReal_re, ← freeEnergy_eq_normAmp_sq c, freeEnergy_smul] at hNorm
    exact hNorm

end QG.Scalar.Fields
