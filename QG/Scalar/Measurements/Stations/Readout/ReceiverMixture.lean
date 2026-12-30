import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateDomination
import QG.Scalar.Measurements.Stations.Readout.ReceiverPower

/-! Average the receiver's states and their two marginal spectral means
with the same finite record probabilities. -/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations Recognition Witness
open ScalarModel.Stations (Record)
open private finiteNormalMixture from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateDomination

set_option autoImplicit false

private theorem mean_of_weighted_readings {K : Hilbert} {ι : Type*}
    (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (ρ : ι → State K) (τ : State K) (B : Spectrum K)
    (reading : ∀ Q : Op K, τ.read Q = ∑ i ∈ s, p i • (ρ i).read Q) :
    τ.mean B = ∑ i ∈ s, ENNReal.ofReal (p i) * (ρ i).mean B := by
  have hLaw : stateLaw τ B = ∑ i ∈ s, ENNReal.ofReal (p i) • stateLaw (ρ i) B := by
    ext D hD
    have hEval (σ : State K) :
        stateLaw σ B D = ENNReal.ofReal (σ.read (B.P D)).re := by
      rw [readProjection _ _ hD, Complex.ofReal_re,
        ofReal_measureReal (measure_ne_top _ _)]
    have hReadNonneg (i : ι) : 0 ≤ ((ρ i).read (B.P D)).re := by
      rw [readProjection _ _ hD, Complex.ofReal_re]
      exact measureReal_nonneg
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    rw [hEval, reading, Complex.re_sum]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (hp i hi) (hReadNonneg i))]
    exact Finset.sum_congr rfl fun i hi => by rw [ENNReal.ofReal_mul (hp i hi), hEval]
  simp only [trueMean, hLaw, lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}

/-- The same record weights give the complete laboratory readings and its
total price through the field and equipment reductions. -/
theorem receiverMixture_of_partial_means (D : Reader w S A T)
    (σ : Record → State D.lab.H) (p : Record → ℝ)
    (hp : ∀ r ∈ T.records, 0 ≤ p r) (mass : ∑ r ∈ T.records, p r = 1)
    (field : Record → State x.H) (equipment : Record → State D.lab.equipment)
    (marginals : ∀ r ∈ T.records,
      Reduced D.lab.split.left.pull (σ r) (field r) ∧
        Reduced D.lab.split.right.pull (σ r) (equipment r))
    {total : ℝ} (hTotal : 0 ≤ total)
    (energy : (∑ r ∈ T.records,
      ENNReal.ofReal (p r) * ((field r).mean x.D.energy + (equipment r).mean D.lab.A)) ≤
        ENNReal.ofReal total) :
    ∃ τ : State D.lab.H,
      (∀ B, τ.read B = ∑ r ∈ T.records, p r • (σ r).read B) ∧ TotalPrice D.lab τ total := by
  have hMass : ∑ r : ↥T.records, p r.val = 1 :=
    (Finset.sum_coe_sort T.records p).trans mass
  obtain ⟨τ, hRead⟩ := finiteNormalMixture (fun r : ↥T.records => σ r.val)
    (fun r => p r.val) (fun r => hp r.val r.property) hMass
  have hRead' (B : Op D.lab.H) : τ.read B = ∑ r ∈ T.records, p r • (σ r).read B := by
    rw [hRead]
    simp only [Complex.real_smul]
    exact Finset.sum_coe_sort T.records (fun r => (p r : ℂ) * (σ r).read B)
  obtain ⟨τField, hField⟩ := channelState D.lab.split.left τ
  obtain ⟨τEquipment, hEquipment⟩ := channelState D.lab.split.right τ
  have fieldRead (B : Op x.H) : τField.read B = ∑ r ∈ T.records, p r • (field r).read B := by
    rw [← hField, hRead']
    exact Finset.sum_congr rfl fun r hr => by rw [(marginals r hr).1 B]
  have equipmentRead (B : Op D.lab.equipment) :
      τEquipment.read B = ∑ r ∈ T.records, p r • (equipment r).read B := by
    rw [← hEquipment, hRead']
    exact Finset.sum_congr rfl fun r hr => by rw [(marginals r hr).2 B]
  refine ⟨τ, hRead', τField, τEquipment, fun B => (hField B).symm, fun B => (hEquipment B).symm,
    ?_, hTotal⟩
  rw [mean_of_weighted_readings _ _ hp _ _ _ fieldRead,
    mean_of_weighted_readings _ _ hp _ _ _ equipmentRead]
  simpa only [mul_add, Finset.sum_add_distrib] using energy

end QG.Scalar.Measurements.Stations
