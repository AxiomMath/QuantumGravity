import QG.Scalar.Fields.Transfers.MovingDistinguishedPhysicalDecay
import QG.Scalar.Fields.Transfers.MovingDistinguishedPhysicalMomentum
import QG.Scalar.Fields.Transfers.MovingOrderedWaitFrequencySplit
import QG.Canonical.CellFrame

/-! The guarded Weyl row on the realized free and spatial observables
used by the upper and intermediate wait branches. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Scattering Canonical.CellFrame
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private fockCoordinates_free from QG.Scalar.Fields.Transfers.MovingOrderedWaitFrequencySplit
open private movingDistinguishedTrialArgument_measurable
  from QG.Scalar.Fields.Transfers.MovingDistinguishedTrialOriginal
open private movingDistinguished_midpoint_measurable movingDistinguished_midpoint_majorized
  from QG.Scalar.Fields.Transfers.MovingDistinguishedMidpoint

private theorem distinguished_original_energyCut {H : Hilbert} {h : ℝ} (F : Fock H h)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    ((fockCoordinates F).fock h).energy.P J = F.energy.P J := by
  rw [← boundedInd _ hJ, ← boundedInd _ hJ]
  apply ContinuousLinearMap.ext
  intro v
  apply (fockCoordinates F).ext
  intro n
  exact Filter.EventuallyEq.trans
    (fock_energy_bounded_wave ((fockCoordinates F).fock h) (indBB hJ) n v)
    (Filter.EventuallyEq.symm (fock_energy_bounded_wave F (indBB hJ) n v))

private theorem distinguished_original_momentumCut {H : Hilbert} {h : ℝ} (F : Fock H h)
    {B : Set Space3} (hB : MeasurableSet B) :
    ((fockCoordinates F).fock h).charge.P (Prod.snd ⁻¹' B) = F.charge.P (Prod.snd ⁻¹' B) := by
  apply ContinuousLinearMap.ext
  intro v
  apply (fockCoordinates F).ext
  intro n
  exact Filter.EventuallyEq.trans
    (((fockCoordinates F).fock h).particles _ (measurable_snd hB) n v)
    (Filter.EventuallyEq.symm (F.particles _ (measurable_snd hB) n v))

set_option maxHeartbeats 1100000 in
/-- Each measured midpoint coefficient with an incoming soft slot
defines an actual physical row. Its operator bound, annular upward
energy transfer, every spatial cut and both free ends refer to the
original realization. -/
theorem movingDistinguished_installedRow {c : Constants} (x : Realized c) {d l : ℕ}
    (G₁ G₂ : MovingDistinguishedGuard) (r : ℝ) (ϑ : Canonical.LogMass.Cutoff)
    {a g b : (MovingDistinguishedActive d × MovingDistinguishedActive (l+1)) × Space3 → ℂ}
    (ha : Measurable a) (hg : Measurable g) (hb : Measurable b)
    {D : MovingDistinguishedActive d × MovingDistinguishedActive (l+1) → ℂ}
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure (l+1))))
    (hMajor : ∀ p k, ‖a (movingDistinguishedTrialArgument c.hbar r (p,k))‖ ≤ ‖D p‖)
    (hLeft : ∀ p k, ‖g (p,k)‖ ≤ 1) (hRight : ∀ p k, ‖b (p,k)‖ ≤ 1)
    {R₁ R₂ : ℝ}
    (hBand : ∀ p k, a (movingDistinguishedTrialArgument c.hbar r (p,k)) ≠ 0 →
      movingDistinguishedSoftRadius p.1 ≤ R₁ ∧ movingDistinguishedSoftRadius p.2 ≤ R₂) :
    let S := fockCoordinates x.F
    let q := movingDistinguishedPhysicalTransfer (d := d) (e := l+1) 1 1
    let F := movingDistinguishedTrialArgument c.hbar r
    let K := movingDistinguishedMidpointKernel q (a ∘ F) (g ∘ F) (b ∘ F)
    let C := Real.sqrt (∫ p, ‖D p‖^2 ∂(movingDistinguishedActiveMeasure d).prod
      (movingDistinguishedActiveMeasure (l+1)))
    ∃ T : Op x.H,
      (∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm S (G₁.prepare S u) (G₂.prepare S v)
        G₁.hard G₂.hard G₁.soft G₂.soft q K) ∧
      ‖T‖ ≤ C * G₁.price S d * G₂.price S (l+1) ∧
      TrialTransferUp x.F.energy T (2*c.hbar*(R₁+R₂)) ∧
      (∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
      decaysOnFree x T := by
  intro S q F K C
  obtain ⟨T, hTnorm, hT⟩ := movingDistinguished_trial_original S G₁ G₂ c.hbar r
    ha hg hb hD hMajor hLeft hRight
  have hF : Measurable F := movingDistinguishedTrialArgument_measurable c.hbar r
  have hq : Measurable q := movingDistinguishedPhysicalTransfer_measurable 1 1
  have hK (n : ℕ) : AEStronglyMeasurable (K n) (((movingDistinguishedActiveMeasure d).prod
      (volume.prod (dm n))).prod (movingDistinguishedActiveMeasure (l+1))) :=
    (movingDistinguished_midpoint_measurable hq (ha.comp hF) (hg.comp hF) (hb.comp hF) n).aestronglyMeasurable
  have hM (n : ℕ) : ∀ᵐ z ∂((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
      (movingDistinguishedActiveMeasure (l+1)), ‖K n z‖ ≤ ‖D (z.1.1,z.2)‖ :=
    ae_of_all _ (movingDistinguished_midpoint_majorized q (a ∘ F) (g ∘ F) (b ∘ F) hMajor
      (fun p k => hLeft (F (p,k)).1 (F (p,k)).2) (fun p k => hRight (F (p,k)).1 (F (p,k)).2) n)
  refine ⟨T,hT,hTnorm,?_,?_,?_⟩
  · have h := movingDistinguished_physicalAnnulus_transfer S c.hbar G₁ G₂ K c.quantum.le T hT
      (A := R₁) (B := R₂) fun n => ae_of_all _ fun z hz => ?_
    · intro b
      have hb := h b
      dsimp only [S] at hb
      simpa only [distinguished_original_energyCut x.F measurableSet_Iic] using hb
    · apply hBand (z.1.1,z.2) (z.1.2.1 + (1/2 : ℝ) • q (z.1.1,z.2))
      intro ha₀
      apply hz
      change a (F ((z.1.1,z.2),z.1.2.1 + (1/2 : ℝ) • q (z.1.1,z.2))) = 0 at ha₀
      simp only [K, movingDistinguishedMidpointKernel, Function.comp_apply, ha₀, mul_zero, zero_mul]
  · intro B hB
    rw [← distinguished_original_momentumCut x.F hB]
    exact movingDistinguished_physicalMomentum S c.hbar G₁ G₂ K T hT hB
  · intro out v
    have h := movingDistinguished_physical_freeDecay S c.quantum.ne' G₁ G₂ ϑ hD hK hM T hT v
    simp_rw [show ∀ t, (S.fock c.hbar).free t v = x.F.free t v from fun t => fockCoordinates_free x.F t v] at h
    cases out
    · exact h.mono_left atBot_le_cocompact
    · exact h.mono_left atTop_le_cocompact

end QG.Scalar.Fields
