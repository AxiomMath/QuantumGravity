import QG.Scalar.Measurements.Survey.Estimation.StationForceEnvelope
import QG.Scalar.Measurements.Survey.Estimation.StationForceRapid

/-! The full record law and impulse bound for matched installed force paths. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open QG.Canonical.Stations QG.Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission (GrazingTensorHigh GrazingTensorInfrared)
open scoped Classical Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.ScalarModel.Stations (Record)

/-- Choose the cap from the norm envelope before setting the grazing offsets. -/
theorem StationAngularTransport.forceFamily {c : Constants} {x : Realized c}
    {w : Field x} {e : Canonical.Background x} {b : ℝ} {χ : Test}
    {P : Prior e χ b Barriers.modes} {K R : ℝ} {S : History → Tangent}
    {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (h : StationAngularTransport S P K) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (W : PilotGrazingInstalledCosts) (D : ℝ → Canonical.PilotSettings.Design) (g : ℝ → ℝ)
    (hsat : ∀ C, 2*(K*R)^2*(∫ t in (0:ℝ)..1, |g t|) ≤ (D C).saturationRadius-1) :
    ∃ C₀ ≥ (1:ℝ), ∀ C ≥ C₀, ∃ δ : ℕ → ℝ,
    (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ {L : ℝ} (T : PilotPlan w P N L C), 0 < L →
    T.design = D C → T.h₀ = g →
    (∀ i r, ∀ {f y p}, T.sites i r = .rim f y p →
      normAmp ((T.arms i r).axis (T.arms i r).start) ≤ R) →
    (∀ i r, ∀ {y p v date E}, T.sites i r = .grazing y p v date E →
      (∀ side, GrazingTensorHigh (E side) (T.K i) W.high ∧
        GrazingTensorInfrared (E side) (T.K i) W.infrared) ∧
      ∃ f : Amp, Amplitude f ∧ normAmp f ≤ R ∧
        ∀ side t, t ∈ bumpDates v (date side) →
        (E side).coefficients t = Canonical.PilotSettings.coordinates
          ((E side).q (T.K i)) ((E side).p (T.K i))
          ((S [(P.z (T.predict i r).val,t)]).direct f)) →
    (∀ i r, pairedFlight S T i r) ∧
    ∀ (β : P.box) (F : Sectors x.H), x.F = F.fock c.hbar →
    ∀ (he : ∀ i r, T.authorized i r),
    ∀ U : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H,
    (∀ i r, StationPilotPath S T β i r (U i r)) →
    let d := fun i r => stationForceDisplacement S P β (T.arms i r) (T.arms i r).stop
    let V := fun i r j => U i r j (T.arms i r).stop
    let Y := pilotIdealKernel T S β F d he
    (∀ i r, Amplitude (d i r) ∧ ∀ M, impulseBound (returnedAxis S P (T.arms i r) β.val)
        (T.arms i r).h M → normAmp (d i r) ≤ M) ∧
    pilotRecordDistance T (pilotCyclicWeight Y)
      (pilotCyclicWeight (pilotOrdinaryKernel T V he)) ≤ δ N := by
  obtain ⟨B, _, envelope⟩ := h.forceEnvelope (w := w) hK hR W
  let mass := ∫ t in (0 : ℝ)..1, |g t|
  let A := max 2 (max B mass)
  have hTwo : 2 ≤ A := le_max_left _ _
  have hA : 1 ≤ A := (by norm_num : (1 : ℝ) ≤ 2).trans hTwo
  have hBA : B ≤ A := (le_max_left B mass).trans (le_max_right _ _)
  have hMassA : mass ≤ A := (le_max_right B mass).trans (le_max_right _ _)
  let C₀ := max 1 (max R (2 * A^6 + 4))
  refine ⟨C₀, le_max_left _ _, ?_⟩
  intro C hC
  have hRC : R ≤ C := ((le_max_left R (2 * A^6 + 4)).trans (le_max_right _ _)).trans hC
  have hCap : 2 * A^6 + 4 ≤ C :=
    ((le_max_right R (2 * A^6 + 4)).trans (le_max_right _ _)).trans hC
  have hKR : 0 ≤ K * R := mul_nonneg (zero_le_one.trans hK) hR
  obtain ⟨δ, hδ, hRapid, hEventually⟩ := stationForceRapid (D C) hA hKR hCap
  refine ⟨δ, hδ, hRapid, ?_⟩
  filter_upwards [hEventually] with N hRate
  intro L T hL hD hShape hRim hGrazing
  have hPaired (i : Fin 6) (r : Record) : pairedFlight S T i r := by
    unfold pairedFlight
    cases hSite : T.sites i r with
    | rim => trivial
    | grazing y p v date E =>
      obtain ⟨_, f, hf, hNorm, hMatch⟩ := hGrazing i r hSite
      exact ⟨f, hf, hNorm.trans hRC, hMatch⟩
  refine ⟨hPaired, ?_⟩
  intro β F hF he U hU d V Y
  refine ⟨(stationForceLaw hΦ T β F hF he hPaired U hU).1, ?_⟩
  have hComparison := hRate hΦ T hD β F hF he hPaired U hU (fun _ _ => False) (by
    intro i r _
    have hEnvelope := envelope T hL i r.val β
    cases hSite : T.sites i r.val with
    | rim f y p =>
      obtain ⟨hMass, hNorm⟩ := hEnvelope.1 hSite
      rw [hShape] at hMass
      refine ⟨hMass.le.trans hMassA, hNorm (hRim i r.val hSite), ?_⟩
      rw [hMass]
      exact hsat C
    | grazing y p v date E =>
      obtain ⟨hSpectra, f, hf, hNorm, hMatch⟩ := hGrazing i r.val hSite
      obtain ⟨hMass, hEndpoint⟩ := hEnvelope.2 hSite
      refine ⟨hMass.trans hTwo, ?_⟩
      intro side t ht G
      obtain ⟨hG, hSynthesis, hCoeff, hAxis⟩ :=
        hEndpoint f hf hNorm side (hSpectra side).1 (hSpectra side).2 t ht (hMatch side t ht)
      refine ⟨hG, ?_, hCoeff.trans hBA, hAxis.trans hBA⟩
      intro z
      exact (hSynthesis z).trans (mul_le_mul_of_nonneg_right hBA (Real.sqrt_nonneg _)))
  simpa only [ite_false, Finset.sum_const_zero, mul_zero, add_zero] using hComparison

theorem StationAngularTransport.forceInstalled {c : Constants} {x : Realized c}
    {w : Field x} {e : Canonical.Background x} {b : ℝ} {χ : Test}
    {P : Prior e χ b Barriers.modes} {K R : ℝ} {S : History → Tangent}
    {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (h : StationAngularTransport S P K) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (W : PilotGrazingInstalledCosts) (D : Canonical.PilotSettings.Design) (g : ℝ → ℝ)
    (hsat : 2*(K*R)^2*(∫ t in (0:ℝ)..1, |g t|) ≤ D.saturationRadius-1) :
    ∃ C₀ ≥ (1:ℝ), ∀ C ≥ C₀, ∃ δ : ℕ → ℝ,
    (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ {L : ℝ} (T : PilotPlan w P N L C), 0 < L →
    T.design = D → T.h₀ = g →
    (∀ i r, ∀ {f y p}, T.sites i r = .rim f y p →
      normAmp ((T.arms i r).axis (T.arms i r).start) ≤ R) →
    (∀ i r, ∀ {y p v date E}, T.sites i r = .grazing y p v date E →
      (∀ side, GrazingTensorHigh (E side) (T.K i) W.high ∧
        GrazingTensorInfrared (E side) (T.K i) W.infrared) ∧
      ∃ f : Amp, Amplitude f ∧ normAmp f ≤ R ∧
        ∀ side t, t ∈ bumpDates v (date side) →
        (E side).coefficients t = Canonical.PilotSettings.coordinates
          ((E side).q (T.K i)) ((E side).p (T.K i))
          ((S [(P.z (T.predict i r).val,t)]).direct f)) →
    (∀ i r, pairedFlight S T i r) ∧
    ∀ (β : P.box) (F : Sectors x.H), x.F = F.fock c.hbar →
    ∀ (he : ∀ i r, T.authorized i r),
    ∀ U : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H,
    (∀ i r, StationPilotPath S T β i r (U i r)) →
    let d := fun i r => stationForceDisplacement S P β (T.arms i r) (T.arms i r).stop
    let V := fun i r j => U i r j (T.arms i r).stop
    let Y := pilotIdealKernel T S β F d he
    (∀ i r, Amplitude (d i r) ∧ ∀ M, impulseBound (returnedAxis S P (T.arms i r) β.val)
        (T.arms i r).h M → normAmp (d i r) ≤ M) ∧
    pilotRecordDistance T (pilotCyclicWeight Y)
      (pilotCyclicWeight (pilotOrdinaryKernel T V he)) ≤ δ N :=
  h.forceFamily hΦ hK hR W (fun _ => D) g (fun _ => hsat)

end QG.Scalar.Measurements.Stations
