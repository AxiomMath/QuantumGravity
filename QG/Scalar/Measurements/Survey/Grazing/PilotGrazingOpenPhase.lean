import QG.Scalar.Measurements.Stations.Optics.SeedPrior
import QG.Scalar.Integration.Experiments.RegisteredSlab
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSecantExtension

/-! The installed grazing phase and signed seed phase agree on an open neighborhood. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Scalar.Fields QG.Scalar.Geometry.DifferenceProof
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotChordInverse
open QG.Scalar.Laboratory.PilotGrazingPhaseHessian QG.Scalar.Laboratory.PilotGrazingDatePairs
open private grazingSynthesisLabel from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier

set_option autoImplicit false
set_option maxHeartbeats 1400000

open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Laboratory.PilotGrazingSecantExtension
open QG.ScalarModel.Stations (Record)
open scoped Classical Topology
variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}
  {F : EinsteinFlow c} {S : History → Tangent}
theorem SeedBox.pilot_grazingOpenPhase (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (hF : QG.Scalar.Integration.PilotBounds F e S) {d A δ : ℝ} (W : F.TangentWindow d A)
    (hδ : δ ∈ Ioc 0 d) (hD : 4 * τ < F.time / δ)
    {O : Set Param} (hO : IsOpen O) (hSub : O ⊆ B.V)
    (hx : F.KernelDomain (fun β => energyData c (seedLabel c χ β)) O δ τ) :
    let P := B.prior hτ V I hI
    ∀ {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
      {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
      (site : T.sites i r = .grazing y p u date E),
    let f := seedFlightPhase F i r site
    let g := Canonical.Stations.phase S P (T.arms i r)
    EqOn f g O ∧ ∀ β ∈ O, f =ᶠ[𝓝 β] g ∧ fderiv ℝ f =ᶠ[𝓝 β] fderiv ℝ g ∧
      fderiv ℝ (fderiv ℝ f) β = fderiv ℝ (fderiv ℝ g) β := by
  intro P N L C T i r y p u date E site f g
  have hTime : P.time = τ/2 := rfl
  obtain ⟨_, _, hSingleton⟩ := hF.singletons
  have hMatched (β : Param) (_ : β ∈ O) : ∀ t ∈ Icc 0 P.time, ∀ v, AmpCore c v →
      (S [(P.z β, t)]).direct (toAmp c v) =ᵐ[volume]
        toAmp c (F.tangent (energyData c (P.z β)) v t) := by
    have hDate : P.time ∈ (B.D β).slab := by
      rw [B.slab, hTime]
      exact ⟨by linarith, half_lt_self hτ⟩
    have hReg : Canonical.Regular e [(P.z β,P.time)] :=
      (B.D β).regular.2.2.2.2.2.2.2 _ hDate
    obtain ⟨_, hR, _⟩ := hSingleton hReg
    rw [uIcc_of_le P.future.1.le] at hR
    exact fun t ht => (hR t ht).2.2
  have hLabel (β : Param) (hβ : β ∈ O) : P.z β = seedLabel c χ β := B.label β (hSub hβ)
  have hx' : F.KernelDomain (fun β => energyData c (P.z β)) O δ τ := by
    intro β hβ
    simpa only [hLabel β hβ] using hx β hβ
  have hDates (side : Bool) : bumpDates u (date side) ⊆ Ioo (-τ) τ := by
    intro t ht
    obtain ⟨ht₀, htP⟩ := (pilotGrazing_poweredDates site).2 side ht
    exact ⟨(neg_lt_zero.mpr hτ).trans ht₀,
      htP.trans (hTime.symm ▸ half_lt_self hτ)⟩
  have hEq : EqOn f g O := by
    intro β hβ
    change seedFlightPhase F i r site β = Canonical.Stations.phase S P (T.arms i r) β
    unfold seedFlightPhase
    rw [phase_eq_ordered_skew]
    apply integral_congr_ae
    filter_upwards with q
    have hWeight : (if q.2 < q.1 then
          (1/2 : ℝ) * (T.arms i r).h q.1 * (T.arms i r).h q.2 *
            (2 * (pairAmp (returnedAxis S P (T.arms i r) β q.1)
              (returnedAxis S P (T.arms i r) β q.2)).im) else 0) =
          orderedWeight (T.arms i r).h q • returnedSkew S P (T.arms i r) β q := by
      unfold orderedWeight returnedSkew
      split
      · simp only [smul_eq_mul]
        ring
      · simp only [smul_eq_mul, zero_mul]
    rw [hWeight]
    by_cases h : orderedWeight (T.arms i r).h q = 0
    · simp only [h, zero_smul]
    unfold seedFlightSkew
    rw [dite_eq_left h]
    let sides := grazing_powered_dates_of_weight i r site h
    have hl := sides.2.1.choose_spec
    have he := sides.2.2.choose_spec
    have hRead := grazing_powered_pair_readout F W hδ hD i r site hx' hMatched he hl
      (abs_lt.mpr (hDates _ he)) (abs_lt.mpr (hDates _ hl)) hβ
    exact congrArg (orderedWeight (T.arms i r).h q • ·)
      (by simpa only [seedFlightRead, hLabel β hβ] using hRead.symm)
  refine ⟨hEq, fun β hβ => ?_⟩
  have hNear : f =ᶠ[𝓝 β] g := by
    filter_upwards [hO.mem_nhds hβ] with θ hθ
    exact hEq hθ
  exact ⟨hNear, hNear.fderiv, hNear.fderiv.fderiv_eq⟩

end QG.Scalar.Measurements.Stations
