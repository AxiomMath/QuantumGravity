import QG.Scalar.Fields.Reconstruction.SourcedEinsteinBackground
import QG.Scalar.Fields.Reconstruction.ReadingClassical
import QG.Scalar.Fields.Peierls.WaitCausalPhase
import QG.Scalar.Integration.Charts.CommonEinsteinSlab

/-! The sourced metric and causal tests share the background of the Einstein limit. -/

noncomputable section
open Filter Set
open QG.ScalarModel QG.Canonical QG.Scalar.Geometry

namespace QG.Scalar.Fields
namespace EinsteinFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

/-- Choose one common background before any history, metric basis or source
test. The only quantum inputs for the metric and stress are the individual
field RMS limits. The causal test uses the ordered characteristic functions
on the same tangent. External caps allow the other registrations to use
this very background. -/
theorem sourcedReadings {c : Constants} (F : QG.Scalar.Geometry.EinsteinFlow c)
    {x : Realized c} (w : Field x) (hchart : x.Q.cutoff.chart = QG.Geometry.einsteinChart c)
    {cap horizon : ℝ} (hcap : 0 < cap) (hhorizon : 0 < horizon) :
    ∃ e : Canonical.Background x, e.flow = F.flow ∧ e.lift = F.base.lift ∧
      e.small ≤ cap ∧ e.time ≤ horizon ∧ Canonical.FiniteDependence e ∧
      ∃ S : History → Tangent, Canonical.Linearizes e S ∧
        (∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
        ((∀ D, Canonical.GoodFamily e D → ∀ f, Probe c f → ∀ δ > 0,
          ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L δ d f) →
          ∀ b, Canonical.Reconstruction w e b ∧ Canonical.StressTest w e b) ∧
        (MarkedCharacteristics w e S → Canonical.CausalPhase w e) := by
  obtain ⟨r,hr,_,d,hd,_,τ,hτ,_,hPhase⟩ := causalPhase_of_characteristics F
  obtain ⟨A,hAF,hAB,hRA,hDA,hTA⟩ := QG.Scalar.Integration.exists_einsteinFlow_on_commonSlab F hr
    (lt_min hd hcap) (lt_min hτ hhorizon)
  obtain ⟨e,hf,hl,hg,hR,hD,hT,⟨S,hS,hBound⟩,hFinite,P,hSource⟩ :=
    sourcedBackground A x hchart A.sizes.1 A.sizes.2.1
  have hFlow := hf.trans hAF
  have hLift : e.lift = F.base.lift := by simpa only [hAB] using hl
  refine ⟨e,hFlow,hLift,hD.trans (hDA.trans (min_le_right _ _)),
    hT.trans (hTA.trans (min_le_right _ _)),hFinite,S,hS,hBound,?_,?_⟩
  · intro hField b
    have hStressRadius : e.bound * e.small < min e.radius (P.radius / 2) :=
      lt_min e.positive.2.2.2.2 hSource
    exact ⟨reconstruction_of_matched_hamiltonian e w A.toHamiltonianBranch hR.le hg hl hField b,
      P.stressTest (H := A.toHamiltonianBranch) hR.le hg hl hStressRadius w b hField⟩
  · intro hCharacteristic
    exact hPhase w e hFlow hLift (hR.le.trans hRA) (hD.trans (hDA.trans (min_le_left _ _)))
      (hT.trans (hTA.trans (min_le_left _ _))) S hS hCharacteristic hFinite

/-- After the common background is selected, the true trajectories, relative
energy and response suffice for the canonical Einstein limit. -/
theorem sourcedEinsteinLimit {c : Constants} (F : QG.Scalar.Geometry.EinsteinFlow c)
    {x : Realized c} (w : Field x) (hchart : x.Q.cutoff.chart = QG.Geometry.einsteinChart c) :
    ∃ e : Canonical.Background x, e.flow = F.flow ∧ e.lift = F.base.lift ∧
      Canonical.FiniteDependence e ∧
      ∃ S : History → Tangent, Canonical.Linearizes e S ∧
        (∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
        (Canonical.Trajectories w e S → RelativeEnergy w → Canonical.Response w e →
          Canonical.EinsteinLimit w e S) := by
  obtain ⟨e,hFlow,hLift,_,_,hFinite,S,hS,hBound,hReadings,hCausal⟩ :=
    sourcedReadings F w hchart F.sizes.1 F.sizes.2.1
  refine ⟨e,hFlow,hLift,hFinite,S,hS,hBound,fun hTrajectory hEnergy hResponse => ?_⟩
  refine ⟨hTrajectory,hEnergy,hResponse,exists_xBasis,hReadings ?_,
    hCausal (markedCharacteristics_of_trajectories w e S hTrajectory)⟩
  intro D hD f hf δ hδ
  exact ((hTrajectory.2 D hD).1 f hf δ hδ).mono fun L hL d hd =>
    markedFieldRms_of_moves w e (hL d hd)

end EinsteinFlow
end QG.Scalar.Fields
