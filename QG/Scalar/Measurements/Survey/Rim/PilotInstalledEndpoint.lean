import QG.Scalar.Measurements.Survey.Rim.PilotInstalledDetuning
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLocalizedBank

/-! Endpoint approximation along the scheduled predicted ray, uniform before the choice of disk. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical
open Canonical.PilotSettings Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open Barriers (modes)
open ScalarModel.Stations (frequency)
open scoped InnerProductSpace SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Choose the aperture radius before the carrier family. Every installed
bank then approximates the physical packet at every date of its bump. -/
theorem SeedPilotAnnulus.installedEndpoint {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} (J : SeedPilotAnnulus B)
    {F : Geometry.Dirichlet.StationaryEnergy c} (hLift : e.lift = F.lift) (hRadius : e.radius ≤ F.radius)
    (hτ : 0 < τ) {C₀ : ℝ}
    (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8) (cut : ContDiffBump (0 : Space3)) :
    ∃ radius ≥ (1:ℝ), ∀ κ : Fin 6 → ℝ, (∀ i, 1 ≤ κ i) →
    ∀ {U : Set 𝓢(Space3, ℂ)}, IsCompact U → ∀ q : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ {t₀ : ℝ}, 0 < t₀ → t₀ ≤ J.T →
    ∀ θ ∈ closedBall center B.r, ∀ (y p : ℝ → Space3),
    ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p → ‖p 0‖ = 1 →
    1 - (⟪y 0,p 0⟫_ℝ/‖y 0‖)^2 = 1/N →
    (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2) →
    ∀ {D : Design} {C : ℝ} (_A : PilotChosenSchedule D κ N t₀ C)
      (i : Fin 6), 2 ≤ i.val → D.width i ≤ 1/(1024*(|J.M|+1)) →
    let K := κ i * frequency N i
    ∀ (v : ℝ → Amp), (∀ t ∈ Ioo 0 t₀, SmoothEnergy (v t) ∧
      PilotGrazingLocalized c q U N K (y t) (p t) (v t)) →
    ∀ side, let date := pilotChosenGrazingDate t₀ i side
    ∀ {w : Field x} {α U₀ Cgram Agram ε : ℝ}
      (input : PilotGrazingReciprocalInput cut N (1/32) (κ i) radius J.lo J.hi α U₀ Cgram Agram ε
        (y date) (K • p date))
      {W : PilotGrazingInstalledCosts} {L d cap err : ℝ} {rawBand band : Annulus} {E : BumpFrame w},
    PilotGrazingInstalledBank W N C L K d cap ε err (y date) (K • p date) rawBand band input.tensor E →
    ∀ t ∈ bumpDates (D.endBump N i) date, ∃ a : Fin E.n → Bool → ℝ,
      normAmp (v t - grazingEnergySynthesis E K a) ≤ pilotDecay N 6 := by
  obtain ⟨α,hα,radius,hB,detune⟩ := J.installedDetuning hLift hRadius hτ V hI
  refine ⟨radius,hB,?_⟩
  intro κ hκ U hU q
  have banks (i : Fin 6) := pilotGrazingLocalizedBank c cut J.hi
    (by norm_num : (0:ℝ) < 1/32) (zero_lt_one.trans_le (hκ i)) (zero_lt_one.trans_le hB) hα hU q
  filter_upwards [eventually_all.mpr banks] with N atN
  intro t₀ ht₀ hT θ hθ y p ray launch sine ann D C A i hi width K v localize side date w
    β U₀ Cgram Agram ε input W L d cap err rawBand band E bank t ht
  obtain ⟨ht',hy,hcross,hp⟩ := detune input.N_pos ht₀ hT θ hθ y p ray launch sine ann A i hi width side t ht
  have hk : K = κ i*(N:ℝ)^(9/4:ℝ) := by
    rw [show K = κ i * frequency N i from rfl,frequency,ite_eq_right (not_lt_of_ge hi)]
  have hK : 0 ≤ K := zero_le_one.trans (input.K_ge.trans_eq (input.K_eq.trans hk.symm))
  obtain ⟨hAnn,hLo,hHi⟩ := ann t (Ioo_subset_Icc_self ht')
  exact atN i input bank hk (y t) (p t) hAnn.2.le hLo hHi hcross hy (hp K hK)
    (v t) (localize t ht').1 (localize t ht').2

end QG.Scalar.Measurements.Stations
