import QG.Scalar.Measurements.Stations.Optics.StationEntrancePrice
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatInverse
import QG.Scalar.Measurements.Stations.Optics.AffineGap

/-! The priced marked family, before selection of the cell minor or of the band. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null Canonical.Stations Boson Witness QG.Scalar.Geometry QG.Scalar.Laboratory
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {χ : Test} {hχ : Completion χ} {u : Param}

/-- Intersect the upper form and the compact opening with the geometric
selection before fixing any radius. Only the two prescribed seed directions
are used, and the writer bound holds simultaneously on the closed ball. -/
theorem prescribed_entrance_prices (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M)
    {f : Factors x} (hf : Assigned x f) (w : Field x) (S : Sectors x.H)
    (a : Shear c) (i : WhiteBasis) (hc : x.θ.boundary = a.boundary S i)
    (hS : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ q, ENNReal.ofReal q ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ q, ENNReal.ofReal q ∂x.F.energy.law v))
    {s : ℝ} (hs : 0 < s)
    (hRms : ∀ K : Set Label, IsCompact K →
      K ⊆ Submodule.span ℝ (range (stationEntrance_seedDirections χ)) →
      (∀ z ∈ K, smallData s z) → ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ z ∈ K,
        rms x.D.energy (launch w z L) (L * x.Q.cutoff.chart.energy z) (L * ε))
    (hτ : 0 < τ) {cap : ℝ} (hcap : 0 < cap) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∃ B : SeedBox e hχ b τ (Real.pi*c.G*η^2,α), B.r = r ∧
          (∃ A, B.EntrancePrices w A) ∧
          (∃ D : Diamond e b 0, HEq D (B.D (0,α)) ∧
            ∀ C ≥ B.C, Nonempty (Inverse modes D false C)) ∧
          ∀ θ ∈ Metric.closedBall (Real.pi*c.G*η^2,α) r,
            StationConeControl (B.D θ) ∧ StationSourceKernel (B.D θ) ∧
              Nonempty (StationEnergyFamily (B.D θ) true) ∧ xNorm 6 (energyData c (B.z θ)) < cap := by
  filter_upwards [prescribed_vacuum_inverse hχ G hFlow hLift hSize hRadius ht hGreen hτ hcap]
    with α hα
  filter_upwards [hα] with b hb
  filter_upwards [hb,stationEntrance_seedSmallData c χ α hs,
    stationEntrance_seedBounds x.Q.cutoff.chart hχ α] with η hη hSmall hBounds
  filter_upwards [hη,hSmall,hBounds] with r hr hSmall hBounds
  obtain ⟨B,hB,hVac,hAll⟩ := hr
  obtain ⟨hK,m,hm,Q,hQ,hSeeds⟩ := hBounds
  have hLaunch := hRms _ hK (stationEntrance_seedImage_span c χ _) hSmall
  subst r
  exact ⟨B,rfl,B.entrance_prices hf w S a i hc hS ho hC₀ form hm hQ hSeeds hLaunch,hVac,hAll⟩

/-- The energy of each promised input, the two blank prices and the
uniform gap use the same right inverses and the same choice of layer. -/
theorem SeedBox.EntrancePrices.bothFaces {B : SeedBox e hχ b τ u} {w : Field x} {A C : ℝ}
    (h : B.EntrancePrices w A) (S : History → Tangent) (hτ : 0 < τ)
    {D : Diamond e b 0} (V₀ : Inverse modes D false C)
    (V : ∀ θ ∈ Metric.closedBall u B.r, Inverse modes (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (hT₀ : ∀ W > 0, FaceInputTightness w V₀ W)
    (hC₀ : ∀ X, realClosed D.B X → ∀ K, IsCompact K → K ⊆ D.slab →
      FaceCompressionComparison w V₀ S X K)
    (hT : ∀ θ hθ, ∀ W > 0, FaceInputTightness w (V θ hθ) W)
    (hC : ∀ θ hθ X, realClosed (B.D θ).B X →
      ∀ K, IsCompact K → K ⊆ (B.D θ).slab → FaceCompressionComparison w (V θ hθ) S X K) :
    BothFaces w S (B.prior hτ V I hI) := by
  refine ⟨⟨D,V₀,atFace_of_finite_compression w V₀ S hT₀ hC₀ ?_⟩,?_,B.prior_gap hτ V I hI⟩
  · exact fun W hW K _ _ => ⟨A,h.positive,h.zero V₀ W hW K⟩
  · intro β
    exact atFace_of_finite_compression w (V β.val β.property) S (hT _ _) (hC _ _)
      fun W hW K _ _ => ⟨A,h.positive,h.face _ β.property (V _ _) W hW K⟩

end QG.Scalar.Measurements.Stations
