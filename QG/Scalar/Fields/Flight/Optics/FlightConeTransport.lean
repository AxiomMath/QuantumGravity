import QG.Scalar.Fields.Flight.Optics.FlightProbeTransport
import QG.Scalar.Measurements.Stations.Optics.StationOpticalData

/-! One comparison constant for the two positive families on the prescribed ball. -/

noncomputable section

open Set Metric
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {τ b cap C : ℝ} {z : Label} {χ : Test} {hχ : Completion χ} {θ p : Param}
    {B : SeedBox e hχ b τ p}

/-- The derivative tested below is that of a signed move on the actual diamond. -/
def FlightWardOn (D : Diamond e b z) (hχ : Completion χ) (θ : Param) (τ : ℝ)
    (T : Amp → FaceAffineL2 D.B) : Prop :=
  ∃ (P : SeedDiamondRawInputs e z τ b) (hz : Seed c χ θ z) (he : P.realize hχ hz = D),
    FlightWardRead P hχ hz (he.symm ▸ T)

/-- The residual local Cauchy problem involves smooth finite data only. -/
def FlightConeEnergy (c : Constants) (I : Band) (M : ℝ) {d : ℝ} (hd : 0 < d)
    (T : Amp → FaceAffineL2 d) : Prop :=
  ∀ (G : Profile) (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 d)),
    Function.support G ⊆ ↑s →
    let a := facePosition hd (faceEnergyDomain_smooth (positive := true) hd hG)
    FlightEnergyMatch c M (stationFlatSum c I s G) fun f => ⟪a,T f⟫_ℝ

private theorem realized_transport {D : Diamond e b z}
    (P : SeedDiamondRawInputs e z τ b) (hz : Seed c χ θ z)
    (he : P.realize hχ hz = D)
    (hd : Canonical.Regular e (stripHistory z τ)) (hStrict : Strict D C true)
    (hCert : FacePolarCertified D) (hc : StationConeControl D)
    (W : StationEnergyFamily D true)
    (hU : ∀ J : StationCompactSource D, ∃ U : SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab),
      ∀ H, W.read H J.val = U.read H) :
    ∃ T : Amp → FaceAffineL2 D.B, FlightWardOn D hχ θ τ T ∧
      ∀ (I : Band) (M : ℝ), 1 ≤ M → FlightConeEnergy c I M D.regular.2.2.2.2.2.2.1 T →
        ∀ K ≥ 18*M^2, W.comparison K := by
  subst D
  obtain ⟨T,hT,hCompare⟩ := flight_affine_comparison P hχ hz hd hStrict hCert hc W (fun J => by
    obtain ⟨U,hU⟩ := hU J
    exact ⟨U,hU modes⟩)
  refine ⟨T,⟨P,hz,rfl,hT⟩,?_⟩
  intro I M hM hEnergy
  apply hCompare I M hM
  intro G s hG hs
  obtain ⟨hg,hy,_⟩ := stationFlat_core c I (P.realize hχ hz).regular.2.2.2.2.2.2.1 hG hs
  exact flight_probe_transport c (zero_lt_one.trans_le hM) hg hy (hEnergy G s hG hs)

private theorem box_transport (R : StationProbeBox B cap) :
    ∃ T : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B,
      (∀ θ hθ, FlightWardOn (B.D θ) hχ θ τ (T θ hθ)) ∧
      ∀ (I : Band) (M : ℝ), 1 ≤ M →
        (∀ θ hθ, FlightConeEnergy c I M (B.D θ).regular.2.2.2.2.2.2.1 (T θ hθ)) →
        ∀ K ≥ 18*M^2, ∀ θ hθ, (R.family θ hθ).comparison K := by
  choose P hz he hU using R.signed
  choose T hT hK using fun θ hθ => realized_transport (P θ hθ) (hz θ hθ) (he θ hθ)
    (R.strip θ hθ) (B.strict.2 θ hθ) (B.certified θ (B.covers hθ)) (R.control θ hθ)
    (R.family θ hθ) (hU θ hθ)
  exact ⟨T,hT,fun I M hM hE K hC θ hθ => hK θ hθ I M hM (hE θ hθ) K hC⟩

/-- Both signed response densities precede the band and the two energy bounds.
The resulting cap works on both cones for every degree and every compact source. -/
theorem flight_cone_transport {d ε : ℝ} {O : Set Param}
    {F : Param × QuotientPoint → QuotientPoint} (A : StationOpticalPair B d ε cap O F) :
    ∃ (T : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B)
      (U : ∀ θ ∈ closedBall p A.large.r, Amp → FaceAffineL2 (A.large.D θ).B),
      (∀ θ hθ, FlightWardOn (B.D θ) hχ θ τ (T θ hθ)) ∧
      (∀ θ hθ, FlightWardOn (A.large.D θ) hχ θ τ (U θ hθ)) ∧
      ∀ (I : Band) (M N : ℝ), 1 ≤ M → 1 ≤ N →
        (∀ θ hθ, FlightConeEnergy c I M (B.D θ).regular.2.2.2.2.2.2.1 (T θ hθ)) →
        (∀ θ hθ, FlightConeEnergy c I N (A.large.D θ).regular.2.2.2.2.2.2.1 (U θ hθ)) →
        ∃ K ≥ max B.C A.large.C,
          (∀ θ hθ, (A.small.family θ hθ).comparison K) ∧
          (∀ θ hθ, (A.outer.family θ hθ).comparison K) := by
  obtain ⟨T,hT,hs⟩ := box_transport A.small
  obtain ⟨U,hU,ho⟩ := box_transport A.outer
  refine ⟨T,U,hT,hU,?_⟩
  intro I M N hM hN hSmall hOuter
  let K := max (max B.C A.large.C) (max (18*M^2) (18*N^2))
  exact ⟨K,le_max_left ..,
    hs I M hM hSmall K ((le_max_left ..).trans (le_max_right ..)),
    ho I N hN hOuter K ((le_max_right ..).trans (le_max_right ..))⟩

end QG.Scalar.Fields
