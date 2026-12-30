import QG.Scalar.Measurements.Stations.Variation.StationVaryTransport
import QG.Scalar.Measurements.Stations.Variation.StationVaryStopped
import QG.Scalar.Measurements.Stations.Optics.StationOpticalData

/-! Accumulated displacement for the original station prior at arbitrary dates. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Stations

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {S : History → Tangent} {F : Geometry.EinsteinFlow c} {τ b : ℝ}
  {χ : Test} {H : Harmonics}

/-- Each axis may stop at its own date. The constant precedes both
the scale and the choice of a finite synthesis. -/
def StationVaryDated (S : History → Tangent) (P : Prior e χ b H) (R : ℝ) : Prop :=
  ∀ θ φ : P.box, ∀ {ι : Type} [Fintype ι] {N : ℕ} {G : ℝ} {f : ι → Bool → Amp},
    stationBoundedAxesOn N b G f → 0 ≤ G →
    ∀ t : ι → Bool → ℝ, (∀ i j, t i j ∈ Icc 0 P.time) → ∀ z : ι → Bool → ℝ,
      let U := stationVaryReturn S (P.z θ.val) (P.z φ.val)
      normAmp ((∑ i, ∑ j, z i j • U (t i j) (f i j)) - ∑ i, ∑ j, z i j • f i j) ≤
        R*G*N*‖θ.val-φ.val‖*Real.sqrt (∑ i, ∑ j, (z i j)^2)

def stationVaryCap (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) : ℝ := (stationVary_transport hF hS hτ).choose

theorem stationVaryCap_pos (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) : 0 < stationVaryCap hF hS hτ :=
  (stationVary_transport hF hS hτ).choose_spec.1

theorem StationProbeBox.dated {hχ : Completion χ} {p : Param} {B : SeedBox e hχ b τ p}
    {cap C : ℝ} (A : StationProbeBox B cap)
    (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) (hs : cap ≤ stationVaryCap hF hS hτ)
    (V : ∀ θ ∈ closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) :
    let P := B.prior hτ V I hI
    ∃ R > (0:ℝ), StationVaryDated S P R := by
  intro P
  obtain ⟨L,hL,hPath⟩ := (stationVary_transport hF hS hτ).choose_spec.2 B
    (fun θ hθ => (A.size θ hθ).trans_le hs)
  have hT : P.time = τ/2 := rfl
  refine ⟨L*P.time,mul_pos hL P.future.1,?_⟩
  intro θ φ ι _ N G f hf hG t ht z U
  obtain ⟨h₀,hd⟩ := hPath θ.val θ.property φ.val φ.property
  have hD := stationVary_stopped hf hG U (stationVaryReturn.bounded S _ _)
    (mul_nonneg hL.le (norm_nonneg (θ.val-φ.val))) P.future.1.le h₀
    (fun a ha hg s h => hd a ha hg s (hT ▸ h)) t ht z
  exact hD.trans_eq (by ring)

end QG.Scalar.Measurements.Stations
