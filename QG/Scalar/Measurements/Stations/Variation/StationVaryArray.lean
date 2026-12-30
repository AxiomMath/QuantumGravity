import QG.Scalar.Measurements.Stations.Variation.StationLiftJoined
import QG.Scalar.Measurements.Stations.Variation.StationLiftOptical
import QG.Scalar.Measurements.Stations.Variation.StationVaryList

/-! Dated variation for every synthesis of an optical array. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Stations QG.Canonical.Null

namespace QG.Scalar.Measurements.Stations

open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false

/-- Vary all real synthesis coefficients and allow each axis its own date. -/
def StationVaryArray {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {b : ℝ} {H : Harmonics} (S : History → Tangent) (P : Prior e χ b H)
    (N : ℕ) (A : ℝ) {ι : Type} [Fintype ι] (f : P.box → ι → Bool → Amp) : Prop :=
  ∀ θ φ : P.box, ∀ t : ι → Bool → ℝ, (∀ i j, t i j ∈ Icc 0 P.time) →
    ∀ z : ι → Bool → ℝ, let U := stationVaryReturn S (P.z θ.val) (P.z φ.val)
    normAmp ((∑ i, ∑ j, z i j • U (t i j) (f θ i j)) - ∑ i, ∑ j, z i j • f φ i j) ≤
      A * N * ‖θ.val-φ.val‖ * Real.sqrt (∑ i, ∑ j, (z i j)^2)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b d τ ε cap C : ℝ} {p : Param}
  {O : Set Param} {F : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

/-- The fixed optical estimate and the supplied moving and dated estimates
give one constant before any scale or finite list is chosen. -/
theorem StationOpticalPair.joined (A : StationOpticalPair B d ε cap O F)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hτ : 0 < τ) {H : Harmonics}
    (V : ∀ θ ∈ closedBall p B.r, Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) {R : ℝ} (hR : 1 ≤ R)
    (u v : Param × QuotientPoint → ℝ) (S : History → Tangent) :
    let P := B.prior hτ V I hI
    ∀ W : P.box → Label → ModeIndex → QuotientPoint → ℝ,
      (∀ θ : P.box, let u₀ := fun s => u (θ.val,s)
        let v₀ := fun s => v (θ.val,s)
        StationWaveControl b (-b) R 9 u₀ v₀ ∧ StationWaveWard d (-b) u₀ v₀ (W θ) ∧
        StationOpticalFace (V θ.val θ.property) (fun a => F (θ.val,a)) u₀ v₀ (W θ)) →
      ∀ {T G L M₂ : ℝ}, 0 < T → StationVaryDated S P T → 0 ≤ G → 0 < L → 0 < M₂ →
      (∀ {N : ℕ} {Q : ℝ} {a : P.box → Amp} {J : P.box → ModeIndex → QuotientPoint → ℝ},
        0 ≤ Q → StationVarySynthesis c b W N L Q a J →
        ∀ θ φ : P.box, ∀ w, ∀ U : Finset ModeIndex,
          |∑ m ∈ U, stationVaryPair b (W θ-W φ) (J φ) w m| ≤
            M₂ * Real.sqrt N * ‖θ.val-φ.val‖ * Real.sqrt Q * normAmp (amplitude c.hbar w)) →
      ∃ D > (0:ℝ), ∀ {N : ℕ} {ι : Type} [Fintype ι] {f : P.box → ι → Bool → Amp},
        0 < N → StationVaryList c b W N L f → (∀ θ, stationBoundedAxesOn N b G (f θ)) →
        StationVaryArray S P N D f := by
  intro P W hW T G L M₂ hT hDate hG hL hM₂ hChange
  have hb : 0 < b := B.spans.1
  obtain ⟨M₁,hM₁,hFixed⟩ := A.fixed E hLift hRadius hτ V I hI hR u v W hW L hL
  refine ⟨T*G + M₁ + M₂, by positivity, ?_⟩
  intro N ι _ f hN hList hf θ φ t ht z
  obtain ⟨J,hJ⟩ := hList z
  have hQ : 0 ≤ ∑ i, ∑ j, (z i j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (z i j)
  have hWard (η : P.box) :
      StationWaveWard b 0 (fun s => u (η.val,s)) (fun s => v (η.val,s)) (W η) :=
    (hW η).2.1.restrict A.lengths.1.le (neg_nonpos.mpr hb.le)
  exact hJ.joined hb hN θ φ hDate hG (hf θ) (hWard θ) (hWard φ) hM₁.le hM₂.le
    (hFixed hN hQ hJ θ φ) (hChange hQ hJ θ φ) t ht

end QG.Scalar.Measurements.Stations
