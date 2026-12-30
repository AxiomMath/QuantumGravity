import QG.Scalar.Measurements.Stations.Rays.StationCauchyEnergy
import QG.Scalar.Measurements.Stations.Rays.StationCauchyWeights

/-! Uniform compact weights on the two prescribed positive families. -/

noncomputable section

open Metric Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}

/-- Take a positive margin on the physical side and uniform bounds for the
two energy weights. The compact tests are ordinary scalar and polar pairs. -/
def StationRankBox.weights (R : StationRankBox D B) (t : ℝ) (I : Band)
    (T : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B) : Prop :=
  ∃ r > b, ∃ M ≥ (1:ℝ), ∃ N ≥ (1:ℝ),
    ∀ θ hθ, ∃ C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (T θ hθ),
    let d := (C.P.realize hχ C.hz).B
    ∀ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
      (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
      StationCauchyWeights c false t M (b := d) (S := S) (P := P) (StationFlatCutRead c I) ∧
      StationCauchyWeights c true r N (b := b) (S := S) (P := P) C.CutRead

private theorem cauchyLoss {t M : ℝ} (ht : 0 < t) (hM : 1 ≤ M) :
    1 ≤ M * max (1+t) (2*Real.sqrt 5) :=
  one_le_mul_of_one_le_of_one_le hM
    ((le_add_of_nonneg_right ht.le).trans (le_max_left ..))

/-- The same tests suffice for every member of the optical pair. The flat
outer radius precedes the density. The physical margin can depend on it. -/
theorem StationLowDomain.weighted (D : StationLowDomain e χ τ a) (ha : 0 < a) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p₀ : Param := (Real.pi*c.G*η^2,a)
      ∀ d ∈ Icc b (2*b), ∀ Z : SeedBox e hχ d τ p₀, Z.r = r →
      ∃ R : StationRankBox D Z, ∃ t ≥ (1:ℝ),
      ∀ T : ∀ θ ∈ closedBall p₀ Z.r, Amp → FaceAffineL2 (Z.D θ).B,
      (∀ θ hθ, FlightWardOn (Z.D θ) hχ θ τ (T θ hθ)) →
      (∀ θ ∈ closedBall p₀ Z.r, 1 ≤ t - (Z.D θ).B) ∧
      ∀ I, R.weights t I T →
        ∃ A ≥ (1:ℝ), ∀ θ hθ, FlightConeEnergy c I A (Z.D θ).regular.2.2.2.2.2.2.1 (T θ hθ) := by
  filter_upwards [D.canonical (hχ := hχ) ha,D.capClock (hχ := hχ) ha] with b hb kb
  filter_upwards [hb,kb] with η hη kη
  filter_upwards [hη,kη] with r hr kr
  intro p₀ d hd Z hZ
  obtain ⟨R,K,hK,estimate⟩ := hr d hd Z hZ
  obtain ⟨t,ht,gap,applyPrice⟩ :=
    R.cauchyCollarEnergy hK estimate (fun θ hθ _ C => kr d hd Z hZ θ hθ C)
  refine ⟨R,t,ht,?_⟩
  intro T hT
  refine ⟨?_,?_⟩
  · intro θ hθ
    obtain ⟨C⟩ := R.member θ hθ (T θ hθ) (hT θ hθ)
    rw [C.endpoint]
    exact gap θ hθ C
  intro I tests
  obtain ⟨u,hu,M,hM,N,hN,probes⟩ := tests
  have ht₀ := zero_lt_one.trans_le ht
  have hu₀ := Z.spans.1.trans hu
  obtain ⟨A,hA,uniform⟩ := applyPrice u hu _ (cauchyLoss ht₀ hM) _ (cauchyLoss hu₀ hN)
  refine ⟨A,hA,?_⟩
  intro θ hθ
  obtain ⟨C,fields⟩ := probes θ hθ
  apply uniform θ hθ C
  intro S P ho
  exact ⟨(fields S P ho).1.cauchy ht₀ hM,(fields S P ho).2.cauchy hu₀ hN⟩

end QG.Scalar.Measurements.Stations
