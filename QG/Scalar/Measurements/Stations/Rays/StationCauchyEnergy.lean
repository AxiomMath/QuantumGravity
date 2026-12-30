import QG.Scalar.Measurements.Stations.Rays.StationCauchy
import QG.Scalar.Measurements.Stations.Rays.StationCollarWidth
import QG.Scalar.Measurements.Stations.Rays.StationCutEnergy

/-! One flat outer ball and one physical margin for the entire marked family. -/

noncomputable section

open Metric Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

/-- Ordinary equatorial fields on the two slightly larger balls. Each
finite list includes both components of any polar pair it meets. -/
def StationRankCone.Cauchy {u v : QuotientPoint → ℝ} (C : StationRankCone D B θ u v H)
    (I : Band) (t r M N : ℝ) : Prop :=
  let d := (C.P.realize hχ C.hz).B
  ∀ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
    (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
    StationCauchy c false t M (b := d) (S := S) (P := P) (StationFlatCutRead c I) ∧
    StationCauchy c true r N (b := b) (S := S) (P := P) C.CutRead

/-- Only the smooth Cauchy estimates see the larger balls. The result is
the original Ward comparison at the original affine endpoint. -/
theorem StationRankBox.cauchyCollarEnergy (R : StationRankBox D B)
    {K : ℝ} (hK : 1 ≤ K)
    (h : ∀ θ ∈ closedBall p B.r, ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
        (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
      C.CanonicalBound K)
    (hClock : ∀ θ ∈ closedBall p B.r, ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
        (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
      ∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B,
        C.P.fields.k (D.bondi θ b (b-C.X s,C.X s)) ≤ 2) :
    ∃ t ≥ (1:ℝ),
      (∀ θ ∈ closedBall p B.r, ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
        (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
          1 ≤ t-(C.P.realize hχ C.hz).B) ∧
      ∀ r > b, ∀ M ≥ (1:ℝ), ∀ N ≥ (1:ℝ), ∃ A ≥ (1:ℝ),
      ∀ θ ∈ closedBall p B.r, ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
        (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
      ∀ I, C.Cauchy I t r M N →
        FlightConeEnergy c I A (B.D θ).regular.2.2.2.2.2.2.1 H := by
  obtain ⟨L,hL,flat⟩ := R.collarWidth hClock
  have hT : 1 ≤ L+1 := hL.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨F,hF,pullF⟩ := stationCauchyBounds hT
  refine ⟨L+1,hT,fun θ hθ _ C => (flat θ hθ C).2.2.1,?_⟩
  intro r hr M hM N hN
  let D₀ := max 1 (max b b⁻¹)
  let D₁ := max D₀ (max (r-b) (r-b)⁻¹)
  have hD : 1 ≤ D₁ := (le_max_left 1 (max b b⁻¹)).trans (le_max_left ..)
  obtain ⟨G,hG,pullG⟩ := stationCauchyBounds hD
  have hMF := one_le_mul_of_one_le_of_one_le hM hF
  have hNG := one_le_mul_of_one_le_of_one_le hN hG
  refine ⟨(M*F)*(N*G)*Real.sqrt (45*K),
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hMF hNG)
      (Real.one_le_sqrt.mpr (by linarith only [hK])),?_⟩
  intro θ hθ H C I tests
  obtain ⟨hd,hi,hsep,hwidth,hinv⟩ := flat θ hθ C
  apply R.cutEnergy hθ C I hK (h θ hθ C) hMF hNG
  · intro S P ho
    exact pullF C.cone.length (hd.trans (le_add_of_nonneg_right zero_le_one))
      (hi.trans (le_add_of_nonneg_right zero_le_one))
      (sub_pos.mp (zero_lt_one.trans_le hsep)) hwidth hinv hM (tests S P ho).1
  · intro S P ho
    exact pullG C.P.radius_pos
      ((le_max_left b b⁻¹).trans ((le_max_right ..).trans (le_max_left ..)))
      ((le_max_right b b⁻¹).trans ((le_max_right ..).trans (le_max_left ..))) hr
      ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))
      hN (tests S P ho).2

theorem StationRankBox.cauchyEnergy (R : StationRankBox D B)
    {K : ℝ} (hK : 1 ≤ K)
    (h : ∀ θ ∈ closedBall p B.r, ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
        (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
      C.CanonicalBound K)
    (hClock : ∀ θ ∈ closedBall p B.r, ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
        (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
      ∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B,
        C.P.fields.k (D.bondi θ b (b-C.X s,C.X s)) ≤ 2) :
    ∃ t ≥ (1:ℝ), ∀ r > b, ∀ M ≥ (1:ℝ), ∀ N ≥ (1:ℝ), ∃ A ≥ (1:ℝ),
      ∀ θ ∈ closedBall p B.r, ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
        (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
      ∀ I, C.Cauchy I t r M N →
        FlightConeEnergy c I A (B.D θ).regular.2.2.2.2.2.2.1 H := by
  obtain ⟨t,ht,_,energy⟩ := R.cauchyCollarEnergy hK h hClock
  exact ⟨t,ht,energy⟩

end QG.Scalar.Measurements.Stations
