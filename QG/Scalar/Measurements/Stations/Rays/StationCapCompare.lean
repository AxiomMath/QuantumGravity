import QG.Scalar.Measurements.Stations.Rays.StationCapCanonicalCuts

/-! Uniform comparison with the affine energy using the true canonical momentum. -/

noncomputable section

open Metric Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped InnerProductSpace ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

open private capEnergy_rates from QG.Scalar.Measurements.Stations.Rays.StationCapEnergy

/-- Uniform finite-list comparison of canonical energy with the common trace energy. -/
def StationRankCone.CanonicalBound {u v : QuotientPoint → ℝ} (C : StationRankCone D B θ u v H)
    (K : ℝ) : Prop :=
  let E := C.P.realize hχ C.hz
  ∀ {G : Profile} (T : StationCapField C G) (S : Finset ModeIndex) (P : Finset StationPolarIndex),
    (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
    let I := T.canonicalEnergy S P
    let J := stationCapEnergy E.B G S P
    0 ≤ I ∧ 0 ≤ J ∧ I ≤ K*J ∧ J ≤ K*I

/-- On any chosen low-rank chart the same canonical energy comparison holds
before the mark, Ward density, trace, solution and angular cutoff. -/
theorem StationLowDomain.canonicalOn (D : StationLowDomain e χ τ a) (ha : 0 < a) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p₀ : Param := (Real.pi*c.G*η^2,a)
      ∀ d ∈ Icc b (2*b), ∀ B : SeedBox e hχ d τ p₀, B.r = r →
      Nonempty (StationRankBox D B) ∧
      ∀ R : StationRankBox D B, ∃ K ≥ (1:ℝ), ∀ θ ∈ closedBall p₀ B.r,
      ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
        (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
        C.CanonicalBound K := by
  filter_upwards [D.uniform (hχ := hχ) ha,D.capClock (hχ := hχ) ha,self_mem_nhdsWithin]
    with b hU hK hb
  filter_upwards [hU,hK] with η hU' hK'
  filter_upwards [hU',hK'] with r hU'' hK''
  intro p₀ d hd B hB
  obtain ⟨M,_,hM⟩ := hU''
  obtain ⟨chart,bound⟩ := hM d hd B hB
  refine ⟨chart,?_⟩
  intro R
  have hd₀ := (show 0 < b from hb).trans_le hd.1
  obtain ⟨L,hL,hCut⟩ := R.capEnergy hd₀ (M := M)
    (fun θ hθ _ C => ⟨bound θ hθ C,hK'' d hd B hB θ hθ C⟩)
  obtain ⟨N,hN,hdN,rates⟩ := capEnergy_rates R hd₀
  obtain ⟨A,hA,hMomentum⟩ := stationCapCanonicalCuts hN (le_max_left N M) hd₀ hdN
  refine ⟨A*L,one_le_mul_of_one_le_of_one_le hA hL,?_⟩
  intro θ hθ H C G T S P ho I J
  obtain ⟨control,rate⟩ := rates θ hθ
  obtain ⟨_,hJ,hIJ,hJI⟩ := hCut θ hθ C T S P ho
  obtain ⟨hI,hCI,hIC⟩ := hMomentum C ((bound θ hθ C).mono (le_max_right N M))
    control (rate C (hK'' d hd B hB θ hθ C)) T S P ho
  refine ⟨hI,hJ,?_,?_⟩
  · exact (hIC.trans (mul_le_mul_of_nonneg_left hIJ (zero_le_one.trans hA))).trans_eq
      (mul_assoc A L J).symm
  · exact (hJI.trans (mul_le_mul_of_nonneg_left hCI (zero_le_one.trans hL))).trans_eq
      (show L*(A*I) = A*L*I by ring)

/-- Select the chart and its comparison constant together. The initial
energy uses the polar momentum with its connection. -/
theorem StationLowDomain.canonical (D : StationLowDomain e χ τ a) (ha : 0 < a) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p₀ : Param := (Real.pi*c.G*η^2,a)
      ∀ d ∈ Icc b (2*b), ∀ B : SeedBox e hχ d τ p₀, B.r = r →
      ∃ R : StationRankBox D B, ∃ K ≥ (1:ℝ), ∀ θ ∈ closedBall p₀ B.r,
      ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
        (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
        C.CanonicalBound K := by
  filter_upwards [D.canonicalOn (hχ := hχ) ha] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with r hr
  intro p₀ d hd B hB
  obtain ⟨⟨R⟩,bound⟩ := hr d hd B hB
  exact ⟨R,bound R⟩

end QG.Scalar.Measurements.Stations
