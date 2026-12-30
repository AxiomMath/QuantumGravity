import QG.Scalar.Measurements.Stations.Optics.StationOpticalWaves
import QG.Scalar.Measurements.Stations.Optics.StationOpticalRaw

/-! The radial and time directions of the same signed probe at the initial line. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private singletonPsi from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b d t : ℝ} {χ : Test} {θ : Param} {P : SeedDiamondRawInputs e z τ b}
  {Q F : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}

/-- The raw areal identity holds as a germ about any interior point. -/
theorem StationProbeChart.changeRadius (h : StationProbeChart P d t Q u v)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    (hf : ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 → P.q (Q p) = F p)
    {p : QuotientPoint} (ht : t < p.1) (hd : p.1+p.2 < d) (hp : 0 < p.2) :
    P.q ∘ Q =ᶠ[𝓝 p] F ∧ (fun q => (Q q).2) =ᶠ[𝓝 p] stationOpticalRadius e z F := by
  have hn : ∀ᶠ q in 𝓝 p, t < q.1 ∧ q.1+q.2 < d ∧ 0 < q.2 :=
    (continuous_fst.continuousAt.eventually (lt_mem_nhds ht)).and
      (((continuous_fst.add continuous_snd).continuousAt.eventually (gt_mem_nhds hd)).and
        (continuous_snd.continuousAt.eventually (lt_mem_nhds hp)))
  refine ⟨hn.mono fun q hq => hf q hq.1.le hq.2.1.le hq.2.2,?_⟩
  filter_upwards [hn] with q hq
  obtain ⟨_,ha,hr,_⟩ := h.interior q hq.1.le hq.2.1.le hq.2.2
  rw [stationOpticalRadius,← hf q hq.1.le hq.2.1.le hq.2.2]
  exact ((P.stationOpticalRaw hχ hz).1 _ ha hr.le).symm

/-- At the reflection slice the temporal and radial clock derivatives
coincide. The radial component is determined by the outgoing slope. -/
theorem StationProbeChart.changeDirections (h : StationProbeChart P d t Q u v)
    {p : QuotientPoint} (ht : t ≤ p.1) (hd : p.1+p.2 ≤ d) (hp : 0 < p.2)
    (hZero : fderiv ℝ (fun q => (Q q).2) p (1,0) = 0) :
    ∃ ρ : ℝ, fderiv ℝ Q p (1,0) = (-ρ,0) ∧
      fderiv ℝ Q p (0,1) = (-ρ,ρ * (P.fields.V (Q p) / (Q p).2)) := by
  obtain ⟨hQ,_,_,ρ,κ,_,_,hOut,hIn,_⟩ := h.interior p ht hd hp
  let L := fderiv ℝ Q p
  have hPlus := hOut.self_of_nhds
  rw [show ((1,1) : QuotientPoint) = (1,0) + (0,1) by ext <;> norm_num,map_add] at hPlus
  rw [show ((1,-1) : QuotientPoint) = (1,0) - (0,1) by ext <;> norm_num,map_sub] at hIn
  rw [((hQ.differentiableAt (by norm_num)).hasFDerivAt.snd).fderiv] at hZero
  change (L (1,0)).2 = 0 at hZero
  have hT : (L (1,0)).1 + (L (0,1)).1 = -2*ρ p := congrArg Prod.fst hPlus
  have hR : (L (1,0)).1 - (L (0,1)).1 = 0 := congrArg Prod.fst hIn
  have hV : (L (1,0)).2 + (L (0,1)).2 = ρ p * (P.fields.V (Q p)/(Q p).2) :=
    congrArg Prod.snd hPlus
  refine ⟨ρ p,Prod.ext ?_ hZero,Prod.ext ?_ ?_⟩
  · change (L (1,0)).1 = -ρ p
    linarith only [hT,hR]
  · change (L (0,1)).1 = -ρ p
    linarith only [hT,hR]
  · simpa only [hZero, zero_add] using hV

end QG.Scalar.Measurements.Stations
