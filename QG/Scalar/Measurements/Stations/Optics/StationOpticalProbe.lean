import QG.Scalar.Measurements.NullFaces.Flux.StationProbeChart
import QG.Scalar.Measurements.Stations.Optics.StationOpticalLaw
import QG.Scalar.Measurements.Stations.Optics.StationOpticalPullback

/-! The reflected optical chart supplies the Bondi generator and both probe potentials. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

/-- The optical ray identities give the chart on the whole positive part of the cone,
with the outgoing generator identity on an open neighborhood of each interior point. -/
theorem stationOpticalProbe {P : SeedDiamondRawInputs e z τ b}
    {b' : ℝ} {D : Canonical.Null.Diamond e b' z} (S : FacePastSphericalFields D)
    {V : Set QuotientPoint} (ho : IsOpen V) {d t l : ℝ}
    (hIn : ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 ≤ p.2 → p ∈ V)
    {K : ℝ → ℝ} {F : QuotientPoint → QuotientPoint}
    {r u w : QuotientPoint → ℝ} (hF : ContDiffOn ℝ ∞ F V) (hr : ContDiffOn ℝ ∞ r V)
    (hK : ∀ p ∈ V, ContDiffAt ℝ ∞ K (p.1+p.2) ∧ deriv K (p.1+p.2) < 0)
    (hAxis : ∀ s, (s,0) ∈ V → r (s,0) = 0) :
    let Q := fun p : QuotientPoint => (K (p.1+p.2)-l,r p)
    let v := seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)
    (∀ p ∈ V, Q p ∈ P.U ×ˢ P.S ∧ P.q (Q p) = F p) →
    (∀ p ∈ V, 0 < p.2 →
      let A := fderiv ℝ F p (1,1)
      let B := fderiv ℝ F p (1,-1)
      let E := singletonLapse e z (F p)^2*A.1*B.1
      let L := fderiv ℝ r p
      (F p).1 ∈ D.slab ∧ 0 < (F p).2 ∧ 0 < r p ∧
      A.2 = v ((F p).1,-(F p).2)*A.1 ∧ B.2 = -v (F p)*B.1 ∧
      (1+p.2^2*u p)/p.2^2 = E/(r p)^2 ∧
      w p = -(3*(E+L (1,1)*L (1,-1))/(r p)^2)) →
    StationProbeChart P d t Q u w := by
  intro Q v hQF hOptical
  let ρ (p : QuotientPoint) := -deriv K (p.1+p.2)
  let L := fderiv ℝ r
  let κ (p : QuotientPoint) := -L p (1,-1)
  let A (p : QuotientPoint) := fderiv ℝ F p (1,1)
  let B (p : QuotientPoint) := fderiv ℝ F p (1,-1)
  let E (p : QuotientPoint) := singletonLapse e z (F p)^2*(A p).1*(B p).1
  let σ : QuotientPoint →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hSum (p : QuotientPoint) : HasFDerivAt (fun q : QuotientPoint => q.1+q.2) σ p :=
    (hasFDerivAt_fst (p := p)).add (hasFDerivAt_snd (p := p))
  have hσPlus : σ (1,1) = 2 := by change (1 : ℝ) + 1 = 2; norm_num
  have hσMinus : σ (1,-1) = 0 := by change (1 : ℝ) + -1 = 0; norm_num
  have hSmooth (p : QuotientPoint) (hp : p ∈ V) : ContDiffAt ℝ ∞ Q p :=
    (((hK p hp).1.comp p (contDiffAt_fst.add contDiffAt_snd)).sub contDiffAt_const).prodMk
      (hr.contDiffAt (ho.mem_nhds hp))
  have hRho (p : QuotientPoint) (hp : p ∈ V) :
      DifferentiableAt ℝ ρ p ∧ fderiv ℝ ρ p (1,-1) = 0 := by
    have hK' := (((hK p hp).1.derivWithin (m := 1) (by simp)).neg.differentiableAt_one)
    have h := hK'.hasFDerivAt.comp p (hSum p)
    change HasFDerivAt ρ _ p at h
    refine ⟨h.differentiableAt,?_⟩
    rw [h.fderiv,ContinuousLinearMap.comp_apply,hσMinus,map_zero]
  have hJac (p : QuotientPoint) (hp : p ∈ V) (a : QuotientPoint) :
      fderiv ℝ Q p a = (σ a * deriv K (p.1+p.2), L p a) := by
    have hComp := ((hK p hp).1.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt p (hSum p)
    have hRadius := ((hr.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h := (hComp.sub_const l).prodMk hRadius
    change HasFDerivAt Q _ p at h
    rw [h.fderiv,ContinuousLinearMap.prod_apply]
    exact Prod.ext (mul_comm _ _) rfl
  have hPlus (p : QuotientPoint) (hp : p ∈ V) : fderiv ℝ Q p (1,1) = (-2*ρ p,L p (1,1)) := by
    rw [hJac p hp,hσPlus]
    simp [ρ]
  have hMinus (p : QuotientPoint) (hp : p ∈ V) : fderiv ℝ Q p (1,-1) = (0,-κ p) := by
    rw [hJac p hp,hσMinus,zero_mul]
    simp [κ]
  have hPull (p : QuotientPoint) (hp : p ∈ V) (hpos : 0 < p.2) :
      L p (1,1) = ρ p * (P.fields.V (Q p)/(Q p).2) ∧
      E p = ρ p * κ p * P.fields.k (Q p) := by
    obtain ⟨hDate,hRadius,hAreal,hA,hB,_,_⟩ := hOptical p hp hpos
    have hEq : P.q ∘ Q =ᶠ[𝓝 p] F := by
      filter_upwards [ho.mem_nhds hp] with q hq
      exact (hQF q hq).2
    have hFDiff := (hF.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
    have hJet := (hFDiff.hasFDerivAt.congr_of_eventuallyEq hEq).fderiv
    refine P.stationOpticalPullback (hQF p hp).1 hAreal
      ((hSmooth p hp).differentiableAt (by simp)) (neg_pos.mpr (hK p hp).2)
      (hPlus p hp) (hMinus p hp) ?_
    dsimp only
    intro n hn
    rw [hJet,hEq.eq_of_nhds]
    let X : Four := ((A p).1,(A p).2 • n)
    let Y : Four := ((B p).1,(B p).2 • n)
    let g := D.g ((F p).1,(F p).2 • n)
    change metricPair g X X = 0 ∧ metricPair g X Y = -2*E p
    have hX : X = ((A p).1,(v ((F p).1,-(F p).2)*(A p).1) • n) := by
      exact Prod.ext rfl (congrArg (fun a : ℝ => a • n) hA)
    have hY : Y = ((B p).1,(-v (F p)*(B p).1) • n) := by
      exact Prod.ext rfl (congrArg (fun a : ℝ => a • n) hB)
    rw [hX,hY]
    exact S.stationOpticalLaw (a := (A p).1) (b' := (B p).1) hDate hRadius n hn
  refine ⟨?_,?_⟩
  · intro s hs
    have hp : (s,0) ∈ V := hIn (s,0) hs.1 (by simpa only [add_zero] using hs.2) le_rfl
    exact ⟨(hSmooth (s,0) hp).of_le (by simp),(hQF (s,0) hp).1.1,hAxis s hp⟩
  · intro p ht hd hpos
    have hp := hIn p ht hd hpos.le
    obtain ⟨_,_,hAreal,_,_,hAngular,hMass⟩ := hOptical p hp hpos
    obtain ⟨hL,hE⟩ := hPull p hp hpos
    refine ⟨(hSmooth p hp).of_le (by simp),(hQF p hp).1,hAreal,ρ,κ p,(hRho p hp).1,(hRho p hp).2,
      ?_,hMinus p hp,?_,?_⟩
    · have hPositive : ∀ᶠ q : QuotientPoint in 𝓝 p, 0 < q.2 :=
        (isOpen_Ioi.preimage continuous_snd).mem_nhds (show p ∈ Prod.snd ⁻¹' Ioi (0 : ℝ) from hpos)
      filter_upwards [ho.mem_nhds hp,hPositive] with q hq hqpos
      rw [hPlus q hq,(hPull q hq hqpos).1]
    · change (1+p.2^2*u p)/p.2^2 = E p/(r p)^2 at hAngular
      rw [hE] at hAngular
      exact hAngular
    · change w p = -(3*(E p+L p (1,1)*L p (1,-1))/(r p)^2) at hMass
      rw [hMass,hE,hL,show L p (1,-1) = -κ p by simp [κ]]
      ring

end QG.Scalar.Measurements.Stations
