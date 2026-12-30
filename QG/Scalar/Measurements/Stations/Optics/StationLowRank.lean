import QG.Scalar.Measurements.Stations.Optics.StationLowDomain
import QG.Scalar.Measurements.Stations.Optics.StationLowRange

/-! Quantitative low rank on a fixed signed neighborhood of the reference point. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (EinsteinFlow)
open PilotGrazingAmbient PilotGrazingNewtonMargin
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {a τ b δ : ℝ} {J : Param × QuotientPoint → QuotientPoint}

/-- The lower bounds precede the choices of positive amplitude and cone radius. -/
theorem StationLowDomain.rank (D : StationLowDomain e χ τ a) (ha : 0 < a) :
    ∃ ρ > (0:ℝ), ∀ w ∈ stationLowRegion a ρ,
      w ∈ stationLowRegion a D.δ ∧ 1/2 < |D.factors.F w| ∧
        1/2 < |D.factors.U w| ∧ a/5 < |D.factors.W w| := by
  let w := ((((0,a) : Param),(0:ℝ)),(0:ℝ))
  have hδ := D.factors.width
  have h₀ : w ∈ stationLowRegion a D.δ :=
    ⟨mem_ball_self hδ,neg_lt_zero.mpr hδ,hδ⟩
  have hopen : IsOpen (stationLowRegion a D.δ) := isOpen_ball.prod isOpen_Ioo
  have hn := hopen.mem_nhds h₀
  obtain ⟨hF,hU,hW⟩ := D.origin
  have hf : 1/2 < |D.factors.F w| := by rw [hF]; norm_num
  have hu : 1/2 < |D.factors.U w| := by rw [hU]; norm_num
  have hw : a/5 < |D.factors.W w| := by rw [hW,abs_of_pos (by positivity)]; linarith
  have hBounds := (hopen.eventually_mem h₀).and
    (((D.factors.radial.continuousOn.continuousAt hn).abs.eventually_const_lt hf).and
      (((D.factors.clock.continuousOn.continuousAt hn).abs.eventually_const_lt hu).and
        ((D.factors.pivot.continuousOn.continuousAt hn).abs.eventually_const_lt hw)))
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hBounds
  refine ⟨ρ,hρ,fun p hp => hball ?_⟩
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
  exact ⟨hp.1,abs_lt.mpr hp.2⟩

/-- Affine translation by the equatorial clock of the actual cut. -/
def StationLowDomain.bondi (D : StationLowDomain e χ τ a) (θ : Param) (b : ℝ)
    (p : QuotientPoint) : QuotientPoint :=
  let y := rimStrengthToAmplitude c θ
  (D.K (y,p.1+p.2) - D.K (y,b),D.R (y,p))

/-- A single signed low chart covers the full closed physical cone, including its axis. -/
theorem StationLowDomain.cover (D : StationLowDomain e χ τ a) (ha : 0 < a)
    {ρ : ℝ} (hrank : ∀ w ∈ stationLowRegion a ρ,
      w ∈ stationLowRegion a D.δ ∧ 1/2 < |D.factors.F w| ∧
        1/2 < |D.factors.U w| ∧ a/5 < |D.factors.W w|)
    {θ : Param} {z : Label} (hz : z = seedLabel c χ θ)
    (P : SeedDiamondRawInputs e z τ b) {u v : QuotientPoint → ℝ}
    (h : StationProbeChart P b 0 (D.bondi θ b) u v)
    (he : D.bondi θ b (0,b) = (0,P.rim)) :
    let y := rimStrengthToAmplitude c θ
    let σ := D.K (y,b)
    y.1 ≠ 0 → y ∈ ball ((0,a) : Param) ρ →
    (∀ p, P.q p = D.J (y,p.1+σ,p.2)) →
    (∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 →
      |(D.bondi θ b p).1 + σ| < ρ ∧ (D.bondi θ b p).2 < ρ) →
    ∃ L : SeedMasterLowChart P, ∀ p : QuotientPoint,
      0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → D.bondi θ b p ∈ L.U ×ˢ L.I := by
  intro y σ hη hy hq hsmall
  let j := fun p : QuotientPoint => ((y,p.1+σ),p.2)
  have hJ : ContDiff ℝ ∞ j := (contDiff_const.prodMk
    (contDiff_fst.add contDiff_const)).prodMk contDiff_snd
  have hsub (p : QuotientPoint) (hu : |p.1+σ| < ρ) (hr : |p.2| < ρ) :
      j p ∈ stationLowRegion a ρ := by
    refine ⟨?_,abs_lt.mp hr⟩
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
    exact ⟨hy,hu⟩
  refine h.lowRange le_rfl P.radius_pos he hη (W := D.factors.W ∘ j)
    (D.factors.pivot.comp hJ.contDiffOn (fun p hp => (hrank _ (hsub p hp.1 hp.2)).1))
    ?_ ?_ hsmall
  · intro p hu hr
    exact abs_pos.mp ((by positivity : (0:ℝ) < a/5).trans (hrank _ (hsub p hu hr)).2.2.2)
  · intro p hp hu hr hpos
    obtain ⟨hmem,hf,hg,_⟩ := hrank _ (hsub p hu hr)
    obtain ⟨h₁,h₂,h₃⟩ := D.factors.read P hz hη hq p hp hmem hpos
    rw [h₁,h₂]
    exact ⟨mul_ne_zero hη (abs_pos.mp (lt_trans (by norm_num) hf)),
      mul_ne_zero hη (abs_pos.mp (lt_trans (by norm_num) hg)),fun hr => (h₃ hr).2⟩

end QG.Scalar.Measurements.Stations
