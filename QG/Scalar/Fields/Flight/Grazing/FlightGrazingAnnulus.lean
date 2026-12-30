import QG.Scalar.Fields.Flight.Grazing.FlightGrazingRadial
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingSqueeze

/-! The cone derivative and the reflected component of the physical
symbol on the same compact optical annulus. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter Set Metric ScalarModel ScalarModel.Null Canonical.Stations
open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open Geometry.Dirichlet (StationaryEnergy)
open scoped InnerProductSpace ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}

/-- The two entries of the ordinary-frame symbol at the varied
parameter β. The frame itself is frozen at θ. -/
def flightGrazingSymbol (B : SeedBox e hχ b τ center) (θ : Param) (t : ℝ)
    (y p : Space3) (β : Param) : ℝ × ℝ :=
  let r := (t,‖y‖)
  let l := ((B.A θ).ψ r)^4
  let l' := ((B.A β).ψ r)^4
  let v := ‖p‖ * (B.A β).lightSpeed r
  let σ := ⟪grazingUnitRadius y,p⟫_ℝ * (B.A β).shift r
  ((v*l'/l + v/l'*l)/2 - σ,(v*l'/l - v/l'*l)/2)

theorem flight_grazing_annulus (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (J : SeedPilotAnnulus B) {K : Set Param} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hIn : K ⊆ B.V ∩ {θ : Param | 0 < θ.1}) :
    ∃ M ≥ (2:ℝ), ∀ {θ a : Param} {y p : Space3} {t h : ℝ},
      t ∈ Icc 0 J.T → ‖y‖ ∈ Icc J.lo J.hi → ‖p‖ ≤ 2 → ‖a‖ = 1 →
      0 < h → (∀ s ∈ Icc 0 h, θ+s • a ∈ K) →
      let l := ((B.A θ).ψ (t,‖y‖))^4
      let q := ScalarModel.Stations.coneFrequency (B.D θ).g t y p
      let d := fderiv ℝ (fun β => ScalarModel.Stations.coneFrequency (B.D β).g t y p) θ a
      let g := flightGrazingSymbol B θ t y p
      0 < l ∧ Real.sqrt l ≤ M ∧ (Real.sqrt l)⁻¹ ≤ M ∧ |d| ≤ M ∧
        g θ = (q,0) ∧ ∃ ν : ℝ, |ν| ≤ M ∧
        |(g (θ+h • a)).1 - q - h*d| ≤ M*h^2 ∧ |(g (θ+h • a)).2 - h*ν| ≤ M*h^2 := by
  let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ (Ioo (-τ) τ ×ˢ Ioi (0 : ℝ))
  let Q := K ×ˢ (Icc 0 J.T ×ˢ Icc J.lo J.hi)
  have hQ : IsCompact Q := hK.prod (isCompact_Icc.prod isCompact_Icc)
  have hCQ : Convex ℝ Q := hConv.prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hOpen : IsOpen U :=
    (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod (isOpen_Ioo.prod isOpen_Ioi)
  have hDate {t : ℝ} (ht : t ∈ Icc 0 J.T) : t ∈ Ioo (-τ) τ :=
    ⟨(neg_lt_zero.mpr hτ).trans_le ht.1,
      ht.2.trans_lt ((J.cap.trans_le (min_le_right ..)).trans (half_lt_self hτ))⟩
  have hQU : Q ⊆ U := fun _ hq =>
    ⟨hIn hq.1,hDate hq.2.1,J.posRadius.trans_le hq.2.2.1⟩
  obtain ⟨hv,hσ⟩ := B.pilot_radial_contDiffOn hτ V hI E hLift hRadius
  obtain ⟨hl,hl₀⟩ := flight_grazing_radial B hτ V hI E hLift hRadius
  obtain ⟨M,hM,h⟩ := flight_grazing_squeeze hQ hCQ hOpen hQU hv hσ hl hl₀
  refine ⟨M,hM,?_⟩
  intro θ a y p t h' ht hy hp ha hh hseg l q d g
  let r := (t,‖y‖)
  let j := ⟪grazingUnitRadius y,p⟫_ℝ
  have hr := J.posRadius.trans_le hy.1
  have hj : |j| ≤ 2 := by
    have h := abs_real_inner_le_norm (grazingUnitRadius y) p
    rw [grazingUnitRadius_norm (norm_pos_iff.mp hr),one_mul] at h
    exact h.trans hp
  have hp' : |‖p‖| ≤ 2 := by rwa [abs_of_nonneg (norm_nonneg _)]
  have hSeg (s : ℝ) (hs : s ∈ Icc 0 h') : (θ+s • a,r) ∈ Q := ⟨hseg s hs,ht,hy⟩
  obtain ⟨hlp,hlM,hiM,hD,hd,hν,hq,hm,hq',hm'⟩ := h ha hp' hj hh hSeg
  let v (β : Param) := ‖p‖ * (B.A β).lightSpeed r
  let σ (β : Param) := j * (B.A β).shift r
  let cone (β : Param) := ScalarModel.Stations.coneFrequency (B.D β).g t y p
  have hc (β : Param) : cone β = v β - σ β := by
    have hreg : r ∈ (B.A β).region := by
      rw [B.pilot_region]
      exact ⟨hDate ht,mem_univ _⟩
    have hEq := pilotGrazing_coneFrequency_of_ADM (p := p)
      ((B.A β).ψ_pos _ hreg) ((B.A β).lapse_pos _ hreg) ((B.A β).metric _ _ hreg hr)
    exact hEq.trans (by dsimp only [v,σ,j,PilotRadialADM.lightSpeed]; ring)
  have hθ : (θ,r) ∈ U := hQU (by
    simpa only [zero_smul,add_zero] using hSeg 0 (left_mem_Icc.mpr hh.le))
  have hAt : DifferentiableAt ℝ cone θ := by
    rw [show cone = fun β => v β - σ β from funext hc]
    have hMap := (hasFDerivAt_id (𝕜 := ℝ) θ).prodMk (hasFDerivAt_const r θ)
    have hvAt := (hv.contDiffAt (hOpen.mem_nhds hθ)).differentiableAt (by simp)
    have hsAt := (hσ.contDiffAt (hOpen.mem_nhds hθ)).differentiableAt (by simp)
    exact ((hvAt.hasFDerivAt.comp θ hMap).const_mul ‖p‖).differentiableAt.sub
      ((hsAt.hasFDerivAt.comp θ hMap).const_mul j).differentiableAt
  have hline : HasDerivAt (fun s : ℝ => θ+s • a) a 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add θ
  have hCone : HasDerivAt (fun s : ℝ => v (θ+s • a) - σ (θ+s • a)) d 0 :=
    (hAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (hc _).symm)
  have hdEq := hD.unique hCone
  rw [hdEq] at hd hq'
  rw [hq] at hq'
  rw [hm,sub_zero] at hm'
  have hBase : θ + (0:ℝ) • a = θ := by simp
  dsimp only [flightGrazingSpeed,flightGrazingMix] at hlp hlM hiM hν hq hm hq' hm'
  rw [hBase] at hlp hlM hiM hν hq hm hq' hm'
  have he : q = v θ - σ θ := hc θ
  refine ⟨hlp,hlM,hiM,hd,Prod.ext ?_ hm,_,hν,?_,hm'⟩
  · exact hq.trans he.symm
  · rw [he]
    exact hq'

end QG.Scalar.Fields
