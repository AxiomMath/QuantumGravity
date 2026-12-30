import QG.Scalar.Fields.Flight.Screen.FlightFrameSignedSeries
import QG.Scalar.Measurements.Survey.Rim.PilotChosenDesign
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameMotion
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameSeries
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameSymbols
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPhysicalBanks
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPaths

/-! A single physical launch for the two banks and the scheduled comparison. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Laboratory Canonical Canonical.Stations
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)
open QG.Scalar.Geometry
open Barriers (modes)
open scoped Matrix InnerProductSpace SchwartzMap Topology

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

set_option maxHeartbeats 12000000

/-- Construct the homogeneous path on the actual prior. The inverse comparison
at phase one is used twice, on the screened series for localization and on the
full inverse for the scheduled comparison with the second quadrature. -/
theorem pilotGrazingPaths_of_symbols {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ)
    (smallRow : Bool := false) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x} {O : History → Tangent},
      QG.Scalar.Integration.PilotBounds F e O → e.flow = F.flow → e.radius ≤ F.base.radius → e.lift = F.base.lift →
    ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param} (B : SeedBox e hχ b τ center),
    (∀ θ ∈ closedBall center B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
    ∀ {ρ : ℝ}, cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} →
    ∀ {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C)
      {I : Band} (hI : I.B ≤ 7*b/8) {C₀ : ℝ},
    StationAngularTransport O (B.prior hτ V I hI) C₀ →
    ∀ J : SeedPilotAnnulus B, PilotGrazingFrameSymbols F J ρ smallRow → PilotGrazingPaths F J ρ := by
  obtain ⟨δ,hδ,propagate⟩ := flight_frame_signed_series F hτ
  obtain ⟨δ',hδ',sample⟩ := pilotGrazingFrameTrial F hτ
  refine ⟨min δ δ',lt_min hδ hδ',?_⟩
  intro x e O hF hFlow hRadius hLift χ hχ b center B small ρ thick C V I hI C₀ transport J symbols
  have trials := sample B hFlow hF.size hF.time hRadius hLift
    (fun θ hθ => (small θ hθ).trans_le (min_le_right ..)) thick V hI J
  obtain ⟨L,W,hW,inputs⟩ := symbols
  obtain ⟨design,_,_,depth,sine,_⟩ := exists_pilotChosenDesign (fun _ => 1) (fun _ => 1)
    (fun _ => 0) 1 1 1 le_rfl (fun _ => zero_lt_one) (fun _ => zero_lt_one) zero_lt_one zero_lt_one
  refine ⟨0,?_⟩
  intro κ costs
  have hκ i := (costs i).2
  obtain ⟨R,_,hR,D₀,_,slices,M₀,hM₀,H₀,hH₀,_,_,_,Δ₀,hΔ₀,d₀,hd₀,_,_,T₀,hT₀,solve⟩ :=
    J.frameSeries hτ V hI F.base hLift hRadius L hW 0 design κ hκ smallRow
  obtain ⟨D,hD,R',hR',E,hE,motion⟩ := B.grazingMotion hτ F.base hLift hRadius L hW hR
  obtain ⟨A,hA,schedule⟩ := trials κ hκ hR hM₀ hH₀
  obtain ⟨Δ,hΔ,r,hr,d,hd,order,T,hT,estimates⟩ := inputs D hD R' hR' E hE d₀ hd₀ T₀ hT₀
    Δ₀ ⟨hΔ₀.1,hΔ₀.2.trans (min_le_left ..)⟩
  have hHalf : Δ < τ/2 := (hΔ.2.trans (hΔ₀.2.trans (min_le_left ..))).trans_lt
    (J.cap.trans_le (min_le_right ..))
  obtain ⟨K,hK,S,hS,start⟩ := solve Δ hΔ r hr hd order T hT
  obtain ⟨frozen,k,d',hd',order',T',hT',M,hM,localTests⟩ := estimates S hS
  have hPrice : 1 ≤ max K M := hK.trans (le_max_left ..)
  obtain ⟨H,hH,follow⟩ := propagate B hRadius hLift
    (fun θ hθ => (small θ hθ).trans_le (min_le_left ..)) hR' hPrice r S hS
  have hBound : 1 ≤ max H M := hH.trans (le_max_left ..)
  obtain ⟨bank,hBank,read⟩ := J.physicalBanks hF transport hLift hRadius κ hκ hBound hD
    r k hd' order' T' hT' S hS
  obtain ⟨l₀,tests⟩ := eventually_atTop.mp localTests
  have large : ∀ᶠ N : ℕ in atTop, l₀ ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop l₀)
  refine ⟨R,hR,τ,⟨hτ,le_rfl⟩,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (half_pos hΔ.1)] with t₀ ht₀
  intro _ htJ
  have short : t₀ ∈ Ioc 0 Δ := ⟨ht₀.1,ht₀.2.trans (half_le_self hΔ.1.le)⟩
  have onPrior : t₀ ∈ Ioc 0 J.T := ⟨ht₀.1,htJ⟩
  refine ⟨A,hA,?_⟩
  intro ε hε ξ hξ
  refine ⟨6,bank,hBank,?_⟩
  filter_upwards [large,flight_frame_scales κ hκ (zero_le_one.trans hH),start ε hε,read,
    schedule ε hε ξ hξ hD L hW hR' (zero_le_one.trans hH) (2*r) S hS frozen]
    with N hN scales launch localize trial
  intro i hi θ hθ y p ray hDepth unit hSine strip carrier
  let l := Real.sqrt carrier
  have corridor t (ht : t ∈ Icc 0 t₀) : ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2 :=
    ⟨(strip t ht).1,(strip t ht).2.1,(strip t ht).2.2.1⟩
  obtain ⟨_,z,hz,_,_,axes,u,f₀,Y,P,B₀,X,_,_,hY,hP,extended,chart,_,evolve⟩ :=
    launch i hi θ hθ t₀ short y p ray (by rwa [depth]) unit (by rwa [sine,one_pow]) corridor
  obtain ⟨Y₀,hY₀,make⟩ := slices θ hθ
  obtain ⟨Z,_,hZ,complete⟩ := motion θ hθ hY₀
  obtain ⟨hl,hNl,_⟩ := scales i hi
  obtain ⟨a,ha,shift,covariant,G,cont,bounds,row,symbol⟩ :=
    tests l (hN.trans hNl) θ hθ Z hZ Y P B₀ extended chart
  let list := fun s => a.map (fun g => g s)
  have size (s : ℝ) : (list s).length ≤ L := by simpa only [list,List.length_map] using ha
  have shifts s (hs : |s| < τ/2) : ∀ q ∈ list s, FlightFrameShift b W q := by
    intro q hq
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hq
    exact (shift s hs g hg).1
  have initial := shifts 0 (abs_zero.le.trans_lt (half_pos hτ))
  obtain ⟨T₁,hT₁⟩ := make (list 0) (size 0) initial
  obtain ⟨U,hU₀,frame⟩ := complete a ha shift hT₁
  rw [← hU₀] at hT₁
  obtain ⟨axis,mate,pair,odd,_⟩ := axes hY₀ (size 0) initial hT₁
  obtain ⟨path,onArm⟩ := trial i hi θ hθ axis mate pair t₀ onPrior
  obtain ⟨principal,q,m,w,ev⟩ := evolve G cont bounds row
  let f := flightFrameSeed c (U 0) l z
  let seed := energyData c (seedLabel c χ θ)
  have inside (s) (hs : s ∈ Icc 0 t₀) : |s| < Δ := by
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans_lt (ht₀.2.trans_lt (half_lt_self hΔ.1))
  have tube (s) (hs : s ∈ Icc 0 t₀) :
      ‖Y s‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖P s‖ ∧ ‖P s‖ ≤ 2 := by
    rw [hY hs,hP hs]
    exact corridor s hs
  have atDate s (hs : s ∈ Icc 0 t₀) :=
    symbol s ⟨hs.1,hs.2.trans ht₀.2⟩ (tube s hs).1 (tube s hs).2.1 (tube s hs).2.2
      (principal s (Ioo_subset_Icc_self (abs_lt.mp (inside s hs)))).1
  have generator s (hs : s ∈ Icc 0 t₀) := (atDate s hs).2
    (frame s ((inside s hs).trans hHalf)).2.1 (frame s ((inside s hs).trans hHalf)).2.2.1
    (frame s ((inside s hs).trans hHalf)).2.2.2 (U s) (frame s ((inside s hs).trans hHalf)).1
  have price t (ht : t ∈ Icc 0 t₀) := follow hl (hHalf.trans (half_lt_self hτ)) (inside t ht)
    θ hθ (y := Y) (p := P) (tube t ht).2.1 (tube t ht).2.2 hK (le_max_left ..) hz ev
    (T := T₀+T) (fun j => add_nonneg (hT₀ j) (hT j)) hT (fun s hs => (principal s hs).1)
    bounds Z a U (D₀ := D) (fun s hs =>
      ⟨hZ s (hs.trans hHalf),(frame s (hs.trans hHalf)).1,
        fun g hg => ⟨(shift s (hs.trans hHalf) g hg).2.1,(shift s (hs.trans hHalf) g hg).2.2.1⟩⟩)
    (by
      rw [uIcc_of_le ht.1]
      intro s hs v hv h hh
      have hs' : s ∈ Icc 0 t₀ := ⟨hs.1,hs.2.trans ht.2⟩
      exact (generator s hs' _ v hv h hh).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
  refine ⟨f,F.tangent seed f,0,path,?_,?_⟩
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hTime := inside t ht'
    have error := (price t ht').2.2.1
    simp only [one_smul] at error
    exact localize i hi θ hθ t₀ onPrior y p ray unit hSine corridor axis.1 (odd covariant).1
      ev hY hP t ht' hTime (hZ t (hTime.trans hHalf)) (list t)
      (error.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
      ((atDate t ht').1.at_date ev hTime (le_max_right ..))
  · intro t ht
    obtain ⟨ht',sampleAt⟩ := onArm t ht
    have date := Ioo_subset_Icc_self ht'
    have htHalf := (inside t date).trans hHalf
    have fit := price t date
    have series := fit.1
    rw [hY date,hP date] at series
    have first := (fit.2.2.2 1 (by simp)).2.2
    simp only [one_smul] at first
    obtain ⟨hy,hp,hp'⟩ := corridor t date
    exact sampleAt hy hp hp' (hZ t htHalf) (size t) (shifts t htHalf) (frame t htHalf).1
      series first (fit.2.2.2 Complex.I (by simp)).2.2

end QG.Scalar.Measurements.Stations
