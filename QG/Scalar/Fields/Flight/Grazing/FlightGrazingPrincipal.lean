import QG.Scalar.Fields.Flight.Grazing.FlightGrazingAnnulus
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingVariation
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingStrip

/-! Uniform passage from order-zero principal estimates to the differentiated
grazing generator on every direction of the installed seed. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations
open Canonical.BH.RegularFlow Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingFlightInsertions QG.Scalar.Laboratory.PilotGrazingDatePairs QG.Scalar.Laboratory.PilotGrazingFrozenSymbol
open QG.Scalar.Measurements.Stations
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {τ : ℝ}

/-- The same annular perturbation is used for the background, both
entries of the symbol and the Hamiltonian Hessian. The approximate
wave v and its carrier u are held fixed. -/
def FlightGrazingPrincipal (F : EinsteinFlow c) {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param} (B : SeedBox e hχ b τ center)
    (ρ ε : ℝ) (θ : Param) (t : ℝ) (y p : Space3) (κ : ℝ) (v u : Amp) : Prop :=
  let z := fun β => energyData c (seedLabel c χ β)
  let lam := ((B.A θ).ψ (t,‖y‖))^4
  ∀ β ∈ closedBall θ ρ,
    let g := flightGrazingSymbol B θ t y p β
    normAmp (F.gradient.linearization (F.flow (z β) t) v -
      flightGrazingFrozen c κ lam g.1 g.2 u) ≤ ε*Real.sqrt κ

/-- Given any additional smallness threshold, the seed cap and strip can
be chosen before the box. Only the undifferentiated principal estimate
is needed in the neighborhood of the parameter. -/
theorem flight_grazing_principal (F : EinsteinFlow c) (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) :
    ∃ d A δ cap : ℝ, F.TangentWindow d A ∧ δ ∈ Ioc 0 d ∧ δ < r ∧ 4*τ < F.time/δ ∧
      0 < cap ∧ ∀ {x : Realized c} {e : Canonical.Background x}
        {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
        (B : SeedBox e hχ b τ center),
      (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
      let z := fun β => energyData c (seedLabel c χ β)
      ∃ ρ > (0:ℝ), let K := cthickening ρ (closedBall center B.r)
      K ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧ F.KernelDomain z K δ τ ∧
      ∀ {H : Harmonics} {C : ℝ}
        (_V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
        {I : Band} (_hI : I.B ≤ 7*b/8)
        (E : StationaryEnergy c), e.lift = E.lift → e.radius ≤ E.radius →
      ∀ J : SeedPilotAnnulus B, ∃ L ≥ (2:ℝ), ∀ M ≥ L, ∀ η > (0:ℝ), ∃ ε > (0:ℝ),
      ∀ {θ : Param} {y p : Space3} {t κ : ℝ},
        θ ∈ closedBall center B.r → t ∈ Icc 0 J.T → ‖y‖ ∈ Icc J.lo J.hi → ‖p‖ ≤ 2 →
        0 < κ →
        let lam := ((B.A θ).ψ (t,‖y‖))^4
        0 < lam ∧ Real.sqrt lam ≤ L ∧ (Real.sqrt lam)⁻¹ ≤ L ∧
        ∀ {a : Param}, ‖a‖ = 1 → ∀ {O : Set Param} (Y : SolvedDirection F z O τ a), θ ∈ O →
        let d := fderiv ℝ (fun β => ScalarModel.Stations.coneFrequency (B.D β).g t y p) θ a
        |d| ≤ M ∧ SmoothEnergy (Y.value (θ,t)) ∧ xNorm 3 (Y.value (θ,t)) ≤ M ∧
        ∀ {v u : Amp}, SmoothEnergy v → normAmp v ≤ M*Real.sqrt κ →
          Amplitude (toAmp c u) → normAmp (toAmp c u) ≤ M/Real.sqrt κ →
          FlightGrazingPrincipal F B ρ ε θ t y p κ v u →
          ∃ ν : ℝ, |ν| ≤ M ∧ normAmp (gradientRate F (F.flow (z θ) t) (Y.value (θ,t)) v -
            flightGrazingFrozen c κ lam d ν u) ≤ η*Real.sqrt κ := by
  obtain ⟨r',hr',hVar⟩ := flight_grazing_variation F
  obtain ⟨d,A,δ,cap,W,hδ,hδr,hTime,hCap,hStrip⟩ :=
    flight_grazing_strip F hτ (lt_min hr hr')
  refine ⟨d,A,δ,cap,W,hδ,hδr.trans_le (min_le_left ..),hTime,hCap,?_⟩
  intro x e χ hχ b center B hSize z
  obtain ⟨ρ,hρ,hK,hConv,hSub,hKer,L₀,hL₀,hLine⟩ := hStrip B hSize
  let K := cthickening ρ (closedBall center B.r)
  refine ⟨ρ,hρ,hSub,hKer,?_⟩
  intro H C V I hI E hE hER J
  obtain ⟨L₁,hL₁,hSymbol⟩ := flight_grazing_annulus B hτ V hI E hE hER J hK hConv hSub
  let L := max L₀ L₁
  have hL : 2 ≤ L := hL₁.trans (le_max_right ..)
  refine ⟨L,hL,?_⟩
  intro M hM η hη
  obtain ⟨h₀,hh₀,hDer⟩ := hVar M (zero_le_two.trans (hL.trans hM)) η hη
  let h := min ρ h₀
  have hh : 0 < h := lt_min hρ hh₀
  refine ⟨h^2,sq_pos_of_pos hh,?_⟩
  intro θ y p t κ hθ ht hy hp hκ lam
  have ht' : |t| ≤ τ/2 := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans ((J.cap.trans_le (min_le_right ..)).le)
  have hhρ : h ∈ Ioc 0 ρ := ⟨hh,min_le_left ..⟩
  have h₁ : L₁ ≤ L := le_max_right ..
  have h₂ : L₀ ≤ M := (le_max_left ..).trans hM
  have h₃ : L₁ ≤ M := h₁.trans hM
  have hOne : ‖((1,0) : Param)‖ = 1 := by simp [Prod.norm_def]
  obtain ⟨hl,hl',hi,_⟩ := hSymbol ht hy hp hOne hh (hLine hθ hOne hhρ ht').1
  refine ⟨hl,hl'.trans h₁,hi.trans h₁,?_⟩
  intro a ha O Y hO q
  obtain ⟨hSeg,hY⟩ := hLine hθ ha hhρ ht'
  obtain ⟨v₁,v₂,hv₁,hPath⟩ := hY Y hO
  obtain ⟨_,_,_,hd,hbase,ν,hν,hq,hm⟩ := hSymbol ht hy hp ha hh hSeg
  have hStart := hPath 0 (left_mem_Icc.mpr hh.le)
  rw [hv₁] at hStart
  refine ⟨hd.trans h₃,hStart.2.2.1,hStart.2.2.2.1.trans h₂,?_⟩
  intro v u hv hv' hu hu' hP
  refine ⟨ν,hν.trans h₃,?_⟩
  let q₀ := ScalarModel.Stations.coneFrequency (B.D θ).g t y p
  let g := flightGrazingSymbol B θ t y p (θ+h • a)
  have hStep : θ+h • a ∈ closedBall θ ρ := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hh.le,ha,mul_one]
    exact hhρ.2
  have hP₀ := hP θ (mem_closedBall_self hρ.le)
  dsimp only at hP₀
  rw [hbase] at hP₀
  have hM' := mul_le_mul_of_nonneg_right h₃ (sq_nonneg h)
  have hM₀ : |g.2 - 0 - h*ν| ≤ M*h^2 := by rw [sub_zero]; exact hm.trans hM'
  have htay := hDer (h := h) ⟨hh,min_le_right ..⟩
    (y := fun s => F.flow (z (θ+s • a)) t) (a := v₁) (d := v₂)
    (fun s hs => by
      obtain ⟨hy',hs',ha',hA,hd',hD,hv',hw'⟩ := hPath s hs
      exact ⟨hy',hs'.trans (min_le_right ..),ha',hA.trans h₂,hd',hD.trans h₂,hv',hw'⟩)
    hκ (hl'.trans h₃) (hi.trans h₃) hv hv' hu hu'
    (q₁ := g.1) (q₀ := q₀) (q := q) (hq.trans hM') hM₀
  have hz : θ + (0:ℝ) • a = θ := by simp
  dsimp only at htay
  rw [hz,hv₁] at htay
  exact htay hP₀ (hP _ hStep)

end QG.Scalar.Fields
