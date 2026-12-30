import QG.Scalar.Measurements.Stations.Waves.StationWaveCorrections

/-! One equatorial frame for both readings, the normalized switch and the launch windows. -/

noncomputable section

open Set Metric MeasureTheory

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Canonical.Stations Fields QG.Scalar.Geometry
open Geometry.Dirichlet (StationaryEnergy)
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

attribute [local instance] flightFrameTopology

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {w : Field x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {p : Param} {S : History → Tangent}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

/-- Choose the leading normalization before testing the compact windows.
The uniform price of the additional factors is needed only on the switch. -/
theorem StationPhysicalProbes.correctedMenus
    {U : Optical.Annulus e hχ τ} {hτ : 0 < τ}
    {A : StationOpticalPair B (2*b) ε cap O Q} {f₀ : StationCellBasis 55} {y : ℝ}
    {T : StationCellChoice (stationCellMatrix 9 U.Z.wave f₀)
      (stationCellDomain U.Y U.A U.R U.E U.H) c.G b p y B.r}
    {I : Band} {patch : StationCellPatch b y B.r I} {C : ℝ}
    {V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C}
    {V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C}
    (h : StationPhysicalProbes w S U hτ A T patch V V₁)
    (hCap : cap ≤ stationSphericalCap e hτ) (hMatch : U.Z.optical B I Q)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (propagate : StationWindowPropagation B Q)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) :
    let P := B.prior hτ V I patch.top
    let f := fun (θ : P.box) cell s => T.placed f₀ s (stationCellCoord b θ.val cell)
    StationLaunchMenus w S P f ρ D := by
  intro P f
  obtain ⟨l,hl,r₀,hr,hlb,R₀,_,g,χ₀,hg,hgc,hgs,hOne,hWindow,hCut,u,v,W,L,_,_,hRead,install⟩ :=
    h.launchMenus hCap hMatch hρ hD
  obtain ⟨R,hR,hR₁,K,hK,slices⟩ := flight_frame_physical B hτ E hLift hRadius 0 0 R₀
  choose U₀ hU₀ frames using fun θ : P.box => slices θ.val θ.property
  have leading (θ : P.box) : ∃ Y : Tangent, StationWaveFrame b R Y ∧
      ∀ {f : Amp} (hf : Amplitude f), ∃ h : Amplitude (Y.direct f),
        amplitudePoint h = NormedSpace.exp (U₀ θ) (amplitudePoint hf) := by
    obtain ⟨Y,hY,_,hAct⟩ := frames θ [] le_rfl (by simp)
    exact ⟨Y,hY,fun hf => (hAct hf).1⟩
  choose Y hY hLead using leading
  obtain ⟨uniform,localWindows⟩ := propagate K hK U₀ hU₀ W
    (fun θ => ⟨_,_,(hRead θ).2.1,(hRead θ).2.2.1⟩)
  have hOrder : l < b := hlb.trans_le (sub_le_self _ hr.1)
  obtain ⟨n,H,M,hM,δ,hδ,hSwitch⟩ :=
    uniform hl hOrder hWindow hg hgc hgs hOne hCut
  have hCost : R₀ ≤ R * Real.exp (n*|H|) :=
    hR.trans (le_mul_of_one_le_right (zero_le_one.trans hR₁) (Real.one_le_exp_iff.mpr (by positivity)))
  have outer (θ : P.box) : θ.val ∈ closedBall p A.large.r := by rw [A.same]; exact θ.property
  refine install hCost hM hδ ?_ ?_
  · intro θ
    obtain ⟨_,_,hWard,_,_,hPath,_⟩ := hRead θ
    exact (hSwitch θ).columns (A := A) θ.property (V θ.val θ.property) (V₁ θ.val (outer θ))
      (h.1 _ _).2.2.1 (h.2.1 _ _).1 hWard hOrder hWindow (L θ) hPath hR₁ hM (hY θ) (hLead θ)
  · intro θ l' hl' hd' χ' g' P' hχ' _ hPath
    obtain ⟨n',H',M',hM',δ',hδ',hLocal⟩ := localWindows θ hl' hd' hχ'
    refine ⟨R * Real.exp (n'*|H'|),mul_pos (zero_lt_one.trans_le hR₁) (Real.exp_pos _),
      M',hM',δ',hδ',?_⟩
    exact hLocal.columns (A := A) θ.property (V θ.val θ.property) (V₁ θ.val (outer θ))
      (h.1 _ _).2.2.1 (h.2.1 _ _).1 (hRead θ).2.2.1 hd' hχ' P' hPath hR₁ hM' (hY θ) (hLead θ)

end QG.Scalar.Measurements.Stations
