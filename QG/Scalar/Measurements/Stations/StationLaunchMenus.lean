import QG.Scalar.Measurements.Stations.Pulses.StationLaunchArray
import QG.Scalar.Measurements.Stations.StationSelectedArrays

/-! The two probe families supply the physical array and all of its launch tests. -/

noncomputable section

open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Null Canonical.Stations
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {w : Field x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {p : Param} {S : History → Tangent}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

/-- A physical array together with the compact source and reader
support conclusions on the very same unselected rows. -/
structure StationLaunchMenus (w : Field x) (S : History → Tangent) (P : Prior e χ b modes)
    (f : P.box → Canonical.StationPlacement.Cell → Bool → ℝ → ℝ) (ρ D : ℝ) : Prop where
  menus : StationPhysicalMenus w S P f ρ D
  leaves : ∀ {N : ℕ} {k : Scale N} {M : StationOddMenu k P.disks} {d v E : ℝ}
    (A : StationPhysicalArray P f d v E M) {L C : ℝ} (T : PilotPlan w P N L C) (r i),
      rowLeaves A.slots T A.cell r i
  launches : ∀ {N : ℕ} {k : Scale N} {M : StationOddMenu k P.disks} {d v E : ℝ},
    0 < N → ∀ A : StationPhysicalArray P f d v E M, ∀ ξ > (0:ℝ),
      ∃ g : P.box → A.slots.layout.Ports → Bool → Amp, ∀ θ i s,
        StationLaunchOrigin (P.D θ.val) (A.cell i.1.1) (M.test i.2.2 (i.1.2,i.2.1)) N (g θ i s) ∧
        Fields.FlightZeroMean (g θ i s) ∧ StationLaunchGraph c ξ (g θ i s)
          ((P.right θ.val θ.property).f (A.slots.rowSample θ i s))

/-- Use the uniform tests on the normalized switch and pointwise tests on
each compact launch window. Both use the same optical Ward reading. -/
theorem StationPhysicalProbes.launchMenus
    {U : Geometry.Optical.Annulus e hχ τ} {hτ : 0 < τ}
    {A : StationOpticalPair B (2*b) ε cap O Q} {f₀ : StationCellBasis 55} {y : ℝ}
    {T : StationCellChoice (stationCellMatrix 9 U.Z.wave f₀)
      (stationCellDomain U.Y U.A U.R U.E U.H) c.G b p y B.r}
    {I : Band} {patch : StationCellPatch b y B.r I} {C : ℝ}
    {V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C}
    {V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C}
    (h : StationPhysicalProbes w S U hτ A T patch V V₁)
    (hCap : cap ≤ stationSphericalCap e hτ) (hMatch : U.Z.optical B I Q)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) :
    let P := B.prior hτ V I patch.top
    let f := fun (θ : P.box) cell s => T.placed f₀ s (stationCellCoord b θ.val cell)
    ∃ (l : ℝ) (hl : 0 < l) (r₀ : ℝ), r₀ ∈ Ico 0 b ∧ l < b-r₀ ∧
    ∃ R₀ ≥ (1:ℝ), ∃ (g : ℝ → ℝ) (χ₀ : QuotientPoint → ℝ),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo 0 l ∧ (∫ s in (0:ℝ)..l, g s) = 1 ∧
      StationWaveWindow 0 l (2*b) χ₀ ∧
      (∀ z : QuotientPoint, z.1 ∈ tsupport g → 0 ≤ z.2 → z.1+z.2 ≤ b →
        χ₀ =ᶠ[𝓝 z] (fun _ => 1)) ∧
    ∃ (u v : Param × QuotientPoint → ℝ)
      (W : P.box → Label → ModeIndex → QuotientPoint → ℝ)
      (L : ∀ θ : P.box, StationWaveProbes I (U.Z.conformal c.G b θ.val) b (-b) 0 l
        (fun s => u (θ.val,s)) (fun s => v (θ.val,s)) g),
      ContDiffOn ℝ ∞ u ((O ∩ B.V) ×ˢ stationOpticalSquare ε) ∧
      ContDiffOn ℝ ∞ v ((O ∩ B.V) ×ˢ stationOpticalSquare ε) ∧
      (∀ θ : P.box, let X := U.Z.conformal c.G b θ.val
        let u₀ := fun s => u (θ.val,s)
        let v₀ := fun s => v (θ.val,s)
        StationWaveChart U.Z (stationCellParam c.G b (θ.val,0,0)) I X b (-(2*b)) (-b) r₀ R₀ u₀ v₀ ∧
        StationWaveWard (2*b) (-b) u₀ v₀ (W θ) ∧
        StationOpticalWard e hχ θ.val (B.z θ.val) τ (2*b) (-b) (fun s => Q (θ.val,s)) u₀ v₀ (W θ) ∧
        (L θ).trace = stationWaveFace b X (W θ) ∧
        StationOddReading (V θ.val θ.property) I (L θ).trace ∧
        (∀ w m, m.type = .odd → ∀ s, ⇑((L θ).path w m s) =ᵐ[volume] fun r =>
          stationWaveLoad χ₀ (W θ w m) (s,r)) ∧
        StationOpticalFace (V θ.val θ.property) (fun s => Q (θ.val,s)) u₀ v₀ (W θ)) ∧
      ∀ {R M δ₀ : ℝ}, R₀ ≤ R → 0 ≤ M → 0 < δ₀ →
        (∀ θ : P.box, ∃ (Y : Tangent) (K : StationWaveColumns),
          StationWaveFrame b R Y ∧ StationWaveOffTime b l M δ₀ K ∧ (L θ).tests c Y hl K) →
        (∀ θ : P.box, StationLaunchTests c I (U.Z.conformal c.G b θ.val) b
          (fun a => u (θ.val,a)) (fun a => v (θ.val,a)) (W θ)) →
        StationLaunchMenus w S P f ρ D := by
  intro P f
  obtain ⟨hV,hV₁,_,probes⟩ := h
  obtain ⟨l,hl,r₀,hr,hlb,R₀,hR₀,g,χ₀,hg,hgc,hgs,hOne,hWindow,hCut,u,v,W,L,hu,hv,hRead,menus⟩ :=
    probes hρ hD
  refine ⟨l,hl,r₀,hr,hlb,R₀,hR₀,g,χ₀,hg,hgc,hgs,hOne,hWindow,hCut,u,v,W,L,hu,hv,hRead,?_⟩
  intro R M δ₀ hR hM hδ₀ hFrame hLaunch
  refine ⟨menus hR hM hδ₀ hFrame,?_,?_⟩
  · intro N k menu d v₀ E Y L₀ C₀ plan r i
    refine Y.leaves ?_ plan r i
    intro θ J hJ hMid s
    have hTile := (patch.pair T f₀ θ.property hJ hMid (B := 7*b/8+1)
      (lt_add_of_pos_right _ zero_lt_one)).1 s
    exact ⟨hTile.1,hTile.2.1⟩
  · refine A.launchArray hτ hCap V V₁ (fun θ hθ => (hV θ hθ).2.2.1)
      (fun θ hθ => (hV₁ θ hθ).1) T U.analytic patch hMatch (r := r₀) hR₀ ?_
    intro θ X
    obtain ⟨hChart,hWave,hWard,hTrace,hOdd,_⟩ := hRead θ
    rw [hTrace] at hOdd
    exact ⟨_,_,W θ,hChart,hWave,hWard,hOdd,hLaunch θ⟩

end QG.Scalar.Measurements.Stations
