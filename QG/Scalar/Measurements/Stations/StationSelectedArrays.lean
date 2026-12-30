import QG.Scalar.Geometry.Optical.Selection
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthReturn
import QG.Scalar.Measurements.Stations.StationSeedCells
import QG.Scalar.Measurements.Stations.Variation.StationVaryPhysical

/-! Optical selection, both signed inverse families and the physical array on one prior. -/

noncomputable section

open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations Canonical.Null
open Barriers (modes)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {χ : Test} {hχ : Completion χ} {τ b : ℝ}

/-- Witnesses on the full slot array, before choosing a pilot or dilation.
Both angular exclusions use the same aperture. The two dated bounds
allow a separate stop on each real axis. -/
def StationPhysicalMenus (w : Field x) (S : History → Tangent) (P : Prior e χ b modes)
    (f : P.box → Canonical.StationPlacement.Cell → Bool → ℝ → ℝ) (ρ D : ℝ) : Prop :=
  ∃ m > (0:ℝ), ∃ v ∈ Ioo (0:ℝ) m, ∃ j : ℕ, ∃ Z₀ : ∀ i, StationAngularCutoff (P.disks i) j,
  ∃ a ∈ Ioo (0:ℝ) D, ∃ d > (0:ℝ), ∃ E > (0:ℝ), ∃ K > (0:ℝ), ∃ H : ℕ → ℝ,
    (∀ q, 0 ≤ H q) ∧ ∃ ζ η : ℕ → ℝ, (∀ N, 0 < ζ N ∧ 0 < η N) ∧
    rapid atTop (fun N : ℕ => (N:ℝ)) ζ ∧ rapid atTop (fun N : ℕ => (N:ℝ)) η ∧
    ∃ G > (0:ℝ), ∃ R > (0:ℝ), ∃ a₀ ≥ (0:ℝ), ∃ d₀ > (0:ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ k : Scale N, (k.rows:ℝ) ≤ ρ*N → (k.cols:ℝ)*k.s ≤ d*(N:ℝ)^2 →
    ∃ (M : StationAngularMenu Z₀ a a a a K H (ζ N) k)
      (A : StationPhysicalArray P f m v E M.menu),
      let Y := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.slots.rowSample θ i s)
      let X := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.slots.sample θ i s)
      StationVaryArray S P N R Y ∧ StationVaryArray S P N R X ∧
      (∀ θ, stationBoundedAxesOn N b G (Y θ) ∧ ScalarModel.Stations.boundedAxes k b G (X θ)) ∧
      (∀ θ, let J := P.right θ.val θ.property
        ∀ q : Finset ℕ, (∀ i : ℕ, a/2*N ≤ (i:ℝ) → (i:ℝ) ≤ D*N → i ∈ q) →
          (stationDegreeList J P.layer q (η N) (Y θ) ∧ stationDegreeList J P.layer q (η N) (X θ)) ∧
          ∀ Z : StationAzimuthBasis modes,
            stationAzimuthList J P.layer Z q (fun i => stationAzimuthWindow N a i.2.1) (η N) (Y θ) ∧
            stationAzimuthList J P.layer Z q (fun i => stationAzimuthWindow N a i.2.1) (η N) (X θ)) ∧
      ∀ {L C : ℝ} (T : PilotPlan w P N L C), T.finish ≤ b/24 →
        StationReservedGeometry T A.cell a₀ d₀ (b/24)

/-- The two installed inverses, paths, and menus attached to a single
choice of cells. The probe identities specify the physical frame tests. -/
def StationPhysicalProbes (w : Field x) (S : History → Tangent)
    (U : Geometry.Optical.Annulus e hχ τ) (hτ : 0 < τ) {p : Param}
    {B : SeedBox e hχ b τ p} {ε cap : ℝ} {O : Set Param}
    {Q : Param × QuotientPoint → QuotientPoint} (A : StationOpticalPair B (2*b) ε cap O Q)
    {f₀ : StationCellBasis 55} {y : ℝ}
    (T : StationCellChoice (stationCellMatrix 9 U.Z.wave f₀)
      (stationCellDomain U.Y U.A U.R U.E U.H) c.G b p y B.r)
    {I : Band} (patch : StationCellPatch b y B.r I) {C : ℝ}
    (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
    (V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C) : Prop :=
    (∀ θ hθ, (V θ hθ).read = (A.small.family θ hθ).read modes ∧
      (∀ i : StationCompactSource (B.D θ),
        (V θ hθ).f ((V θ hθ).read i.val) =ᵐ[volume] (A.small.family θ hθ).incident i) ∧
      StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)) ∧ stationOddSpherical (V θ hθ) I) ∧
    (∀ θ hθ, StationWaveReading (V₁ θ hθ) (stationProbeFace (A.large.D θ)) ∧
      ∀ I' : Band, I'.B ≤ (A.large.D θ).B → stationOddSpherical (V₁ θ hθ) I') ∧
    let P := B.prior hτ V I patch.top
    let f := fun (θ : P.box) cell s => T.placed f₀ s (stationCellCoord b θ.val cell)
    (∃ K ≥ 1, StationAngularTransport S P K) ∧
    ∀ {ρ D : ℝ}, 0 < ρ → 0 < D →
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
        StationPhysicalMenus w S P f ρ D

/-- A prescribed choice of both cones, probes and array estimates, with
the compact comparisons and frame tests left at their points of use. -/
def StationChosenArrays (w : Field x) (U : Geometry.Optical.Annulus e hχ τ)
    {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) (δ : ℝ) : Prop :=
    let cap := min (min (min δ (min e.small (e.time/τ))) (stationVaryCap hF hS hτ))
      (stationSphericalCap e hτ)
    ∃ f₀ : StationCellBasis 55, ∃ y ∈ U.Y, ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ (ε : ℝ) (O : Set Param) (Q : Param × QuotientPoint → QuotientPoint),
      StationOpticalDomain e χ τ ε O Q ∧
      ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p : Param := (Real.pi*c.G*η^2,a)
      ∃ B : SeedBox e hχ b τ p, B.r = r ∧
      ∃ (A : StationOpticalPair B (2*b) ε cap O Q)
        (T : StationCellChoice (stationCellMatrix 9 U.Z.wave f₀)
          (stationCellDomain U.Y U.A U.R U.E U.H) c.G b p y B.r)
        (I : Band) (patch : StationCellPatch b y B.r I),
        U.Z.optical B I Q ∧
        ∀ C ≥ max B.C A.large.C, (∀ θ hθ, (A.small.family θ hθ).comparison C) →
        (∀ θ hθ, (A.outer.family θ hθ).comparison C) →
        (∃ d : Diamond e b 0, HEq d (B.D (0,a)) ∧ Nonempty (Inverse modes d false C)) ∧
        ∃ (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
          (V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C),
          StationPhysicalProbes w S U hτ A T patch V V₁

/-- Date the raw and selected lists and reserve the cells of a supplied physical array. -/
theorem StationOpticalPair.physicalMenus {w : Field x} {U : Geometry.Optical.Annulus e hχ τ}
    {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius) (hτ : 0 < τ)
    {p : Param} {B : SeedBox e hχ b τ p} {ε cap : ℝ} {O : Set Param}
    {Q : Param × QuotientPoint → QuotientPoint} (A : StationOpticalPair B (2*b) ε cap O Q)
    (hCap : cap ≤ stationVaryCap hF hS hτ)
    {f₀ : StationCellBasis 55} {y : ℝ}
    (T : StationCellChoice (stationCellMatrix 9 U.Z.wave f₀)
      (stationCellDomain U.Y U.A U.R U.E U.H) c.G b p y B.r)
    {I : Band} (patch : StationCellPatch b y B.r I) {C : ℝ}
    (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
    {R₀ r₀ : ℝ} (hR₀ : 1 ≤ R₀) {u v : Param × QuotientPoint → ℝ}
    (hu : ContDiffOn ℝ ∞ u ((O ∩ B.V) ×ˢ stationOpticalSquare ε))
    (hv : ContDiffOn ℝ ∞ v ((O ∩ B.V) ×ˢ stationOpticalSquare ε))
    {ρ D : ℝ} :
    let P := B.prior hτ V I patch.top
    let f := fun (θ : P.box) cell s => T.placed f₀ s (stationCellCoord b θ.val cell)
    ∀ W : P.box → Label → ModeIndex → QuotientPoint → ℝ,
    (∀ θ : P.box, let X := U.Z.conformal c.G b θ.val
      let u₀ := fun s => u (θ.val,s)
      let v₀ := fun s => v (θ.val,s)
      StationWaveChart U.Z (stationCellParam c.G b (θ.val,0,0)) I X b (-(2*b)) (-b) r₀ R₀ u₀ v₀ ∧
      StationWaveWard (2*b) (-b) u₀ v₀ (W θ) ∧
      StationOpticalWard e hχ θ.val (B.z θ.val) τ (2*b) (-b) (fun s => Q (θ.val,s)) u₀ v₀ (W θ) ∧
      StationOddReading (V θ.val θ.property) I (stationWaveFace b X (W θ)) ∧
      StationOpticalFace (V θ.val θ.property) (fun s => Q (θ.val,s)) u₀ v₀ (W θ)) →
    (∃ m > (0:ℝ), ∃ v ∈ Ioo (0:ℝ) m, ∃ j : ℕ, ∃ Z₀ : ∀ i, StationAngularCutoff (P.disks i) j,
     ∃ a ∈ Ioo (0:ℝ) D, ∃ d > (0:ℝ), ∃ E > (0:ℝ), ∃ K > (0:ℝ), ∃ H : ℕ → ℝ,
       (∀ q, 0 ≤ H q) ∧ ∃ ζ η : ℕ → ℝ, (∀ N, 0 < ζ N ∧ 0 < η N) ∧
       rapid atTop (fun N : ℕ => (N:ℝ)) ζ ∧ rapid atTop (fun N : ℕ => (N:ℝ)) η ∧
       ∃ G > (0:ℝ),
       ∀ᶠ N : ℕ in atTop, ∀ k : Scale N, (k.rows:ℝ) ≤ ρ*N → (k.cols:ℝ)*k.s ≤ d*(N:ℝ)^2 →
       ∃ (M : StationAngularMenu Z₀ a a a a K H (ζ N) k)
         (A : StationPhysicalArray P f m v E M.menu),
         let Y := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.slots.rowSample θ i s)
         let X := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.slots.sample θ i s)
         (∀ θ, stationBoundedAxesOn N b G (Y θ) ∧ ScalarModel.Stations.boundedAxes k b G (X θ)) ∧
         (∀ θ, let J := P.right θ.val θ.property
           ∀ q : Finset ℕ, (∀ i : ℕ, a/2*N ≤ (i:ℝ) → (i:ℝ) ≤ D*N → i ∈ q) →
             (stationDegreeList J P.layer q (η N) (Y θ) ∧ stationDegreeList J P.layer q (η N) (X θ)) ∧
             ∀ Z : StationAzimuthBasis modes,
               stationAzimuthList J P.layer Z q (fun i => stationAzimuthWindow N a i.2.1) (η N) (Y θ) ∧
               stationAzimuthList J P.layer Z q (fun i => stationAzimuthWindow N a i.2.1) (η N) (X θ))) →
    StationPhysicalMenus w S P f ρ D := by
  intro P f W hRead hMenus
  obtain ⟨m,hm,v₀,hv₀,j,Z₀,α,hα,d,hd,E,hE,K,hK,H,hH,ζ,ξ,hPos,hζ,hξ,G,hG,hN⟩ := hMenus
  obtain ⟨K₁,hK₁,hDates⟩ := A.small.dated hF hS hτ hCap V I patch.top
  obtain ⟨K₀,hK₀,hDated⟩ := A.datedArrays F.base hLift hRadius hτ
    V patch T U.analytic hR₀ hu hv (r := r₀) W hRead
    hK₁ hDates Z₀ hv₀.1 hα.1 hd.le hK.le hG.le H
  obtain ⟨a₀,ha₀,d₁,hd₁,hRes⟩ := B.station_reserved_geometry (w := w) F.base hLift hRadius
    hτ A.time V I patch.top hv₀.1.le hm
  refine ⟨m,hm,v₀,hv₀,j,Z₀,α,hα,d,hd,E,hE,K,hK,H,hH,ζ,ξ,hPos,hζ,hξ,G,hG,K₀,hK₀,a₀,ha₀,d₁,hd₁,?_⟩
  filter_upwards [hN] with N hn
  intro k hk hs
  obtain ⟨menu,Y,hAxes,hLists⟩ := hn k hk hs
  obtain ⟨hRaw,hSelected⟩ := hDated menu hs Y hAxes
  refine ⟨menu,Y,hRaw,hSelected,hAxes,hLists,?_⟩
  intro L₁ C₁ T₁ hFinish
  refine hRes T₁ Y.cell hFinish Y.inside (fun i j hij => (Y.ordered i j hij).le)
    (fun i => (Y.width i).le) ?_
  intro i j hij
  rw [Y.center i,Y.center j]
  have hstep : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_iff.mpr hij
  have hb₀ := B.spans.1
  linarith only [mul_le_mul_of_nonneg_right hstep (show 0 ≤ m*(b/N) by positivity)]

/-- The annulus selects the chart, basis and both probe families before the two
compact-source comparisons. After those comparisons the true optical probes, including
their paths, determine the frame tests. -/
theorem stationSelectedArrays (w : Field x) (U : Geometry.Optical.Annulus e hχ τ)
    {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen F e M) (hτ : 0 < τ) {δ : ℝ} (hδ : 0 < δ) :
    StationChosenArrays w U hF hS hτ δ := by
  unfold StationChosenArrays
  intro cap
  have hcap : 0 < cap :=
    lt_min (lt_min (lt_min hδ (lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hτ)))
      (stationVaryCap_pos hF hS hτ)) (stationSphericalCap_pos e hτ)
  obtain ⟨f₀,y,hy,hSelect⟩ := U.select F hFlow hLift hF.size hRadius hF.time hGreen hτ hcap
  refine ⟨f₀,y,hy,?_⟩
  filter_upwards [hSelect] with a ha
  obtain ⟨ε,O,Q,hQ,hb⟩ := ha
  refine ⟨ε,O,Q,hQ,hb.mono ?_⟩
  intro b hη
  filter_upwards [hη] with η hr
  filter_upwards [hr] with r h
  intro p
  obtain ⟨B,hB,⟨A⟩,⟨T⟩,I,patch,hMatch⟩ := h
  refine ⟨B,hB,A,T,I,patch,hMatch,?_⟩
  intro C hC hSmall hOuter
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hC
  obtain ⟨d₀,hEq,hVac⟩ := A.vacuum
  obtain ⟨V,hV⟩ := A.small.install h₀ hSmall
  obtain ⟨V₁,hV₁⟩ := A.outer.install h₁ hOuter
  refine ⟨⟨d₀,hEq,hVac C h₀⟩,V,V₁,?_⟩
  unfold StationPhysicalProbes
  refine ⟨?_,?_,?_⟩
  · exact fun θ hθ => ⟨(hV θ hθ).1,(hV θ hθ).2.1,(hV θ hθ).2.2.2,
      A.small.spherical hτ (min_le_right ..) θ hθ _ (hV θ hθ).2.2.2 I
        (patch.top.trans (B.rim_lower (B.covers hθ)).le)⟩
  · exact fun θ hθ => ⟨(hV₁ θ hθ).2.2.2,
      A.outer.spherical hτ (min_le_right ..) θ hθ _ (hV₁ θ hθ).2.2.2⟩
  intro P f
  refine ⟨A.small.angularTransport hF hS hτ
    ((min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..))) V I patch.top,?_⟩
  intro ρ D hρ hD
  obtain ⟨l,hl,r₀,hr₀,hlb,R₀,hR₀,g,χ₀,hg,hgc,hgs,hOne,hWindow,hCut,u,v,W,L,hu,hv,hRead,hGraph⟩ :=
    A.graphs hτ V V₁ (fun θ hθ => (hV θ hθ).2.2.2)
      (fun θ hθ => (hV₁ θ hθ).2.2.2) patch T U.analytic hMatch hρ hD
  refine ⟨l,hl,r₀,hr₀,hlb,R₀,hR₀,g,χ₀,hg,hgc,hgs,hOne,hWindow,hCut,u,v,W,L,hu,hv,hRead,?_⟩
  intro R M δ₀ hR hM hδ₀ hFrame
  refine A.physicalMenus hF hS hLift hRadius hτ
    ((min_le_left ..).trans (min_le_right ..)) T patch V (r₀ := r₀) hR₀ hu hv W ?_ ?_
  · intro θ
    refine ⟨(hRead θ).1,(hRead θ).2.1,(hRead θ).2.2.1,?_,(hRead θ).2.2.2.2.2.2⟩
    rw [← (hRead θ).2.2.2.1]
    exact (hRead θ).2.2.2.2.1
  · obtain ⟨m,hm,v₀,hv₀,j,Z₀,α,hα,d,hd,E,hE,K,hK,H,hH,ζ,ξ,hPos,hζ,hξ,G,hG,hN⟩ :=
      hGraph hR hM hδ₀
    refine ⟨m,hm,v₀,hv₀,j,Z₀,α,hα,d,hd,E,hE,K,hK,H,hH,ζ,ξ,hPos,hζ,hξ,G,hG,?_⟩
    filter_upwards [hN] with N hn
    intro k hk hs
    obtain ⟨menu,Y,hY⟩ := hn k hk hs
    have hAxes (θ : P.box) :
        stationBoundedAxesOn N b G (fun i s => (V θ.val θ.property).f (Y.slots.rowSample θ i s)) ∧
        ScalarModel.Stations.boundedAxes k b G (fun i s => (V θ.val θ.property).f (Y.slots.sample θ i s)) := by
      obtain ⟨X,J,hX,hOff,hTests⟩ := hFrame θ
      exact (hY θ).2 X J hX hOff hTests
    exact ⟨menu,Y,hAxes,fun θ => (hY θ).1⟩

end QG.Scalar.Measurements.Stations
