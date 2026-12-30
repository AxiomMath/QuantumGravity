import QG.Scalar.Measurements.Stations.Variation.StationVaryArray
import QG.Scalar.Measurements.Stations.Variation.StationMomentumMoving
import QG.Scalar.Measurements.Stations.Variation.StationMomentumRead
import QG.Scalar.Measurements.Stations.Variation.StationVaryOptical

/-! Dated displacement on both lists of the same physical station array. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b d τ ε cap C : ℝ} {p : Param}
  {O : Set Param} {F : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

/-- The master difference, change of physical probe and relative signed
transport share one spatial ball. A single constant applies to both lists
at all scales, including separate stopping dates for each axis. -/
theorem StationOpticalPair.datedArrays (A : StationOpticalPair B d ε cap O F)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hτ : 0 < τ) (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
    {I : Band} {y : ℝ} (patch : StationCellPatch b y B.r I)
    {Z : StationCellCore} {U : Set StationCellPoint} {f₀ : StationCellBasis 55}
    (T : StationCellChoice (stationCellMatrix 9 Z.wave f₀) U c.G b p y B.r)
    (hZ : Z.Analytic U) {R : ℝ} (hR : 1 ≤ R) {u v : Param × QuotientPoint → ℝ}
    (hu : ContDiffOn ℝ ∞ u ((O ∩ B.V) ×ˢ stationOpticalSquare ε))
    (hv : ContDiffOn ℝ ∞ v ((O ∩ B.V) ×ˢ stationOpticalSquare ε)) :
    let P := B.prior hτ V I patch.top
    let f := fun (θ : P.box) cell s => T.placed f₀ s (stationCellCoord b θ.val cell)
    ∀ {r : ℝ} (W : P.box → Label → ModeIndex → QuotientPoint → ℝ),
      (∀ θ : P.box, let X := Z.conformal c.G b θ.val
        let u₀ := fun s => u (θ.val,s)
        let v₀ := fun s => v (θ.val,s)
        StationWaveChart Z (stationCellParam c.G b (θ.val,0,0)) I X b (-d) (-b) r R u₀ v₀ ∧
        StationWaveWard d (-b) u₀ v₀ (W θ) ∧
        StationOpticalWard e hχ θ.val (B.z θ.val) τ d (-b) (fun a => F (θ.val,a)) u₀ v₀ (W θ) ∧
        StationOddReading (V θ.val θ.property) I (stationWaveFace b X (W θ)) ∧
        StationOpticalFace (V θ.val θ.property) (fun a => F (θ.val,a)) u₀ v₀ (W θ)) →
      ∀ {S : History → Tangent} {D : ℝ}, 0 < D → StationVaryDated S P D →
      ∀ {j : ℕ} (Z₀ : ∀ i, StationAngularCutoff (P.disks i) j) {w a δ K G : ℝ},
        0 < w → 0 < a → 0 ≤ δ → 0 ≤ K → 0 ≤ G → ∀ H : ℕ → ℝ, ∃ L > (0:ℝ),
        ∀ {N : ℕ} {k : Scale N} {η : ℝ} (M : StationAngularMenu Z₀ a a a a K H η k),
          (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
          ∀ {m E₀ : ℝ} (Y : StationPhysicalArray P f m w E₀ M.menu),
            let X := fun (θ : P.box) i s => (V θ.val θ.property).f (Y.slots.rowSample θ i s)
            let X' := fun (θ : P.box) i s => (V θ.val θ.property).f (Y.slots.sample θ i s)
            (∀ θ, stationBoundedAxesOn N b G (X θ) ∧ ScalarModel.Stations.boundedAxes k b G (X' θ)) →
            StationVaryArray S P N L X ∧ StationVaryArray S P N L X' := by
  intro P f r W hW S D hD hDate j Z₀ w a δ K G hw ha hδ hK hG H
  have hε : b < ε := by linarith only [B.spans.1,A.lengths.1,A.lengths.2]
  obtain ⟨L,hL,hLists⟩ := A.variation hτ V patch T hZ hR hu hv (r := r) W
    (fun θ => ⟨(hW θ).1,(hW θ).2.1,(hW θ).2.2.2.1⟩) Z₀ hw ha hδ hK H
  have hRead (θ : P.box) (w : Label) (m : ModeIndex) (hm : m.type = .odd) :
      ∀ s ∈ Ioo 0 b, W θ w m (0,s) =
        (2*c.gamma / Real.sqrt (c.gamma*c.hbar)) * stationMomentumValue modes m
          (stationChangeScale e (B.z θ.val)) (stationMomentumRate E (B.z θ.val) w) s := by
    have hSlice := A.patch.slice θ.val (A.covers θ.property)
    rw [← B.label θ.val (B.covers θ.property)] at hSlice
    obtain ⟨X⟩ := hSlice
    exact (hW θ).2.2.1.momentumRead X E hLift hRadius A.lengths.1 hε w m hm
  obtain ⟨M₂,hM₂,hMoving⟩ := A.moving E hLift hRadius u v W
    (fun θ => ⟨(hW θ).2.1,(hW θ).2.2.1⟩) hRead L hL
  obtain ⟨T₀,hT₀,hBound⟩ := A.joined E hLift hRadius hτ V I patch.top hR u v S W
    (fun θ => ⟨(hW θ).1.control,(hW θ).2.1,(hW θ).2.2.2.2⟩)
    hD hDate hG hL hM₂ hMoving
  refine ⟨T₀,hT₀,?_⟩
  intro N k η M hScale m E₀ Y X X' hX
  obtain ⟨hRaw,hSelected⟩ := hLists M hScale Y
  exact ⟨hBound M.grid.scale hRaw (fun θ => (hX θ).1),
    hBound M.grid.scale hSelected (fun θ => (hX θ).2)⟩

end QG.Scalar.Measurements.Stations
