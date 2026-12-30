import QG.Scalar.Measurements.Stations.Variation.StationVaryList
import QG.Scalar.Measurements.Stations.Optics.StationOpticalGraph

/-! The parameter estimates at the two actual lists of an optical installation. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b d τ ε cap C : ℝ} {p : Param}
  {O : Set Param} {F : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

/-- The same geometric probes that give the momentum graphs identify
both ordinary amplitudes. The comparison constant precedes N and
the choice of layout. -/
theorem StationOpticalPair.variation (A : StationOpticalPair B d ε cap O F)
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
        StationOddReading (V θ.val θ.property) I (stationWaveFace b X (W θ))) →
      ∀ {j : ℕ} (Z₀ : ∀ i, StationAngularCutoff (P.disks i) j) {w a δ K : ℝ},
        0 < w → 0 < a → 0 ≤ δ → 0 ≤ K → ∀ H : ℕ → ℝ, ∃ L > (0:ℝ),
        ∀ {N : ℕ} {k : Scale N} {η : ℝ} (M : StationAngularMenu Z₀ a a a a K H η k),
          (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
          ∀ {m E : ℝ} (S : StationPhysicalArray P f m w E M.menu),
            StationVaryList c b W N L
              (fun θ i s => (V θ.val θ.property).f (S.slots.rowSample θ i s)) ∧
            StationVaryList c b W N L
              (fun θ i s => (V θ.val θ.property).f (S.slots.sample θ i s)) := by
  intro P f r W hW j Z₀ w a δ K hw ha hδ hK H
  have ho : IsOpen ((O ∩ B.V) ×ˢ stationOpticalSquare ε) :=
    (A.patch.opened.inter B.opened).prod (isOpen_Ioo.prod isOpen_Ioo)
  have hUV (θ) (hθ : θ ∈ closedBall p B.r) (q : QuotientPoint) (hs : 0 ≤ q.1)
      (hSum : q.1+q.2 ≤ b) (hx : 0 ≤ q.2) :
      ContDiffAt ℝ 1 u (θ,q) ∧ ContDiffAt ℝ 1 v (θ,q) := by
    have hWide : b < ε := by linarith only [A.lengths.1,A.lengths.2,patch.positive]
    have hIn : (θ,q) ∈ (O ∩ B.V) ×ˢ stationOpticalSquare ε :=
      ⟨⟨A.covers hθ,B.covers hθ⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    exact ⟨(hu.contDiffAt (ho.mem_nhds hIn)).of_le (by simp),
      (hv.contDiffAt (ho.mem_nhds hIn)).of_le (by simp)⟩
  obtain ⟨L,hL,hRows⟩ := B.vary_rows hτ V patch T hZ hw hR hUV (l := -d) (t := -b) (r := r)
    W (fun θ => ⟨(hW θ).1,(hW θ).2.1.restrict A.lengths.1.le le_rfl,(hW θ).2.2⟩)
    Z₀ ha hδ hK H
  refine ⟨L,hL,?_⟩
  intro N k η M hk m E S
  have hRaw := hRows M hk S
  exact ⟨hRaw,StationVaryList.selected S.slots hRaw⟩

end QG.Scalar.Measurements.Stations
