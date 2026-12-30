import QG.Scalar.Measurements.Stations.Cells.StationCellPotentialPatch
import QG.Scalar.Measurements.Stations.Cells.StationCellTaylor
import QG.Scalar.Measurements.Stations.Cells.StationCellWavePull
import QG.Scalar.Measurements.Stations.Cells.StationCellSourcePath
import QG.Scalar.Measurements.Stations.Cells.StationTraceJets
import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent

/-! The lift and source for the advanced problem in physical coordinates. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1150000

def StationCellCore.physicalPotential (C : StationCellCore) (p : StationCellPoint)
    (a : ℝ) (z : ℝ × ℝ) : ℝ :=
  C.part false ((p.1.2,z.2),z.1) + a * C.part true ((p.1.2,z.2),z.1)

/-- Physical time is s, and the upper face is s = b-x. The same
compact lift gives the prescribed jets and a truncated source with
strong time derivatives in radial L² through order d-1. -/
structure StationCellWaveLift (b : ℝ) (Ω : Set (ℝ × ℝ)) (V : ℝ × ℝ → ℝ)
    (d : ℕ) (F : ℕ → ℝ → ℝ) (W : ℝ × ℝ → ℝ)
    (U : ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)) : Prop where
  smooth : ContDiff ℝ ∞ W
  compact : HasCompactSupport W
  support : tsupport W ⊆ Ω
  trace : ∀ j ≤ d, ∀ x, iteratedDeriv j (fun s => W (s,x)) (b-x) = F j x
  residual : ContDiff ℝ ∞ (stationWaveResidual V W) ∧
    tsupport (stationWaveResidual V W) ⊆ tsupport W
  vanishing : ∀ j < d, ∀ x,
    iteratedDeriv j (fun s => stationWaveResidual V W (s,x)) (b-x) = 0
  source : ∀ j < d, Continuous (U j) ∧ HasCompactSupport (U j) ∧ MemLp (U j) 2 volume ∧
    (∀ s, ⇑(U j s) =ᵐ[volume] fun x =>
      if s+x < b then iteratedDeriv j (fun t => stationWaveResidual V W (t,x)) s else 0) ∧
    (∀ s, (∀ x, (s,x) ∉ tsupport W) → U j s = 0) ∧
    (j+1 < d → ∀ s, HasDerivAt (U j) (U (j+1) s) s)

private theorem shear_jet (w : ℝ × ℝ → ℝ) (j : ℕ) (s x : ℝ) :
    iteratedDeriv j (fun t => (w ∘ stationCellShear) (t,x)) s =
      iteratedDeriv j (fun t => w (t,x)) (s+x) :=
  congrFun (iteratedDeriv_comp_add_const j (fun t => w (t,x)) x) s

variable {C : StationCellCore} {U : Set StationCellPoint} {G b y r : ℝ}
  {u θ : ℝ × ℝ} {I : Band}

/-- The neighborhood can be prescribed before the harmonic or the data.
In particular one can use a common open strip away from the equator and
axis whenever it contains the closed image of the affine layer. -/
theorem StationCellCore.Analytic.wave_lift (h : C.Analytic U)
    (hT : Set.MapsTo (stationCellParam G b) (stationCellRegion u y r) U)
    (hI : StationCellPatch b y r I) (hθ : θ ∈ Metric.closedBall u r) :
    let X := C.conformal G b θ
    let p := stationCellParam G b (θ,0,0)
    ∀ {Ω : Set (ℝ × ℝ)}, IsOpen Ω →
      (∀ x ∈ Icc (X I.A) (X I.B), (b-x,x) ∈ Ω) →
    ∀ {a : ℝ} {d : ℕ} {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ},
      StationCellFaceJets I X (C.potential p a) d f F →
      ∃ W J, StationCellWaveLift b Ω (C.physicalPotential p a) d F W J := by
  intro X p Ω ho hΩ a d f F hF
  obtain ⟨A,hA,hFace,hSmooth⟩ := h.conformal_open hT hI hθ
  obtain ⟨w,hw,hc,hs,ht⟩ := stationCellTaylor b d F isCompact_Icc
    (fun j hj => (hF.regular j hj).1)
    (fun j hj => (hF.regular j hj).2.trans Ioo_subset_Icc_self)
    (hA.inter (ho.preimage stationCellShear.symm.continuous))
    (fun x hx => ⟨hFace x hx,hΩ x hx⟩)
  let V := C.chartPotential p a
  let g := stationCellWaveOp V w
  have hV (z) (hz : z ∈ tsupport w) : ContDiffAt ℝ ∞ V z := hSmooth z (hs hz).1 a
  have hp : (fun i x => iteratedDeriv i (fun t => V (t,x)) b) = C.potential p a :=
    funext fun i => funext fun x => C.chartPotential_jet p a i x
  have hz : ∀ j < d, ∀ x, iteratedDeriv j (fun t => g (t,x)) b = 0 := by
    apply stationCellWaveJet hw hV ht
    rw [hp]
    exact hF.wave
  obtain ⟨hg,hsg⟩ := stationCellWaveOp_smooth hw hV
  have hcg : HasCompactSupport g := hc.of_isClosed_subset (isClosed_tsupport _) hsg
  obtain ⟨J,hJ⟩ := stationCellSourcePath hg hcg hz
  let W := w ∘ stationCellShear
  have hMap : ContDiff ℝ ∞ (⇑stationCellShear) :=
    (contDiff_fst.add contDiff_snd).prodMk contDiff_snd
  have hOp : stationWaveResidual (C.physicalPotential p a) W = g ∘ stationCellShear := by
    funext z
    obtain ⟨s,x⟩ := z
    have he : V (s+x,x) = C.physicalPotential p a (s,x) := by
      simp [V,chartPotential,physicalPotential]
    have hWave := stationCellWavePull V hw s x
    rw [he] at hWave
    exact hWave
  refine ⟨W,J,hw.comp hMap,hc.comp_homeomorph stationCellShear,?_,?_,?_,?_,?_⟩
  · change tsupport (w ∘ stationCellShear) ⊆ Ω
    rw [tsupport_comp_eq_preimage]
    intro z hzw
    have h' : stationCellShear.symm (stationCellShear z) ∈ Ω := (hs hzw).2
    exact (stationCellShear.symm_apply_apply z) ▸ h'
  · intro j hj x
    rw [shear_jet,sub_add_cancel,ht j hj]
  · rw [hOp]
    refine ⟨hg.comp hMap,?_⟩
    dsimp only [W]
    rw [tsupport_comp_eq_preimage,tsupport_comp_eq_preimage]
    exact preimage_mono hsg
  · intro j hj x
    rw [hOp,shear_jet,sub_add_cancel,hz j hj]
  · intro j hj
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hJ j hj
    refine ⟨h₁,h₂,h₃,?_,?_,h₆⟩
    · intro s
      rw [hOp]
      simp_rw [shear_jet]
      exact h₄ s
    · intro s hOff
      apply h₅ s
      intro x hx
      apply hOff x
      dsimp only [W]
      rw [tsupport_comp_eq_preimage]
      exact hsg hx

end QG.Scalar.Measurements.Stations
