import QG.Scalar.Measurements.Stations.Optics.StationOpticalData
import QG.Scalar.Measurements.Stations.Optics.StationOpticalBox
import QG.Scalar.Measurements.Stations.Optics.StationOpticalControl
import QG.Scalar.Measurements.Stations.Optics.StationOpticalWaves

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {p : Param}
    {O : Set Param} {F : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ p}

/-- The optical Ward family with all time tests and the outer reading,
built on the same large seed and expressed in the inner seed labels. -/
theorem StationOpticalPair.outerFamily (A : StationOpticalPair B (2*b) ε cap O F)
    (n : ℕ) :
    ∃ R ≥ (1:ℝ), ∀ θ ∈ closedBall p B.r,
    ∃ (u v : QuotientPoint → ℝ) (W : Label → ModeIndex → QuotientPoint → ℝ),
      StationWaveWard (2*b) (-b) u v W ∧
      StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => F (θ,s)) u v W ∧
      StationWaveControl (2*b) 0 R 0 u v ∧
      (∀ {C : ℝ} (V : Canonical.Null.Inverse Barriers.modes (A.large.D θ) true C),
        StationWaveReading V (stationProbeFace (A.large.D θ)) →
        ∃ X, StationWaveCone 0 (2*b) (A.large.D θ).B X u v ∧
          StationWaveReading V (stationWaveFace (2*b) X W) ∧
          ∀ s ∈ Icc 0 (2*b), X ((A.large.D θ).affine
            (stationOpticalRadius e (A.large.z θ) (fun a => F (θ,a)) (2*b-s,s))) = s) ∧
      ∀ r ≥ (0:ℝ), ∀ t ≥ (0:ℝ), t+r ≤ 2*b →
        r ≤ R ∧ ContDiffAt ℝ ∞ (fun s => u (s,r)) t ∧ ContDiffAt ℝ ∞ (fun s => v (s,r)) t ∧
        R⁻¹ ≤ 1+r^2*u (t,r) ∧ 1+r^2*u (t,r) ≤ R ∧
        ∀ i ≤ n, |iteratedDeriv i (fun s => u (s,r)) t| ≤ R ∧
          |iteratedDeriv i (fun s => v (s,r)) t| ≤ R := by
  obtain ⟨u, v, hu, hv, hPositive, hEquation⟩ := A.patch.coefficients A.large
  have hb : 0 < b := B.spans.1
  have hd : 0 < 2*b := by positivity
  have hWidth : 2*(2*b) < ε := A.lengths.2
  have hSquareOpen : IsOpen (stationOpticalSquare ε) := isOpen_Ioo.prod isOpen_Ioo
  have hOpen : IsOpen ((O ∩ A.large.V) ×ˢ stationOpticalSquare ε) :=
    (A.patch.opened.inter A.large.opened).prod hSquareOpen
  have hCover (θ : Param) (hθ : θ ∈ closedBall p B.r) : θ ∈ O ∩ A.large.V :=
    ⟨A.covers hθ, A.large.covers (by rwa [A.same])⟩
  have hCone (θ : Param) (hθ : θ ∈ closedBall p B.r) (q : QuotientPoint)
      (hDate : 0 ≤ q.1) (hCut : q.1+q.2 ≤ 2*b) (hRadius : 0 ≤ q.2) :
      (θ,q) ∈ (O ∩ A.large.V) ×ˢ stationOpticalSquare ε := by
    refine ⟨hCover θ hθ, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;>
      linarith only [hDate, hCut, hRadius, hd, hWidth]
  obtain ⟨R, hR, hControl⟩ := stationOpticalControl hOpen (isCompact_closedBall p B.r)
    (a := 0) (d := 2*b) hd.le hCone hu hv hPositive n
  refine ⟨R, hR, ?_⟩
  intro θ hθ
  have hθDomain := hCover θ hθ
  have hMaps : MapsTo (fun q : QuotientPoint => (θ,q)) (stationOpticalSquare ε)
      ((O ∩ A.large.V) ×ˢ stationOpticalSquare ε) := fun _ hq => ⟨hθDomain, hq⟩
  have hSmooth : ContDiffOn ℝ ∞ (fun q : QuotientPoint => (θ,q)) (stationOpticalSquare ε) :=
    contDiffOn_const.prodMk contDiffOn_id
  have huSlice := hu.comp hSmooth hMaps
  have hvSlice := hv.comp hSmooth hMaps
  have hLarge := hθDomain.2
  have labels := (A.large.label θ hLarge).trans (B.label θ (B.covers hθ)).symm
  have hSlice := A.patch.slice θ (A.covers hθ)
  rw [← A.large.label θ hLarge] at hSlice
  obtain ⟨S⟩ := hSlice
  obtain ⟨P,hSeed,hP⟩ := A.large.raw θ hLarge
  obtain ⟨hFields,_⟩ := A.large.spherical θ
  have hWide : 2*b - -b < ε := by linarith only [hb, hWidth]
  have incoming : ∀ {q : ℝ} (D : Canonical.Null.Diamond e q (A.large.z θ)),
      D.slab = Ioo (-τ) τ → Nonempty (StationEquatorFamily D) := by
    rw [labels]
    exact A.incoming θ hθ
  obtain ⟨W,hWard,hOptical,hRead⟩ := S.waves hχ hSeed P.regular hFields (A.large.slab θ)
    incoming hd (neg_nonpos.mpr hb.le) hWide hWidth huSlice hvSlice (hEquation θ hθDomain)
  rw [labels] at hOptical
  refine ⟨(fun q => u (θ,q)), (fun q => v (θ,q)), W, hWard, hOptical,
    hControl R le_rfl θ hθ le_rfl le_rfl 0 (Nat.zero_le n), ?_, ?_⟩
  · exact hRead (A.large.D θ) le_rfl ⟨P,hP⟩ (A.large.stationOpticalArc hLarge)
  intro r hr t ht htr
  have hNear := hOpen.mem_nhds (hCone θ hθ (t,r) ht htr hr)
  have hTime : ContDiffAt ℝ ∞ (fun s : ℝ => (θ,s,r)) t :=
    contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨hrBound, hLower, hUpper, hJets⟩ :=
    (hControl R le_rfl θ hθ (b := 2*b) (t := 0) le_rfl le_rfl n le_rfl).bounds (t,r) ht htr hr
  refine ⟨hrBound, (hu.contDiffAt hNear).comp t hTime, (hv.contDiffAt hNear).comp t hTime,
    hLower, hUpper, ?_⟩
  intro i hi
  exact hJets i (hi.trans (Nat.le_succ n))

/-- The optical Ward family with arbitrary finite time-jet bounds on the positive cone. -/
theorem StationOpticalPair.averageFamily (A : StationOpticalPair B (2*b) ε cap O F)
    (n : ℕ) :
    ∃ R ≥ (1:ℝ), ∀ θ ∈ closedBall p B.r,
    ∃ (u v : QuotientPoint → ℝ) (W : Label → ModeIndex → QuotientPoint → ℝ),
      StationWaveWard (2*b) (-b) u v W ∧
      StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => F (θ,s)) u v W ∧
      ∀ r ≥ (0:ℝ), ∀ t ≥ (0:ℝ), t+r ≤ 2*b →
        r ≤ R ∧ ContDiffAt ℝ ∞ (fun s => u (s,r)) t ∧ ContDiffAt ℝ ∞ (fun s => v (s,r)) t ∧
        R⁻¹ ≤ 1+r^2*u (t,r) ∧ 1+r^2*u (t,r) ≤ R ∧
        ∀ i ≤ n, |iteratedDeriv i (fun s => u (s,r)) t| ≤ R ∧
          |iteratedDeriv i (fun s => v (s,r)) t| ≤ R := by
  obtain ⟨R,hR,all⟩ := A.outerFamily n
  refine ⟨R,hR,?_⟩
  intro θ hθ
  obtain ⟨u,v,W,ward,optical,_,_,jets⟩ := all θ hθ
  exact ⟨u,v,W,ward,optical,jets⟩

end QG.Scalar.Measurements.Stations
