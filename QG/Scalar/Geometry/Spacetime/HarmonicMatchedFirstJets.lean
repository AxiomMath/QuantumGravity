import QG.Scalar.Geometry.Spacetime.HarmonicMatchedPatch
import QG.Scalar.Geometry.Spacetime.HarmonicDevelopments
import QG.Scalar.Geometry.Spacetime.HarmonicCauchyJet

/-! The complete common Cauchy jets in the supplied harmonic coordinates. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment Gauge

theorem comparisonWait_metric_symmetric {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y)
    (hsize : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 e.small) (ht : t ∈ comparisonTimes e δ)
    {p : Four} (hp : p.1 ∈ comparisonTimes e δ) :
    ((comparisonWait e y δ t ht).metric p)ᵀ = (comparisonWait e y δ t ht).metric p := by
  obtain ⟨hflow,_,_⟩ := e.evolution y δ hy hsize hδ
  obtain ⟨hb,hs,_⟩ := hflow.2 p.1 (Ioo_subset_Icc_self hp)
  have hh := ((e.constrained _ hb hs).1.margins p.2).1
  exact ADM.assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hh.1)

/-- Once the coordinate waves are supplied on the original solved
waits, their common target has matching full Cauchy jets. -/
theorem comparisonWait_matched_harmonic_firstJets {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y z : Amp} {δ ε t s : ℝ}
    (hy : SmoothEnergy y) (hz : SmoothEnergy z) (hySize : xNorm 6 y ≤ δ) (hzSize : xNorm 6 z ≤ ε)
    (hδ : δ ∈ Ioc 0 e.small) (hε : ε ∈ Ioc 0 e.small)
    (ht : t ∈ comparisonTimes e δ) (hs : s ∈ comparisonTimes e ε)
    {O O' : Set Space3} (hO : IsOpen O) (hO' : IsOpen O')
    (σ : SliceIdentification O O') (hM : σ.matches
      (comparisonWait e y δ t ht).cauchy (comparisonWait e z ε s hs).cauchy)
    {r : Space3} (hr : r ∈ O) {U U' : Set Four} (hU : IsOpen U) (hU' : IsOpen U')
    (hp : (t,r) ∈ U) (hp' : (s,σ.toFun r) ∈ U') {X Z : Index → Function4}
    (hX : ∀ i (n : ℕ), ContDiffOn ℝ n (X i) U)
    (hZ : ∀ i (n : ℕ), ContDiffOn ℝ n (Z i) U')
    (hXs : ∀ w ∈ O, coordinateMap X (t,w) = (0,w))
    (hZs : ∀ w ∈ O', coordinateMap Z (s,w) = (0,σ.invFun w))
    (hXn : ∀ w ∈ O, ∀ i,
      let a := e.lift (e.flow y t)
      fderiv ℝ (X i) (t,w)
        (admUnitNormal (1 + a.2.1 w) (WithLp.toLp 2 (fun j : Axis => a.2.2 j w))) = at4 (1,0) i)
    (hZn : ∀ w ∈ O', ∀ i,
      let a := e.lift (e.flow z s)
      fderiv ℝ (Z i) (s,w)
        (admUnitNormal (1 + a.2.1 w) (WithLp.toLp 2 (fun j : Axis => a.2.2 j w))) = at4 (1,0) i)
    (hUS : U ⊆ (comparisonWait e y δ t ht).times ×ˢ univ)
    (hU'S : U' ⊆ (comparisonWait e z ε s hs).times ×ˢ univ)
    (hXW : ∀ p ∈ U, ∀ i, box (comparisonWait e y δ t ht).metric (X i) p = 0)
    (hZW : ∀ p ∈ U', ∀ i, box (comparisonWait e z ε s hs).metric (Z i) p = 0) :
    let A := comparisonWait e y δ t ht
    let B := comparisonWait e z ε s hs
    ∃ C D : OpenPartialHomeomorph Four Four, ∃ T : Set Space3,
      IsOpen T ∧ r ∈ T ∧ T ⊆ O ∧ C.source ⊆ U ∧ D.source ⊆ U' ∧
      (C : Four → Four) = coordinateMap X ∧ (D : Four → Four) = coordinateMap Z ∧
      (∀ n : ℕ, ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target ∧
        ContDiffOn ℝ n D D.source ∧ ContDiffOn ℝ n D.symm D.target) ∧
      (∀ p ∈ C.source, ∀ i, box A.metric (coordinate i ∘ C) p = 0) ∧
      (∀ p ∈ D.source, ∀ i, box B.metric (coordinate i ∘ D) p = 0) ∧
      ∀ w ∈ T, (0,w) ∈ C.target ∩ D.target ∧
        C.symm (0,w) = (t,w) ∧ D.symm (0,w) = (s,σ.toFun w) ∧
        pullMetric C.symm A.metric (0,w) = pullMetric D.symm B.metric (0,w) ∧
        (A.scalar ∘ C.symm) (0,w) = (B.scalar ∘ D.symm) (0,w) ∧
        fderiv ℝ (A.scalar ∘ C.symm) (0,w) = fderiv ℝ (B.scalar ∘ D.symm) (0,w) ∧
        (∀ i : Index, matrixD (pullMetric C.symm A.metric) i (0,w) =
          matrixD (pullMetric D.symm B.metric) i (0,w)) ∧
        (A.cauchy.metric w).PosDef ∧
        pullMetric C.symm A.metric (0,w) = assemble (A.cauchy.metric w) 1 0 ∧
        0 < (fderiv ℝ C.symm (0,w) (1,0)).1 ∧
        0 < (fderiv ℝ D.symm (0,w) (1,0)).1 := by
  intro A B
  obtain ⟨C,D,T,hT,hrT,hTO,hCU,hDU',hCX,hDZ,hsmooth,hData⟩ :=
    comparisonWait_matched_harmonic_patch e hy hz hySize hzSize hδ hε ht hs hO hO' σ hM hr
      hU hU' hp hp' hX hZ hXs hZs hXn hZn
  have hCstrip := hCU.trans hUS
  have hDstrip := hDU'.trans hU'S
  have hCW (p) (hp' : p ∈ C.source) (i : Index) : box A.metric (coordinate i ∘ C) p = 0 := by
    rw [hCX, show coordinate i ∘ coordinateMap X = X i from funext fun q => by
      simpa only [Function.comp_apply, coordinate_apply] using coordinateMap_at4 X q i]
    exact hXW p (hCU hp') i
  have hDW (p) (hp' : p ∈ D.source) (i : Index) : box B.metric (coordinate i ∘ D) p = 0 := by
    rw [hDZ, show coordinate i ∘ coordinateMap Z = Z i from funext fun q => by
      simpa only [Function.comp_apply, coordinate_apply] using coordinateMap_at4 Z q i]
    exact hZW p (hDU' hp') i
  have hA := comparisonWait_solved e hy hySize hδ ht
  have hB := comparisonWait_solved e hz hzSize hε hs
  have hCS := hA.harmonicChart_equations C hCstrip (fun n => ⟨(hsmooth n).1,(hsmooth n).2.1⟩)
    (fun _ hp' => comparisonWait_metric_symmetric e hy hySize hδ ht (hCstrip hp').1) hCW
  have hDS := hB.harmonicChart_equations D hDstrip (fun n => ⟨(hsmooth n).2.2.1,(hsmooth n).2.2.2⟩)
    (fun _ hp' => comparisonWait_metric_symmetric e hz hzSize hε hs (hDstrip hp').1) hDW
  refine ⟨C,D,T,hT,hrT,hTO,hCU,hDU',hCX,hDZ,hsmooth,hCW,hDW,fun w hw => ?_⟩
  obtain ⟨⟨hCt,hDt⟩,hCt',hDt',hG,hφ,hφ',hTang,hSp,hPos,hNormal,hCtPos,hDtPos⟩ := hData w hw
  have hCN : ∀ᶠ q in 𝓝 (0,w), q ∈ C.target := C.open_target.mem_nhds hCt
  have hDN : ∀ᶠ q in 𝓝 (0,w), q ∈ D.target := D.open_target.mem_nhds hDt
  have hjets := matched_harmonic_first_jet hPos hNormal hG.symm
    (hCN.mono fun q hq => (hCS.2 q hq).1) (hDN.mono fun q hq => (hDS.2 q hq).1)
    (hCS.2 _ hCt).2.2.1 (hDS.2 _ hDt).2.2.1 hTang hSp
  exact ⟨⟨hCt,hDt⟩,hCt',hDt',hG,hφ,hφ',hjets,hPos,hNormal,hCtPos,hDtPos⟩

end QG.Scalar.Geometry
