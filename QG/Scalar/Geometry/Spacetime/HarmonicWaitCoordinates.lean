import QG.Scalar.Geometry.Spacetime.HarmonicLocalCoordinates
import QG.Scalar.Geometry.Spacetime.HarmonicMatchedFirstJets

/-! The interior harmonic waves and the common harmonic Cauchy jets on
the actual regular Einstein waits. -/

noncomputable section

open Filter Matrix Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open ScalarModel Canonical Canonical.CommonDevelopment Gauge

theorem comparisonWait_localHarmonicFunctions {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y)
    (hsize : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 e.small) (ht : t ∈ comparisonTimes e δ)
    {O : Set Space3} (hO : IsOpen O) {r : Space3} (hr : r ∈ O) {χ : Space3 → Space3}
    (hχ : ContDiffOn ℝ ∞ χ O) :
    let A := comparisonWait e y δ t ht
    ∃ ρ > 0, ∃ X : Index → Function4,
      let U := Ioo (t-ρ) (t+ρ) ×ˢ ball r ρ
      U ⊆ A.times ×ˢ univ ∧ ball r ρ ⊆ O ∧ (∀ i, ContDiffOn ℝ ∞ (X i) U) ∧
      (∀ p ∈ U, ∀ i, box A.metric (X i) p = 0) ∧
      (∀ w ∈ ball r ρ, coordinateMap X (t,w) = (0,χ w)) ∧
      ∀ w ∈ ball r ρ, ∀ i,
        let a := e.lift (e.flow y t)
        fderiv ℝ (X i) (t,w)
          (admUnitNormal (1 + a.2.1 w) (WithLp.toLp 2 (fun j : Axis => a.2.2 j w))) =
            at4 (1,0) i := by
  intro A
  let S : Set Four := A.times ×ˢ univ
  let a (p : Four) := e.lift (e.flow y p.1)
  let h (p : Four) := spatialMetric c (e.flow y p.1) (a p) p.2
  let N (p : Four) := 1 + (a p).2.1 p.2
  let V (p : Four) (j : Axis) := (a p).2.2 j p.2
  obtain ⟨I,_,hI,hsm⟩ := (e.regularSlices y δ hy hsize hδ).smooth
  have hSsub : S ⊆ I ×ˢ univ :=
    prod_mono (Ioo_subset_Icc_self.trans hI) Subset.rfl
  have hh (i j : Axis) : ContDiffOn ℝ ∞ (fun p => h p i j) S := by
    simpa only [h, a, spatialMetric, Matrix.of_apply] using
      (((contDiffOn_const.add hsm.conformal).mul contDiffOn_const).add
        (contDiffOn_const.mul (hsm.position (tt i j)))).mono hSsub
  have hN : ContDiffOn ℝ ∞ N S := (contDiffOn_const.add hsm.lapse).mono hSsub
  have hV (j : Axis) : ContDiffOn ℝ ∞ (fun p => V p j) S := (hsm.shift j).mono hSsub
  obtain ⟨hflow,_,_⟩ := e.evolution y δ hy hsize hδ
  have hM (p : Four) (hp : p ∈ S) : (h p).PosDef ∧ 0 < N p := by
    obtain ⟨hb,hs,_⟩ := hflow.2 p.1 (Ioo_subset_Icc_self hp.1)
    exact ⟨((e.constrained _ hb hs).1.margins p.2).1, ((e.constrained _ hb hs).1.margins p.2).2.1⟩
  obtain ⟨ρ,hρ,X,hU,hBall,hX,hE,hData,hD⟩ :=
    exists_localHarmonicFunctions (isOpen_Ioo.prod isOpen_univ) hO (show (t,r) ∈ S from ⟨ht,mem_univ _⟩)
      hr h N V χ hh hN hV (fun p hp => (hM p hp).1) (fun p hp => (hM p hp).2) hχ
  exact ⟨ρ,hρ,X,hU,hBall,hX,fun p hp i => hE i p hp,hData,hD⟩

private def restrictMatchedSlice {O O' : Set Space3} (σ : SliceIdentification O O')
    {P P' : Set Space3} (hP : P ⊆ O) (hP' : P' ⊆ O') :
    SliceIdentification (P ∩ σ.toFun ⁻¹' P') (P' ∩ σ.invFun ⁻¹' P) where
  toFun := σ.toFun
  invFun := σ.invFun
  maps := fun w hw => by
    refine ⟨hw.2, ?_⟩
    change σ.invFun (σ.toFun w) ∈ P
    rw [σ.leftInv (hP hw.1)]
    exact hw.1
  invMaps := fun w hw => by
    refine ⟨hw.2, ?_⟩
    change σ.toFun (σ.invFun w) ∈ P'
    rw [σ.rightInv (hP' hw.1)]
    exact hw.1
  leftInv := fun _ h => σ.leftInv (hP h.1)
  rightInv := fun _ h => σ.rightInv (hP' h.1)
  smooth n := ⟨(σ.smooth n).1.mono fun _ h => hP h.1,
    (σ.smooth n).2.mono fun _ h => hP' h.1⟩

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At every matched point on the actual waits, construct the two smooth
harmonic charts with one common open neighborhood of the Cauchy slice
and equality of the complete initial jets. -/
theorem comparisonWait_exists_matched_harmonic_firstJets {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y z : Amp} {δ ε t s : ℝ}
    (hy : SmoothEnergy y) (hz : SmoothEnergy z) (hySize : xNorm 6 y ≤ δ) (hzSize : xNorm 6 z ≤ ε)
    (hδ : δ ∈ Ioc 0 e.small) (hε : ε ∈ Ioc 0 e.small)
    (ht : t ∈ comparisonTimes e δ) (hs : s ∈ comparisonTimes e ε)
    {O O' : Set Space3} (hO : IsOpen O) (hO' : IsOpen O')
    (σ : SliceIdentification O O') (hM : σ.matches
      (comparisonWait e y δ t ht).cauchy (comparisonWait e z ε s hs).cauchy)
    {r : Space3} (hr : r ∈ O) :
    let A := comparisonWait e y δ t ht
    let B := comparisonWait e z ε s hs
    ∃ C D : OpenPartialHomeomorph Four Four, ∃ T : Set Space3,
      IsOpen T ∧ r ∈ T ∧ T ⊆ O ∧ C.source ⊆ A.times ×ˢ univ ∧ D.source ⊆ B.times ×ˢ univ ∧
      (∀ n : ℕ, ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target ∧
        ContDiffOn ℝ n D D.source ∧ ContDiffOn ℝ n D.symm D.target) ∧
      (∀ p ∈ C.source, ∀ i, box A.metric (coordinate i ∘ C) p = 0) ∧
      (∀ p ∈ D.source, ∀ i, box B.metric (coordinate i ∘ D) p = 0) ∧
      (∀ w, (t,w) ∈ C.source → C (t,w) = (0,w)) ∧
      (∀ w, (s,w) ∈ D.source → D (s,w) = (0,σ.invFun w)) ∧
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
  obtain ⟨ρ,hρ,X,hUS,hP,hX,hXE,hXI,hXD⟩ := comparisonWait_localHarmonicFunctions
    e hy hySize hδ ht hO hr (χ := id) contDiff_id.contDiffOn
  have hr' := σ.maps hr
  obtain ⟨ρ',hρ',Z,hU'S,hP',hZ,hZE,hZI,hZD⟩ := comparisonWait_localHarmonicFunctions
    e hz hzSize hε hs hO' hr' (χ := σ.invFun) (contDiffOn_infty.mpr fun n => (σ.smooth n).2)
  let P := ball r ρ
  let P' := ball (σ.toFun r) ρ'
  let O₀ := P ∩ σ.toFun ⁻¹' P'
  let O₀' := P' ∩ σ.invFun ⁻¹' P
  let σ₀ : SliceIdentification O₀ O₀' := restrictMatchedSlice σ hP hP'
  have hO₀ : IsOpen O₀ :=
    ((σ.smooth 0).1.continuousOn.mono hP).isOpen_inter_preimage isOpen_ball isOpen_ball
  have hO₀' : IsOpen O₀' :=
    ((σ.smooth 0).2.continuousOn.mono hP').isOpen_inter_preimage isOpen_ball isOpen_ball
  have hr₀ : r ∈ O₀ := ⟨mem_ball_self hρ,mem_ball_self hρ'⟩
  have hM₀ : σ₀.matches A.cauchy B.cauchy := fun w hw => hM w (hP hw.1)
  obtain ⟨C,D,T,hT,hrT,hTO,hCU,hDU,hCX,hDZ,hSmooth,hCW,hDW,hData⟩ :=
    comparisonWait_matched_harmonic_firstJets e (y := y) (z := z) hy hz hySize hzSize hδ hε ht hs hO₀ hO₀' σ₀ hM₀ hr₀
      (U := Ioo (t-ρ) (t+ρ) ×ˢ ball r ρ) (U' := Ioo (s-ρ') (s+ρ') ×ˢ ball (σ.toFun r) ρ')
      (isOpen_Ioo.prod isOpen_ball) (isOpen_Ioo.prod isOpen_ball)
      ⟨⟨sub_lt_self t hρ,lt_add_of_pos_right t hρ⟩,mem_ball_self hρ⟩
      ⟨⟨sub_lt_self s hρ',lt_add_of_pos_right s hρ'⟩,mem_ball_self hρ'⟩
      (X := X) (Z := Z) (fun i n => (hX i).of_le (by simp)) (fun i n => (hZ i).of_le (by simp))
      (fun w hw => hXI w hw.1) (fun w hw => hZI w hw.1)
      (fun w hw => hXD w hw.1) (fun w hw => hZD w hw.1) hUS hU'S hXE hZE
  refine ⟨C,D,T,hT,hrT,fun w hw => hP (hTO hw).1,hCU.trans hUS,hDU.trans hU'S,
    hSmooth,hCW,hDW,?_,?_,?_⟩
  · intro w hw
    rw [hCX]
    exact hXI w (hCU hw).2
  · intro w hw
    rw [hDZ]
    exact hZI w (hDU hw).2
  · intro w hw
    exact hData w hw

end QG.Scalar.Geometry
