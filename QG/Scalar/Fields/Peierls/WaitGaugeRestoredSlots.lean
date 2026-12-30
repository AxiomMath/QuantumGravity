import QG.Scalar.Fields.Peierls.WaitBoundaryLinear
import QG.Scalar.Fields.Peierls.WaitGaugeSliceDefect
import QG.Scalar.Fields.Peierls.WaitGaugeTraceBoundary
import QG.Scalar.Geometry.Dirichlet.CandidateRay

/-! The selected regular causal difference in exact flat spatial gauge. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry.Dirichlet
open QG.Canonical.Energy (spatialBlock_assemble)
open QG.Geometry.Hamiltonian
open QG.Geometry (traceFree MatSmooth)
open private wait_assembled from QG.Scalar.Fields.Peierls.WaitGaugeCanonicalData
open private lie_entry_smooth from QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
open private lie_isSymm from QG.Scalar.Fields.Peierls.WaitGaugeBoundaryJets

set_option maxHeartbeats 2000000

/-- On one source-independent near-flat ball, the actual two signed Green
fields and their selected smooth potential-test correction give a homogeneous
variation whose full boundary momentum has zero flat trace and whose trace-free
boundary metric has zero flat divergence. -/
theorem EinsteinFlow.wait_causalDifference_restored_flatGauge {c : Constants} (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∃ ρ > 0, ρ ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.radius ≤ r → e.flow = F.flow → e.lift = F.base.lift →
        e.small ≤ ρ → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        let I := interior d i
        let g := Canonical.waitMetric e d i
        let φ := Canonical.waitScalar e d i
        let y := Canonical.segment e d i
        ∀ J, CompleteSource g φ I J →
          ∃ ret adv, Green c g φ I J ret true ∧ Green c g φ I J adv false ∧
            WaitSpatialCarrier d i ret ∧ WaitSpatialCarrier d i adv ∧
            ∃ u : ℝ → Potential 2, ContDiffOn ℝ ∞ u I ∧
              ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
                (I ×ˢ univ) ∧
              let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
              let Z (t : ℝ) (x : Space3) := boundaryLegendreDirection c g φ W (t,x)
              (∀ p : ScalarModel.Four, p.1 ∈ I → HasDerivAt
                (fun s : ℝ => fieldEq c (g + s • W.1) (φ + s • W.2) p) 0 0) ∧
              (∀ t ∈ I, ∀ z, (Z t z).momentum.trace = 0) ∧
              (∀ t ∈ I, ∀ j z, (∑ k, partialD (fun x => traceFree (Z t x).metric j k) k z) = 0) ∧
              let trP := gaugeLegendreTraceRate c (waitSpatialMetric e d i) (waitLapse e d i)
                (fun k p => waitShift e d i p k) (ret.1 - adv.1)
              ∀ t ∈ I, ∀ b : TestAux, b.2 = 0 →
                HasDerivAt (fun s : ℝ => weakVariation c (y t)
                  (realizeAux (F.base.w (coordinates 2 (y t)) + s • ((0,u t) : Auxiliary 2)))
                  (testAux (ellipticAux b)))
                  (∑ k : AuxiliarySlot, ∫ z, flatGaugeDefectCoefficient
                    (causalDifferenceSpatialMetric ret adv) trP k (t,z) *
                    testSlot k (ellipticAux b) z) 0 := by
  obtain ⟨r,hr,hrB,ρ,hρ,hρF,hSolve⟩ := EinsteinFlow.wait_causalDifference_legendreRestoration F
  obtain ⟨σ,hσ,hRegular⟩ := realizeAux_regularPoint c
  obtain ⟨ε,hε,hFinite⟩ := realizeAux_finite c
  obtain ⟨K,hK,hQuad⟩ := F.base.graph_quadratic
  let a := min r (min (1/K) (min σ ε / 2))
  have ha : 0 < a := lt_min hr (lt_min (one_div_pos.mpr hK) (half_pos (lt_min hσ hε)))
  have har : a ≤ r := min_le_left ..
  have hka : a ≤ 1/K := (min_le_right ..).trans (min_le_left ..)
  have hsa : a ≤ min σ ε / 2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨a,ha,har.trans hrB,ρ,hρ,hρF,?_⟩
  intro x e he hf hl hs ht d i hd hi I g φ y J hJ
  obtain ⟨ret,adv,hret,hadv,hrC,haC,u,hu,hOrbit,hHom,hTests⟩ :=
    hSolve e (he.trans har) hf hl hs ht hd hi J hJ
  let S := I ×ˢ (univ : Set Space3)
  let U := ret - adv
  let X := wait_flatGaugeCorrectionVector e d i u
  let V : Source := (Null.lie g X, fun q => fderiv ℝ φ q (X q))
  let W := Null.movePoints g φ U X
  let Z (t : ℝ) (z : Space3) := boundaryLegendreDirection c g φ W (t,z)
  let P := gaugeLegendreTraceRate c (waitSpatialMetric e d i) (waitLapse e d i)
    (fun k p => waitShift e d i p k) U.1
  let m := causalDifferenceSpatialMetric ret adv
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hReg := wait_development_regular e hd hi
  have hg (i j : Index) : ContDiffOn ℝ ∞ (fun q => g q i j) S :=
    contDiffOn_infty.mpr fun n => hReg.metric i j n
  have hφ : ContDiffOn ℝ ∞ φ S := contDiffOn_infty.mpr hReg.scalar
  have hX := wait_flatGaugeCorrectionVector_smooth e hd hi hOrbit
  have hUmetric : ContDiffOn ℝ ∞ U.1 S :=
    contDiffOn_infty.mpr fun n => ((hret.1 n).1.sub (hadv.1 n).1).mono fun _ hp => hp.1
  have hU₁ (i j : Index) : ContDiffOn ℝ ∞ (fun q => U.1 q i j) S := by
    intro q hq
    exact (contDiffAt_metric_iff.mp (hUmetric.contDiffAt (hS.mem_nhds hq)) i j).contDiffWithinAt
  have hU₂ : ContDiffOn ℝ ∞ U.2 S :=
    contDiffOn_infty.mpr fun n => ((hret.1 n).2.sub (hadv.1 n).2).mono fun _ hp => hp.1
  have hV₁ (i j : Index) : ContDiffOn ℝ ∞ (fun q => V.1 q i j) S := lie_entry_smooth hS hg hX i j
  have hV₂ : ContDiffOn ℝ ∞ V.2 S := (hφ.fderiv_of_isOpen hS (by simp)).clm_apply hX
  have hUs (p : Four) (hp : p ∈ S) : (U.1 p).IsSymm := by
    change (ret.1 p - adv.1 p)ᵀ = _
    rw [Matrix.transpose_sub,(hret.2 p hp.1).1.eq,(hadv.2 p hp.1).1.eq]
    rfl
  have hVs (p : Four) (hp : p ∈ S) : (V.1 p).IsSymm := by
    apply lie_isSymm
    filter_upwards [hS.mem_nhds hp] with q hq
    exact (hReg.signature q hq).1
  have hWs : W = U + V := rfl
  have hAdm (p : Four) (hp : p ∈ S) := wait_ADM_positive e hd hi hp.1
  have hAdd {t : ℝ} (ht : t ∈ I) (z : Space3) :
      let A := boundaryLegendreDirection c g φ U (t,z)
      let B := boundaryLegendreDirection c g φ V (t,z)
      Z t z = ⟨A.metric + B.metric,A.momentum + B.momentum,A.phi + B.phi,A.pi + B.pi⟩ := by
    have hp : (t,z) ∈ S := ⟨ht,mem_univ _⟩
    have hVal := hAdm (t,z) hp
    have hG : g (t,z) = assemble (waitSpatialMetric e d i (t,z)) (waitLapse e d i (t,z))
        (waitShift e d i (t,z)) := wait_assembled e d i (t,z)
    have hH : (spatialBlock (g (t,z))).PosDef := by
      rw [hG,spatialBlock_assemble]
      exact hVal.1
    have hL : 0 < blockLapseSq (g (t,z)) := by
      rw [hG,blockLapseSq_assemble _ _ _ hVal.1]
      exact sq_pos_of_pos hVal.2.1
    change boundaryLegendreDirection c g φ W (t,z) = _
    rw [hWs]
    exact boundaryLegendreDirection_add hS hg hφ hU₁ hU₂ hV₁ hV₂
      (fun p hp => ⟨(hReg.signature p hp).1,hUs p hp,hVs p hp⟩) hp hH hL
  obtain ⟨T,hT⟩ := wait_openADM e hd hi
  have hsub : S ⊆ T ×ˢ (univ : Set Space3) := prod_mono hT.interior_subset subset_rfl
  have hTrace {t : ℝ} (ht : t ∈ I) (z : Space3) : P (t,z) =
      (boundaryLegendreDirection c g φ U (t,z)).momentum.trace :=
    gaugeLegendreTraceRate_eq_boundary_trace c hS (fun j k => (hT.spatial_smooth j k).mono hsub)
      (hT.lapse_smooth.mono hsub) (fun k => (hT.shift_smooth k).mono hsub) hU₁
      (fun p hp => ⟨(hAdm p hp).1,(hAdm p hp).2.1,hUs p hp⟩) φ U.2 ⟨ht,mem_univ _⟩
  have hCancel {t : ℝ} (ht : t ∈ I) :
      (∀ z, (Z t z).momentum.trace = 0) ∧
        ∀ j z, (∑ k, partialD (fun x => traceFree (Z t x).metric j k) k z) = 0 := by
    let b : Auxiliary 2 := (0, u t)
    let n := (realizeAux b).2.1
    let Y := (realizeAux b).2.2
    let w := F.base.w (coordinates 2 (y t))
    let A := e.lift (y t)
    let G := generator c (Energy.data (y t)) (Energy.potentials A) n Y
    have hBr := segment_branch e hd hi ht
    have hb : inBall a (y t) := ⟨hBr.ball.1,hBr.ball.2.trans_le he⟩
    have hA : A = realizeAux w := congrFun hl (y t)
    have hAux (f : Function3) (hf : f ∈ auxFields A) (k : ℕ) : ContDiff ℝ k f :=
      (hBr.stationary.regular f hf).1 k
    have hIncl : MapsTo (fun z : Space3 => (t,z)) univ S := fun _ _ => ⟨ht,mem_univ _⟩
    have hIncDiff : ContDiffOn ℝ ∞ (fun z : Space3 => (t,z)) univ :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have hn (k : ℕ) : ContDiff ℝ k n := ((contDiffOn_univ.mp
      ((contDiffOn_flatGaugeMultiplier hOrbit none).comp hIncDiff hIncl))).of_le (by simp)
    have hY (j : Axis) (k : ℕ) : ContDiff ℝ k (Y j) := ((contDiffOn_univ.mp
      ((contDiffOn_flatGaugeMultiplier hOrbit (some j)).comp hIncDiff hIncl))).of_le (by simp)
    have hPure : realizeAux b = multiplierVariation n Y := by
      apply Prod.ext
      · apply Prod.ext
        · simp [b, multiplierVariation, show (realizeAux b).1.1 = auxiliarySlot (realizeAux b) (false,none) from rfl,
            auxiliarySlot_realizeAux, slot]
        · funext j
          simp [b, multiplierVariation, show (realizeAux b).1.2 j = auxiliarySlot (realizeAux b) (false,some j) from rfl,
            auxiliarySlot_realizeAux, slot]
      · rfl
    have hLine (s : ℝ) : realizeAux (w + s • b) = A + s • multiplierVariation n Y := by
      rw [realizeAux_affine,← hA,hPure]
    have hLineSmooth (s : ℝ) (f : Function3) (hf : f ∈ auxFields (realizeAux (w + s • b)))
        (k : ℕ) : ContDiff ℝ k f := by
      rw [hLine] at hf
      obtain ⟨⟨v,j⟩,rfl⟩ := mem_auxFields_iff.mp hf
      cases v with
      | false =>
        have hFirst : (A + s • multiplierVariation n Y).1 = A.1 := by
          change A.1 + s • (0 : Function3 × Vector3) = A.1
          rw [smul_zero, add_zero]
        cases j with
        | none =>
          simpa only [auxiliarySlot, hFirst] using hAux _ (auxiliarySlot_mem A (false,none)) k
        | some j =>
          simpa only [auxiliarySlot, hFirst] using hAux _ (auxiliarySlot_mem A (false,some j)) k
      | true =>
        cases j with
        | none => exact (hAux _ (auxiliarySlot_mem A (true,none)) k).add ((hn k).const_smul s)
        | some j => exact (hAux _ (auxiliarySlot_mem A (true,some j)) k).add ((hY j k).const_smul s)
    have hq : ‖coordinates 2 (y t)‖ < a := (coordinates_norm_le_xNorm hb.1).trans_lt hb.2
    have hQ : coordinates 2 (y t) ∈ Metric.ball 0 F.base.radius := by
      rw [Metric.mem_ball,dist_zero_right]
      exact hq.trans_le (har.trans hrB)
    have hKq : K * ‖coordinates 2 (y t)‖ ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hK).mp (hq.le.trans hka)
    have hw : ‖w‖ ≤ ‖coordinates 2 (y t)‖ :=
      (hQuad _ hQ).trans (by nlinarith [norm_nonneg (coordinates 2 (y t))])
    have h0 : xNorm 2 (y t) + ‖w‖ < min σ ε := by
      have h' := add_lt_add hb.2 (hw.trans_lt hq)
      linarith
    have hP (s : ℝ) (hs : xNorm 2 (y t) + ‖w + s • b‖ < min σ ε) :
        Energy.RegularPoint c (y t) (realizeAux (w + s • b)) ∧
        Energy.finite c (y t) 0 (realizeAux (w + s • b)) :=
      ⟨hRegular _ _ hBr.smooth (hs.trans_le (min_le_left ..)) (hLineSmooth s),
        hFinite _ _ hBr.smooth (hs.trans_le (min_le_right ..))⟩
    have hReg0 : Energy.RegularPoint c (y t) A := by
      rw [hA]
      simpa only [zero_smul,add_zero] using (hP 0 (by simpa only [zero_smul,add_zero] using h0)).1
    have hCont : ContinuousAt (fun s : ℝ => xNorm 2 (y t) + ‖w + s • b‖) 0 :=
      (continuous_const.add (continuous_const.add (continuous_id.smul continuous_const)).norm).continuousAt
    have hGood : ∀ᶠ s : ℝ in 𝓝 0, Energy.RegularPoint c (y t) (A + s • multiplierVariation n Y) ∧
        Energy.finite c (y t) 0 (A + s • multiplierVariation n Y) := by
      filter_upwards [hCont.eventually_lt continuousAt_const (show xNorm 2 (y t) + ‖w + 0 • b‖ <
        min σ ε by simpa only [zero_smul,add_zero] using h0)] with s hs
      rw [← hLine]
      exact hP s hs
    have hG (z : Space3) : boundaryLegendreDirection c g φ V (t,z) = G z :=
      wait_correction_boundaryLegendreDirection_eq_generator e hd hi hOrbit ht
    have hGM (z : Space3) : (G z).metric = spatialBlock (V.1 (t,z)) :=
      (congrArg Direction.metric (hG z)).symm
    have hMetric : MatSmooth 1 (fun z => (G z).metric) ∧ ∀ z, (G z).metric.IsSymm := by
      refine ⟨?_,fun z => hGM z ▸ ?_⟩
      · intro j k
        simp_rw [hGM]
        exact (contDiffOn_univ.mp ((hV₁ j.succ k.succ).comp hIncDiff hIncl)).of_le (by simp)
      · exact (hVs (t,z) ⟨ht,mem_univ _⟩).submatrix Fin.succ
    have hMs (j k : Axis) (z : Space3) : ContDiffAt ℝ 1 (fun q => m q j k) (t,z) :=
      ((hU₁ j.succ k.succ).contDiffAt (hS.mem_nhds ⟨ht,mem_univ _⟩)).of_le (by simp)
    have hPs : Continuous (fun z => P (t,z)) :=
      (contDiffOn_univ.mp ((wait_causalDifference_trace_smooth e hd hi hret hadv).comp hIncDiff hIncl)).continuous
    have hTst (v : TestAux) (hv : v.2 = 0) : HasDerivAt
        (fun s : ℝ => weakVariation c (y t) (A + s • multiplierVariation n Y)
          (testAux (ellipticAux v)))
        (∑ k : AuxiliarySlot, ∫ z, flatGaugeDefectCoefficient m P k (t,z) *
          testSlot k (ellipticAux v) z) 0 :=
      (hTests t ht v hv).congr_of_eventuallyEq (.of_forall fun s =>
        congrArg (fun L => weakVariation c (y t) L (testAux (ellipticAux v))) (hLine s).symm)
    obtain ⟨hTr,hDiv⟩ := flatGauge_cancel_of_potential_derivative hBr.smooth hReg0 hAux hn hY hGood
      hMs hPs hMetric hTst
    constructor
    · intro z
      rw [hAdd ht z,hG z]
      change ((boundaryLegendreDirection c g φ U (t,z)).momentum + (G z).momentum).trace = 0
      rw [Matrix.trace_add,← hTrace ht z]
      exact hTr z
    · intro j z
      have hEq (q : Space3) : (Z t q).metric = m (t,q) + (G q).metric := by
        rw [hAdd ht q,hG q]
        rfl
      let D (H : Space3 → Mat3) := ∑ k, partialD (fun x => traceFree (H x) j k) k z
      exact (congrArg D (funext hEq)).trans (hDiv j z)
  exact ⟨ret,adv,hret,hadv,hrC,haC,u,hu,hOrbit,hHom,
    (fun t ht => (hCancel ht).1),(fun t ht => (hCancel ht).2),hTests⟩

end QG.Scalar.Fields
