import QG.Scalar.Measurements.Stations.Variation.StationMomentumVelocity
import QG.Scalar.Measurements.Stations.Variation.StationMomentumConstraint
import QG.Scalar.Measurements.Stations.Variation.StationEquatorLabel

/-! Physical spatial and temporal metric variations on the original slice. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Geometry (MatVariation)
open QG.Scalar.Geometry.ADM Geometry.Dirichlet Fields QG.Scalar.Laboratory
open private parameterRate_contDiffAt from QG.Scalar.Fields.Peierls.WaitAffineCanonicalPotential
open private affineMetric_symm from QG.Scalar.Fields.Peierls.WaitBoundarySlice
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private momentumRay_trace from QG.Scalar.Measurements.Stations.Variation.StationMomentumConstraint

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2048

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label}

theorem stationMomentum_ward (D : Canonical.Null.Diamond e b z)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (w : Label) (i j : Index) :
    ContDiffOn ℝ ∞ (fun p => (faceWardVariation D w).1 p i j) (Prod.fst ⁻¹' D.slab) :=
  fun _ hp => (faceWardVariation_metric_contDiffAt E hLift w hp
    (faceWard_stationaryBall_of_radius E hRadius hp) i j).contDiffWithinAt

/-- The same shift rate occurs in both slots. In the velocity equation
the momentum is the derivative of the stationary lift at the testing label. -/
theorem stationMomentum_adm (D : Canonical.Null.Diamond e b z)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (w : Label) (k N : Function3)
    (hBase : ∀ y, D.g (0,y) = assemble (k y • (1 : Mat3)) (N y) 0 ∧
      0 < k y ∧ 0 < N y ∧ boundaryGeometricMomentum c D.g (0,y) = 0) :
    let u := (faceWardVariation D w).1
    ∃ W : Vector3, (∀ i, ContDiff ℝ 1 (W i)) ∧
      (∀ y j, u (0,y) 0 j.succ = k y * W j y) ∧
      ∀ y K, 0 < K → k y = K^2 → ∀ i j : Axis,
        d4 (fun p => u p i.succ j.succ) 0 (0,y) =
          2 * N y * c.gamma * K * stationMomentumRate E z w y i j +
            ((∑ l : Axis, W l y * partialD k l y) * kr i j +
            k y * (partialD (W j) i y + partialD (W i) j y)) := by
  intro u
  let G := affineMetric D.g u
  let H (s : ℝ) (p : Four) := spatialBlock (G s p)
  let V (s : ℝ) (i : Axis) (p : Four) := shiftOf (G s p) i
  let A (s : ℝ) (p : Four) := blockLapse (G s p)
  let W (i : Axis) (y : Space3) := deriv (fun s => V s i (0,y)) 0
  let S : Set Four := Prod.fst ⁻¹' D.slab
  let O : Set (ℝ × Four) := Prod.snd ⁻¹' S
  have hS : IsOpen S := D.regular.1.preimage continuous_fst
  have hO : IsOpen O := hS.preimage continuous_snd
  have h₀ : (0 : ℝ) ∈ D.slab := D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  have hu := stationMomentum_ward D E hLift hRadius w
  have hg := wardBackground_smooth D
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun q : ℝ × Four => G q.1 q.2 i j) O := by
    have hM : MapsTo Prod.snd O S := fun _ h => h
    exact ((hg i j).comp contDiff_snd.contDiffOn hM).add
      (contDiff_fst.contDiffOn.mul ((hu i j).comp contDiff_snd.contDiffOn hM))
  have hSym (q : ℝ × Four) (hq : q ∈ O) : (G q.1 q.2).IsSymm :=
    affineMetric_symm (original_symm (D := D) q.2 hq) (faceWardVariation_metric_symm w hq) _
  have hPos (y : Space3) : (k y • (1 : Mat3)).PosDef :=
    Matrix.PosDef.one.smul (hBase y).2.1
  have hH₀ (y : Space3) : H 0 (0,y) = k y • (1 : Mat3) := by
    rw [show H 0 (0,y) = spatialBlock (affineMetric D.g u 0 (0,y)) from rfl,
      affineMetric_zero,(hBase y).1,Canonical.Energy.spatialBlock_assemble]
  have hV₀ (i : Axis) (y : Space3) : V 0 i (0,y) = 0 := by
    simp only [V,G,affineMetric_zero,(hBase y).1,Canonical.Energy.shiftOf_assemble _ _ _ (hPos y)]
    rfl
  have hA₀ (y : Space3) : blockLapseSq (G 0 (0,y)) = (N y)^2 := by
    rw [show G 0 = D.g from affineMetric_zero ..,(hBase y).1,blockLapseSq_assemble _ _ _ (hPos y)]
  have hAt (y : Space3) :
      (∀ i, ContDiffAt ℝ 1 (W i) y) ∧ (∀ j : Axis, u (0,y) 0 j.succ = k y * W j y) ∧
      ∀ K, 0 < K → k y = K^2 → ∀ i j : Axis,
        d4 (fun p => u p i.succ j.succ) 0 (0,y) =
          2 * N y * c.gamma * K * stationMomentumRate E z w y i j +
            ((∑ l : Axis, W l y * partialD k l y) * kr i j +
            k y * (partialD (W j) i y + partialD (W i) j y)) := by
    let p : Four := (0,y)
    have hp : p ∈ S := h₀
    have hh : (H 0 p).PosDef := (hH₀ y).symm ▸ hPos y
    have ha : 0 < blockLapseSq (G 0 p) := (hA₀ y).symm ▸ sq_pos_of_pos (hBase y).2.2.1
    obtain ⟨U,hU,hu₀,_,hReg,hH,hA,hV⟩ := exists_parameterADM_patch
      (z := (0,p)) (G := fun q : ℝ × Four => G q.1 q.2) hO hp hG hSym hh ha
    have hNear := hU.mem_nhds hu₀
    have hLine : ∀ᶠ s : ℝ in 𝓝 0, (s,p) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hNear
    have hDiff {f : ℝ × Four → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
        DifferentiableAt ℝ (fun s => f (s,p)) 0 :=
      ((hf.contDiffAt hNear).comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        (by simp)
    refine ⟨fun i => ?_,fun j => ?_,fun K hK he => ?_⟩
    · exact ((parameterRate_contDiffAt ((hV i).contDiffAt hNear)).comp y
        (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
    · have hShift : HasDerivAt (fun s => ∑ i : Axis, H s p j i * V s i p) (k y * W j y) 0 := by
        have hEntry (i : Axis) : HasDerivAt (fun s => H s p j i * V s i p)
            (k y * (1 : Mat3) j i * W i y) 0 := by
          have h := (hDiff (hH j i)).hasDerivAt.fun_mul (hDiff (hV i)).hasDerivAt
          change HasDerivAt (fun s => H s p j i * V s i p)
            (_ * V 0 i p + H 0 p j i * W i y) 0 at h
          simpa only [p,hV₀,hH₀,mul_zero,zero_add,Matrix.smul_apply,smul_eq_mul] using h
        simpa [Matrix.one_apply,mul_ite,ite_mul] using
          HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hEntry i)
      apply (hasDerivAt_affine_value (D.g p 0 j.succ) (u p 0 j.succ)).unique
      apply hShift.congr_of_eventuallyEq
      filter_upwards [hLine] with s hs
      exact (congrArg (fun B : Tensor => B 0 j.succ) (hReg (s,p) hs).2.2).symm
    · have hP := (boundaryJets_contDiffOn (h := H) (N := A) (V := V) c hU hH hA hV
        (fun q hq => ⟨(hReg q hq).1.det_pos,(hReg q hq).2.1⟩)).2.2
      have hT : MatVariation (fun s => boundaryGeometricMomentum c (G s) p)
          (stationMomentumRate E z w y) := by
        have hEq : (boundaryLegendreDirection c D.g D.field (faceWardVariation D w) p).momentum =
            stationMomentumRate E z w y :=
          congrArg QG.Geometry.Hamiltonian.Direction.momentum (stationEquator_label D E hLift hRadius w y)
        rw [← hEq]
        exact fun i j => (hDiff (hP i j)).hasDerivAt
      have hTr := (momentumRay_trace (c := c) (Canonical.CarrierLabels.smoothLabels c w)
        (stationarySliceChartDirection E (energyData c z) (energyData c w)).2 y).2
      have hAeq : blockLapse (G 0 p) = N y := by
        rw [blockLapse,hA₀ y,Real.sqrt_sq (hBase y).2.2.1.le]
      have hVel := stationMomentum_velocity (x := y) (c := c) D.g u k W K _ hK he hTr
        (fun i j => ((hg i j).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))
        (fun i j => ((hu i j).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))
        (fun i j => (hH i j).contDiffAt hNear) (fun i => (hV i).contDiffAt hNear)
        (hDiff hA) (hLine.mono fun s hs => ⟨(hReg (s,p) hs).1,(hReg (s,p) hs).2.1⟩)
        hH₀ hV₀ (fun _ _ => rfl) (hBase y).2.2.2 hT
      rw [← hAeq]
      exact hVel
  exact ⟨W,fun i => contDiff_iff_contDiffAt.mpr fun y => (hAt y).1 i,
    fun y => (hAt y).2.1,fun y => (hAt y).2.2⟩

end QG.Scalar.Measurements.Stations
