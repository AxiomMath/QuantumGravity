import QG.Scalar.Geometry.ForwardRates.ForwardWeakSpatialSlope
import QG.Scalar.Geometry.ForwardRates.ForwardSlabContinuity

/-! Weak time derivatives of the physical tensor configuration and momentum rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open private contDiffOn_timeDeriv_of_joint from QG.Scalar.Geometry.MassVariation.MassRayMixed
open private forward_momentum_joint from QG.Scalar.Geometry.ForwardRates.ForwardTensorMomentumTime
open private physical_vectorGradient_mem physical_longitudinalL2 from
  QG.Scalar.Geometry.Radial.Evolution.RadialLongitudinalGradient
open private radialLongitudinal_memLp from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumStability

set_option maxHeartbeats 1200000

private theorem tested_tensor_time_derivative {I K : Set ℝ} {t C : ℝ}
    (hI : IsOpen I) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hKI : K ⊆ I) (ht : K ∈ 𝓝 t) {F D : ℝ → Metric3}
    (hSmooth : ∀ i j, ContDiffOn ℝ 1 (fun p : ℝ × Space3 => F p.1 p.2 i j) (I ×ˢ univ))
    (hDer : ∀ s ∈ I, ∀ x i j, HasDerivAt (fun r => F r x i j) (D s x i j) s)
    (hC : 0 ≤ C)
    (hRate : ∀ s ∈ K, ∀ i j, MemLp (fun x => D s x i j) 2 volume ∧
      lpNorm (fun x => D s x i j) 2 volume ≤ C)
    (U : ℝ → TensorL2)
    (hU : ∀ s ∈ K, ∀ i j, ⇑(U s (i,j)) =ᵐ[volume] fun x => F s x i j)
    (L : TensorL2 →L[ℝ] ℝ) :
    HasDerivAt (fun s => L (U s))
      (L (spatialTensorL2 (D t) (fun i j => (hRate t (mem_of_mem_nhds ht) i j).1))) t := by
  let DT := spatialTensorL2 (D t) (fun i j => (hRate t (mem_of_mem_nhds ht) i j).1)
  let v : TensorL2 := (InnerProductSpace.toDual ℝ TensorL2).symm L
  have hTest (w : TensorL2) : L w = ∑ p : Axis × Axis, ⟪v p, w p⟫_ℝ := by
    rw [← show ⟪v,w⟫_ℝ = L w from InnerProductSpace.toDual_symm_apply, PiLp.inner_apply]
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hSlope (s : ℝ) : slope (fun r => L (U r)) t s = L (slope U t s) := by
    simp only [slope_def_module, map_smul, map_sub]
  change Tendsto (fun s => slope (fun r => L (U r)) t s) _ (𝓝 (L DT))
  simp_rw [hSlope, hTest]
  apply tendsto_finsetSum
  rintro ⟨i,j⟩ _
  let Fij : ℝ → Function3 := fun s x => F s x i j
  let Dij : ℝ → Function3 := fun s x => D s x i j
  have hSmooth' : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1)
      (fun p : ℝ × Space3 => Fij p.1 p.2) (I ×ˢ univ) := by
    simpa only [zero_add] using hSmooth i j
  have hCont : ContinuousOn (fun p : ℝ × Space3 => Dij p.1 p.2) (K ×ˢ univ) := by
    apply ((contDiffOn_timeDeriv_of_joint hI (n := 0) hSmooth').continuousOn.mono
      (Set.prod_mono hKI (fun _ hx => hx))).congr
    exact fun p hp => (hDer p.1 (hKI hp.1) p.2 i j).deriv.symm
  refine forward_l2_tested_time_slope hK hConv ht
    (F := Fij) (D := Dij) (fun s hs x => hDer s (hKI hs) x i j) hCont hC
    (fun s hs => hRate s hs i j)
    (fun s => (slope U t s) (i,j)) ?_ (innerSL ℝ (v (i,j)))
  filter_upwards [nhdsWithin_le_nhds ht] with s hs
  have hsRep := hU s hs i j
  have htRep := hU t (mem_of_mem_nhds ht) i j
  rw [slope_def_module, PiLp.smul_apply, PiLp.sub_apply]
  filter_upwards [Lp.coeFn_smul (s-t)⁻¹ (U s (i,j) - U t (i,j)),
    Lp.coeFn_sub (U s (i,j)) (U t (i,j)), hsRep, htRep] with x hMul hSub hsx htx
  rw [slope_def_module]
  simp only [hMul, hSub, hsx, htx, Pi.smul_apply, Pi.sub_apply, Fij]

private theorem forward_project_native_momentum {I : Set ℝ}
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {s : ℝ} (hs : s ∈ I) (U : TensorL2)
    (hU : ∀ i j, ⇑(U (i,j)) =ᵐ[volume] velocity (f s) (tt i j)) :
    ∃ V : TensorL2, (∀ i j, ⇑(V (i,j)) =ᵐ[volume]
        fun x => spatialMomentum units (f s) (solve s (f s)) x i j) ∧
      units.kappa • spatialTT.starProjection V = U := by
  let a := solve s (f s)
  let Y := a.1.2
  let F : Metric3 := fun x => Matrix.of fun i j => units.kappa⁻¹ * velocity (f s) (tt i j) x
  have hF : SpatialTT F := velocity_spatialTT (hSlab.2 s hs).1.1 units.kappa⁻¹
  let P := spatialTensorL2 F hF.squareIntegrable
  have hYreg (j : Axis) :=
    (hSlab.2 s hs).2.1.regular (Y j) (auxiliarySlot_mem a (false, some j))
  have hY₆ (j : Axis) :=
    (hSlab.2 s hs).2.1.dirichlet (Y j) (auxiliarySlot_mem a (false, some j))
  have hGrad (j i : Axis) : MemLp (partialD (Y j) i) 2 volume := (hYreg j).2.2 i
  let G := spatialTensorL2 (fun x => Matrix.of fun i j => partialD (Y j) i x)
    (fun i j => hGrad j i)
  have hG : G ∈ gradientSpace := physical_vectorGradient_mem Y (fun j n => (hYreg j).1 n) hY₆ hGrad
  refine ⟨P + longitudinalL2 G, ?_, ?_⟩
  · intro i j
    rw [physical_longitudinalL2 Y hGrad, PiLp.add_apply]
    let A := spatialTensorL2 (radialLongitudinal Y) (radialLongitudinal_memLp hGrad)
    change ⇑(P (i,j) + A (i,j)) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_add (P (i,j)) (A (i,j)), spatialTensorL2_ae hF.squareIntegrable i j,
      spatialTensorL2_ae (radialLongitudinal_memLp hGrad) i j] with x hAdd hP hA
    change (P (i,j) : Function3) x = F x i j at hP
    change (A (i,j) : Function3) x = radialLongitudinal Y x i j at hA
    rw [hAdd, Pi.add_apply, hP, hA]
    simp only [F, Matrix.of_apply, spatialMomentum, radialLongitudinal, Y, a]
    ring
  · rw [projectTT_split (spatialTensorL2_weakTT hF) hG rfl]
    apply PiLp.ext
    rintro ⟨i,j⟩
    rw [PiLp.smul_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul units.kappa (P (i,j)), spatialTensorL2_ae hF.squareIntegrable i j,
      hU i j] with x hsm hP hUx
    change (P (i,j) : Function3) x = F x i j at hP
    change ((units.kappa • P (i,j) : RadialLinearL2) : Function3) x = _
    simp only [hsm, Pi.smul_apply, smul_eq_mul, hP, hUx, F, Matrix.of_apply, ← mul_assoc,
      mul_inv_cancel₀ (kappa_pos units).ne', one_mul]

private theorem forward_position_gradient_spatialTT {y : Amp} (hy : SmoothEnergy y) (k : Axis) :
    SpatialTT (fun x => Matrix.of fun i j => partialD (position y (tt i j)) k x) := by
  have hPos (i j : Axis) := position_smooth_order hy (tt i j)
  have hGrad (i j : Axis) := partialD_smooth (m := 1) (hPos i j 2) k
  refine ⟨hGrad, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact (radial_position_word_l2 (m := 6) [k] (by simp) (by simp) hy (tt i j)).1
  · intro x
    exact Matrix.IsSymm.ext fun i j =>
      congrFun (congrArg (fun q => partialD q k) (Energy.tensor_fields_symm hy j i).1) x
  · intro x
    exact (free_transverse hy).1 k x
  · intro j x
    change (∑ i, partialD (partialD (position y (tt i j)) k) i x) = 0
    have swap (i : Axis) :
        partialD (partialD (position y (tt i j)) k) i =
          partialD (partialD (position y (tt i j)) i) k :=
      partialD_comm (hPos i j 2) k i
    simp_rw [swap]
    rw [← partialD_sum Finset.univ
      (fun i _ => ((partialD_smooth (m := 1) (hPos i j 2) i).differentiable one_ne_zero x)) k]
    have hz : (fun w => ∑ i, partialD (position y (tt i j)) i w) = 0 :=
      funext fun w => (free_transverse hy).2.1 j w
    rw [hz]
    simp [partialD]

private theorem forward_project_trace_l2 (b : Function3) (hb : MemLp b 2 volume) :
    spatialTT.starProjection (spatialTensorL2 (fun x => Matrix.of fun i j => b x * kr i j)
      (fun i j => hb.mul_const (kr i j))) = 0 := by
  rw [← map_zero spatialTT.starProjection]
  apply projectTT_eq_of_compact_tests
  intro q _
  let A : Metric3 := fun x => Matrix.of fun i j => b x * kr i j
  have hA (i j : Axis) : MemLp (fun x => A x i j) 2 volume := hb.mul_const (kr i j)
  change ⟪spatialTensorL2 A hA, tensorL2 q.val⟫_ℝ = _
  rw [spatialTensorL2_inner hA q, inner_zero_left]
  rw [← integral_zero Space3 ℝ (μ := volume)]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  have hTrace : ∑ i, q.val i i x = 0 := by
    simpa only [_root_.sum_apply, FunLike.coe_zero, Pi.zero_apply] using
      congrArg (fun f : Test => f x) (tt_trace q)
  simp only [A, dot3, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  have hTerms (i : Axis) : (∑ j : Axis, kr i j * q.val i j x) = q.val i i x := by
    simp [kr, ite_mul]
  simp only [hTerms, hTrace, mul_zero]

private theorem forward_project_native_gradient {I : Set ℝ}
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {s : ℝ} (hs : s ∈ I) (k : Axis) (U : TensorL2)
    (hU : ∀ i j, ⇑(U (i,j)) =ᵐ[volume] partialD (position (f s) (tt i j)) k) :
    ∃ V : TensorL2, (∀ i j, ⇑(V (i,j)) =ᵐ[volume] partialD
        (fun x => units.kappa⁻¹ * spatialMetric units (f s) (solve s (f s)) x i j) k) ∧
      spatialTT.starProjection V = U := by
  let a := solve s (f s)
  let b := a.1.1
  let B : Function3 := fun x => units.kappa⁻¹ * partialD b k x
  have hBreg := (hSlab.2 s hs).2.1.regular b (auxiliarySlot_mem a (false,none))
  have hB : MemLp B 2 volume := (hBreg.2.2 k).const_mul units.kappa⁻¹
  let A := spatialTensorL2 (fun x => Matrix.of fun i j => B x * kr i j)
    (fun i j => hB.mul_const (kr i j))
  have hy := (hSlab.2 s hs).1.1
  have hFree := forward_position_gradient_spatialTT hy k
  have hUTT : U ∈ spatialTT := by
    have he : U = spatialTensorL2 _ hFree.squareIntegrable := by
      apply PiLp.ext
      rintro ⟨i,j⟩
      exact Lp.ext ((hU i j).trans (spatialTensorL2_ae hFree.squareIntegrable i j).symm)
    rw [he]
    exact spatialTensorL2_weakTT hFree
  refine ⟨U + A, ?_, by
    rw [map_add, forward_project_trace_l2 B hB, Submodule.starProjection_eq_self_iff.mpr hUTT, add_zero]⟩
  intro i j
  rw [PiLp.add_apply]
  filter_upwards [Lp.coeFn_add (U (i,j)) (A (i,j)), hU i j,
    spatialTensorL2_ae (fun i j => hB.mul_const (kr i j)) i j] with x hAdd hUX hA
  change (A (i,j) : Function3) x = B x * kr i j at hA
  let Q := position (f s) (tt i j)
  rw [show (fun x => units.kappa⁻¹ * spatialMetric units (f s) (solve s (f s)) x i j) =
      (fun x => units.kappa⁻¹ * kr i j * (1 + b x)) + Q from by
    funext x
    simp only [spatialMetric, Matrix.of_apply, Pi.add_apply, Q, b, a]
    rw [mul_add, ← mul_assoc units.kappa⁻¹ units.kappa, inv_mul_cancel₀ (kappa_pos units).ne', one_mul]
    ring]
  rw [hAdd, Pi.add_apply, hUX, hA]
  have hb := ((hBreg.1 1).differentiable one_ne_zero x)
  have hQ : DifferentiableAt ℝ Q x :=
    ((position_smooth_order hy (tt i j) 1).differentiable one_ne_zero x)
  have hLeft : DifferentiableAt ℝ (fun z => units.kappa⁻¹ * kr i j * (1 + b z)) x :=
    (hb.const_add 1).const_mul _
  unfold partialD
  rw [fderiv_add hLeft hQ]
  change _ =
    fderiv ℝ (fun z => units.kappa⁻¹ * kr i j * (1 + b z)) x (axis k) +
      fderiv ℝ Q x (axis k)
  rw [fderiv_const_mul (hb.const_add 1), fderiv_const_add]
  simp only [_root_.smul_apply, smul_eq_mul, B, partialD, Q]
  ring

/-- Every continuous linear test of the free tensor configuration-gradient
curve differentiates to the test of the flat TT projection of the full
scaled ADM metric-gradient rate. -/
theorem radial_forward_slab_tensor_native_gradient_tested_derivative
    {I K : Set ℝ} (hI : IsOpen I) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hKI : K ⊆ I) {t C : ℝ} (ht : K ∈ 𝓝 t)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    (k : Axis) (hC : 0 ≤ C)
    (hBound : ∀ s ∈ K, ∀ i j, MemLp (forwardTensorNativeGradient f solve s i j k) 2 volume ∧
      lpNorm (forwardTensorNativeGradient f solve s i j k) 2 volume ≤ C)
    (U : ℝ → TensorL2)
    (hU : ∀ s ∈ K, ∀ i j, ⇑(U s (i,j)) =ᵐ[volume] partialD (position (f s) (tt i j)) k)
    (L : TensorL2 →L[ℝ] ℝ) :
    HasDerivAt (fun s => L (U s))
      (L (spatialTT.starProjection (spatialTensorL2 (fun x => Matrix.of fun i j =>
        forwardTensorNativeGradient f solve t i j k x)
        (fun i j => (hBound t (mem_of_mem_nhds ht) i j).1)))) t := by
  classical
  let H (s : ℝ) (i j : Axis) : Function3 :=
    fun x => units.kappa⁻¹ * spatialMetric units (f s) (solve s (f s)) x i j
  let F (s : ℝ) : Metric3 := fun x => Matrix.of fun i j => partialD (H s i j) k x
  let D (s : ℝ) : Metric3 := fun x => Matrix.of fun i j => forwardTensorNativeGradient f solve s i j k x
  have hAux : ContDiffOn ℝ 2 (fun p : ℝ × Space3 => (solve p.1 (f p.1)).1.1 p.2)
      (I ×ˢ univ) := by
    obtain ⟨i,hi⟩ := coordinateSlot_surjective (false, none)
    simpa only [← auxiliarySlot_coordinateSlot, hi, auxiliarySlot, Nat.cast_ofNat] using
      (hSlab.1 2).2.1 i.val
  have hMetric (i j : Axis) : ContDiffOn ℝ 2 (fun p : ℝ × Space3 => H p.1 i j p.2)
      (I ×ˢ univ) := by
    have hPos : ContDiffOn ℝ 2 (fun p : ℝ × Space3 => position (f p.1) (tt i j) p.2)
        (I ×ˢ univ) := by
      simpa using ((hSlab.1 2).2.2 (tt i j)).1
    simp only [H, spatialMetric, Matrix.of_apply]
    exact contDiffOn_const.mul (((contDiffOn_const.add hAux).mul contDiffOn_const).add
      (contDiffOn_const.mul hPos))
  choose V hV hP using fun s (hs : s ∈ K) => forward_project_native_gradient hSlab (hKI hs)
    k (U s) (hU s hs)
  let W (s : ℝ) : TensorL2 := if hs : s ∈ K then V s hs else 0
  have hW (s : ℝ) (hs : s ∈ K) (i j : Axis) : ⇑(W s (i,j)) =ᵐ[volume] fun x => F s x i j := by
    simpa only [W, dite_eq_left hs, F, Matrix.of_apply] using hV s hs i j
  have hF (i j : Axis) : ContDiffOn ℝ 1 (fun p : ℝ × Space3 => F p.1 p.2 i j)
      (I ×ˢ univ) := by
    have hMetric' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (fun p : ℝ × Space3 => H p.1 i j p.2)
        (I ×ˢ univ) := by
      convert hMetric i j using 1; norm_num
    simpa only [F, Matrix.of_apply, Nat.cast_one] using
      contDiffOn_partialD_of_joint hI (n := 1) hMetric' k
  have hD (s : ℝ) (hs : s ∈ I) (x : Space3) (i j : Axis) :
      HasDerivAt (fun r => F r x i j) (D s x i j) s := by
    have he : (fun z => deriv (fun r => H r i j z) s) =
        (fun z => units.kappa⁻¹ *
          (Hamiltonian.generator units (Energy.data (f s)) (Energy.potentials (solve s (f s)))
            (1 + (solve s (f s)).2.1) (solve s (f s)).2.2 z).metric i j) :=
      funext fun z => ((((hSlab.2 s hs).2.2.2 z).1.1 i j).1.const_mul units.kappa⁻¹).deriv
    have hd := hasDerivAt_partialD_of_joint_contDiff hI (hMetric i j) hs x k
    rwa [he] at hd
  have hd := tested_tensor_time_derivative hI hK hConv hKI ht hF hD hC hBound W hW
    (L ∘L spatialTT.starProjection)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [ht] with s hs
  change L (U s) = L (spatialTT.starProjection (W s))
  exact congrArg L (by simpa only [W, dite_eq_left hs] using (hP s hs).symm)

/-- Every continuous linear test of the physical tensor momentum curve
differentiates to the test of the flat TT projection of the ADM momentum rate. -/
theorem radial_forward_slab_tensor_momentum_tested_derivative
    {I K : Set ℝ} (hI : IsOpen I) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hKI : K ⊆ I) {t C : ℝ} (ht : K ∈ 𝓝 t)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    (hC : 0 ≤ C)
    (hBound : ∀ s ∈ K, ∀ i j, MemLp (forwardTensorMomentumRate f solve s i j) 2 volume ∧
      lpNorm (forwardTensorMomentumRate f solve s i j) 2 volume ≤ C)
    (U : ℝ → TensorL2)
    (hU : ∀ s ∈ K, ∀ i j, ⇑(U s (i,j)) =ᵐ[volume] velocity (f s) (tt i j))
    (L : TensorL2 →L[ℝ] ℝ) :
    HasDerivAt (fun s => L (U s))
      (L (units.kappa • spatialTT.starProjection (spatialTensorL2 (fun x => Matrix.of fun i j =>
        forwardTensorMomentumRate f solve t i j x)
        (fun i j => (hBound t (mem_of_mem_nhds ht) i j).1)))) t := by
  classical
  let F (s : ℝ) := spatialMomentum units (f s) (solve s (f s))
  let D (s : ℝ) : Metric3 := fun x => Matrix.of fun i j => forwardTensorMomentumRate f solve s i j x
  choose V hV hP using fun s (hs : s ∈ K) => forward_project_native_momentum hSlab (hKI hs)
    (U s) (hU s hs)
  let W (s : ℝ) : TensorL2 := if hs : s ∈ K then V s hs else 0
  let T : TensorL2 →L[ℝ] TensorL2 := units.kappa • spatialTT.starProjection
  have hW (s : ℝ) (hs : s ∈ K) (i j : Axis) :
      ⇑(W s (i,j)) =ᵐ[volume] fun x => F s x i j := by
    simpa only [W, dite_eq_left hs] using hV s hs i j
  have hd := tested_tensor_time_derivative hI hK hConv hKI ht (F := F) (D := D)
    (forward_momentum_joint hI hSlab) (fun s hs x i j => by
      simpa only [F, D, Matrix.of_apply, forwardTensorMomentumRate, Energy.momentum_data] using
        (((hSlab.2 s hs).2.2.2 x).1.1 i j).2) hC hBound W hW (L ∘L T)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [ht] with s hs
  change L (U s) = L (T (W s))
  exact congrArg L (by simpa only [W, dite_eq_left hs, T, _root_.smul_apply] using (hP s hs).symm)

end QG.Scalar.Geometry.Dirichlet
