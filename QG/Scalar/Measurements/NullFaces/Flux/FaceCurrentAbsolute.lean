import QG.Scalar.Integration.Charts.CurrentCovariance

/-! Absolute Jacobian covariance of the current for either null-face orientation. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Scalar.Geometry.Gauge QG.Scalar.Fields
open QG.Scalar.Integration (connectionRate connectionRate_pullMetric)
open QG.Canonical.ProperChange (RegularOn)
open private admBump_exists admBump_smul from QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum
open private boundaryFlux_vector affineMetric_pullMetric affineScalar_comp contractionFirst_transform
  contractionTrace_transform inverseMetric_transport current_germ symmetric_bumpExtension
  from QG.Scalar.Integration.Charts.CurrentCovariance

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The first-variation Lagrangian flux is a vector density
under either orientation of the fixed chart. The metric perturbation uses the same chart. -/
theorem faceWard_boundaryFlux_pullMetric_abs (c : Constants) {f : Four → Four}
    {g : Metric4} {φ : Function4} {u : Source} {q : Four}
    (hf : ContDiff ℝ 2 f) (hg : SmoothMatrix 1 g) (hu : SmoothMatrix 1 u.1)
    (hφ : ContDiff ℝ 1 φ) (hgs : ∀ y, (g y)ᵀ = g y) (hus : ∀ y, (u.1 y)ᵀ = u.1 y)
    (hJ : (jacobian f q).det ≠ 0) (hG : (g (f q)).det ≠ 0) :
    (fun a => einsteinScalarBoundaryFlux c (pullMetric f g) (φ ∘ f)
      (pullMetric f u.1, u.2 ∘ f) a q) =
      |(jacobian f q).det| • ((jacobian f q)⁻¹ *ᵥ
        (fun a => einsteinScalarBoundaryFlux c g φ u a (f q))) := by
  let J := jacobian f q
  let x := f q
  let G := g x
  let K := pullMetric f g q
  let D (i : Index) := connectionRate g u.1 i x
  let E (i : Index) := connectionRate (pullMetric f g) (pullMetric f u.1) i q
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have hK : K = Jᵀ * G * J := rfl
  have hInv : J * K⁻¹ * Jᵀ = G⁻¹ := hK ▸ inverseMetric_transport hJu hGu
  have hInvT : J * K⁻¹ᵀ * Jᵀ = G⁻¹ᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose hInv
  have hE (i : Index) : J * E i = (∑ j, J j i • D j) * J :=
    connectionRate_pullMetric hf hg hu hgs hus hJu hGu i
  have hGrad : (fun i => d4 (φ ∘ f) i q) = Jᵀ *ᵥ (fun i => d4 φ i x) := by
    ext i
    have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
    rw [d4_chain (hφ.differentiable (by decide) x) (hf₁.differentiable (by decide) q)]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, J, x]
  have hMass : massElement K = |J.det| * massElement G := by
    have hDet : -K.det = J.det ^ 2 * (-G.det) := by
      rw [hK, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    unfold massElement
    rw [hDet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hCancelled (b : Index → ℝ) : J⁻¹ *ᵥ (J *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJu, Matrix.one_mulVec]
  rw [boundaryFlux_vector c _ _ _ _ (pullMetric_symm hgs) (pullMetric_symm hus),
    boundaryFlux_vector c g φ u x hgs hus]
  let L : Index → ℝ := c.gamma⁻¹ • ((fun a => ∑ i, (E i * K⁻¹) a i) -
       K⁻¹ᵀ *ᵥ (fun i => (E i).trace)) - u.2 x • (K⁻¹ *ᵥ (fun i => d4 (φ ∘ f) i q))
  let R : Index → ℝ := c.gamma⁻¹ • ((fun a => ∑ i, (D i * G⁻¹) a i) -
       G⁻¹ᵀ *ᵥ (fun i => (D i).trace)) - u.2 x • (G⁻¹ *ᵥ (fun i => d4 φ i x))
  change massElement K • L = |J.det| • (J⁻¹ *ᵥ (massElement G • R))
  have hTr : J *ᵥ (K⁻¹ᵀ *ᵥ (fun i => (E i).trace)) = G⁻¹ᵀ *ᵥ (fun i => (D i).trace) := by
    rw [contractionTrace_transform hJu hE, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hInvT]
  have hGr : J *ᵥ (K⁻¹ *ᵥ (fun i => d4 (φ ∘ f) i q)) = G⁻¹ *ᵥ (fun i => d4 φ i x) := by
    rw [hGrad, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hInv]
  have hLR : J *ᵥ L = R := by
    simp only [L, R, Matrix.mulVec_sub, Matrix.mulVec_smul, contractionFirst_transform hInv hE, hTr, hGr]
  have hSub := congrArg (fun b : Index → ℝ => J⁻¹ *ᵥ b) hLR
  change J⁻¹ *ᵥ (J *ᵥ L) = J⁻¹ *ᵥ R at hSub
  rw [hCancelled] at hSub
  rw [hMass, mul_smul, hSub, Matrix.mulVec_smul]

/-- The covariant current of two affine directions transforms as a
vector density with absolute Jacobian. Holding the chart fixed commutes with their variation. -/
theorem faceWard_current_pullMetric_abs (c : Constants) {f : Four → Four}
    {g : Metric4} {φ : Function4} {u v : Source} {q : Four}
    (hf : ContDiff ℝ 2 f) (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hu : ∀ i j, ContDiff ℝ ∞ (fun x => u.1 x i j))
    (hv : ∀ i j, ContDiff ℝ ∞ (fun x => v.1 x i j))
    (hφ : ContDiff ℝ ∞ φ) (huφ : ContDiff ℝ ∞ u.2)
    (hvφ : ContDiff ℝ ∞ v.2) (hgs : ∀ y, (g y)ᵀ = g y)
    (hus : ∀ y, (u.1 y)ᵀ = u.1 y) (hvs : ∀ y, (v.1 y)ᵀ = v.1 y)
    (hJ : (jacobian f q).det ≠ 0) (hG : (g (f q)).det < 0) :
    (fun a => einsteinScalarLagrangeCurrent c (pullMetric f g) (φ ∘ f)
      (pullMetric f u.1, u.2 ∘ f) (pullMetric f v.1, v.2 ∘ f) a q) =
      |(jacobian f q).det| • ((jacobian f q)⁻¹ *ᵥ
        (fun a => einsteinScalarLagrangeCurrent c g φ u v a (f q))) := by
  let J := jacobian f q
  let x := f q
  have hOne : (1 : ℕ∞) ≤ ∞ := by simp
  have hg₁ : SmoothMatrix 1 g := fun i j => (hg i j).of_le hOne
  have hu₁ : SmoothMatrix 1 u.1 := fun i j => (hu i j).of_le hOne
  have hv₁ : SmoothMatrix 1 v.1 := fun i j => (hv i j).of_le hOne
  have hDet : Continuous (fun y => (g y).det) := by
    simp only [Matrix.det_apply']
    exact continuous_finsetSum _ fun σ _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => (hg (σ i) i).continuous)
  have hPull (U V : Source) (hU : SmoothMatrix 1 U.1) (hV : SmoothMatrix 1 V.1)
      (hUφ : ContDiff ℝ 1 U.2) (hUs : ∀ y, (U.1 y)ᵀ = U.1 y)
      (hVs : ∀ y, (V.1 y)ᵀ = V.1 y) (a : Index) :
      (fun t : ℝ => einsteinScalarBoundaryFlux c
        (affineMetric (pullMetric f g) (pullMetric f U.1) t)
        (affineScalar (φ ∘ f) (U.2 ∘ f) t) (pullMetric f V.1, V.2 ∘ f) a q)
      =ᶠ[𝓝 0] fun t => |J.det| * ∑ j, J⁻¹ a j *
        einsteinScalarBoundaryFlux c (affineMetric g U.1 t) (affineScalar φ U.2 t) V j x := by
    have hCont : Continuous (fun t : ℝ => (affineMetric g U.1 t x).det) := by
      exact (continuous_iff_continuousAt.mpr fun _ =>
        (QG.Scalar.Geometry.ADM.det_differentiable _).continuousAt).comp
          (continuous_const.add (continuous_id.smul continuous_const))
    have hNonzero : ∀ᶠ t in 𝓝 (0 : ℝ), (affineMetric g U.1 t x).det ≠ 0 := by
      apply hCont.continuousAt.eventually (isOpen_ne.mem_nhds ?_)
      simpa only [mem_ofPred_eq, affineMetric_zero, x] using hG.ne
    filter_upwards [hNonzero] with t ht
    have hM : SmoothMatrix 1 (affineMetric g U.1 t) :=
      fun i j => (hg₁ i j).add (contDiff_const.mul (hU i j))
    have hScalar : ContDiff ℝ 1 (affineScalar φ U.2 t) := (hφ.of_le hOne).add (contDiff_const.mul hUφ)
    have hSym (y : Four) : (affineMetric g U.1 t y)ᵀ = affineMetric g U.1 t y := by
      simp only [affineMetric, Matrix.transpose_add, Matrix.transpose_smul, hgs, hUs]
    have h := congrFun (faceWard_boundaryFlux_pullMetric_abs c hf hM hV hScalar hSym hVs hJ ht) a
    simpa only [affineMetric_pullMetric, affineScalar_comp, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, J, x] using h
  ext a
  dsimp only [einsteinScalarLagrangeCurrent]
  rw [(hPull u v hu₁ hv₁ (huφ.of_le hOne) hus hvs a).deriv_eq,
    (hPull v u hv₁ hu₁ (hvφ.of_le hOne) hvs hus a).deriv_eq]
  let BU (t : ℝ) (j : Index) := einsteinScalarBoundaryFlux c (affineMetric g u.1 t)
    (affineScalar φ u.2 t) v j x
  let BV (t : ℝ) (j : Index) := einsteinScalarBoundaryFlux c (affineMetric g v.1 t)
    (affineScalar φ v.2 t) u j x
  change deriv (fun t => |J.det| * ∑ j, J⁻¹ a j * BU t j) 0 -
    deriv (fun t => |J.det| * ∑ j, J⁻¹ a j * BV t j) 0 =
      |J.det| * ∑ j, J⁻¹ a j * (deriv (fun t => BU t j) 0 - deriv (fun t => BV t j) 0)
  have hDiff (U V : Source) (hU : ∀ i j, ContDiff ℝ ∞ (fun x => U.1 x i j))
      (hV : ∀ i j, ContDiff ℝ ∞ (fun x => V.1 x i j))
      (hUφ : ContDiff ℝ ∞ U.2) (hVφ : ContDiff ℝ ∞ V.2) (j : Index) :
      DifferentiableAt ℝ (fun t => einsteinScalarBoundaryFlux c (affineMetric g U.1 t)
        (affineScalar φ U.2 t) V j x) 0 := by
    let S := (fun y => (g y).det) ⁻¹' Iio 0
    obtain ⟨O, hO, hBase, hB⟩ := einsteinScalarBoundaryFlux_parameter_smooth
      (c := c) (S := S) (isOpen_Iio.preimage hDet)
      (fun i j => (hg i j).contDiffOn) (fun _ h => h) hφ.contDiffOn
      (fun i j => (hU i j).contDiffOn) hUφ.contDiffOn
      (fun i j => (hV i j).contDiffOn) hVφ.contDiffOn j
    have hc := (hB.contDiffAt (hO.mem_nhds (hBase x hG))).comp 0
      ((contDiff_id.prodMk (contDiff_const (c := x))).contDiffAt)
    exact hc.differentiableAt (by simp)
  have hDer (B : ℝ → Index → ℝ) (hB : ∀ j, DifferentiableAt ℝ (fun t => B t j) 0) :
      deriv (fun t => |J.det| * ∑ j, J⁻¹ a j * B t j) 0 =
        |J.det| * ∑ j, J⁻¹ a j * deriv (fun t => B t j) 0 :=
    ((HasDerivAt.fun_sum fun j _ => (hB j).hasDerivAt.const_mul (J⁻¹ a j)).const_mul |J.det|).deriv
  rw [hDer BU (hDiff u v hu hv huφ hvφ), hDer BV (hDiff v u hv hu hvφ huφ)]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [mul_sub, BU, BV]

/-- The Lagrange density transformation only needs the original regular
open patch, the fixed chart germ, and two smooth symmetric directions. -/
theorem faceWard_current_pullMetric_on_abs (c : Constants) {f : Four → Four}
    {Z : Development} {U V : Source} {O S : Set Four} {q : Four}
    (hO : IsOpen O) (hS : IsOpen S) (hq : q ∈ O) (hx : f q ∈ S)
    (hf : ContDiffOn ℝ 2 f O) (hZ : RegularOn Z S)
    (hU : ∀ i j, ContDiffOn ℝ ∞ (fun x => U.1 x i j) S)
    (hV : ∀ i j, ContDiffOn ℝ ∞ (fun x => V.1 x i j) S)
    (hUφ : ContDiffOn ℝ ∞ U.2 S) (hVφ : ContDiffOn ℝ ∞ V.2 S)
    (hUs : ∀ x ∈ S, (U.1 x).IsSymm) (hVs : ∀ x ∈ S, (V.1 x).IsSymm)
    (hJ : (jacobian f q).det ≠ 0) :
    (fun a => einsteinScalarLagrangeCurrent c (pullMetric f Z.1) (Z.2 ∘ f)
      (pullMetric f U.1, U.2 ∘ f) (pullMetric f V.1, V.2 ∘ f) a q) =
      |(jacobian f q).det| • ((jacobian f q)⁻¹ *ᵥ
        (fun a => einsteinScalarLagrangeCurrent c Z.1 Z.2 U V a (f q))) := by
  obtain ⟨b, hb⟩ := admBump_exists hO hq
  obtain ⟨d, hd⟩ := admBump_exists hS hx
  let F : Four → Four := fun y => b y • f y
  let g : Metric4 := fun y => d y • Z.1 y
  let φ : Function4 := fun y => d y • Z.2 y
  let U' : Source := (fun y => d y • U.1 y, fun y => d y • U.2 y)
  let V' : Source := (fun y => d y • V.1 y, fun y => d y • V.2 y)
  have hFC : ContDiff ℝ 2 F := admBump_smul hO hf b hb
  have hgc (i j : Index) : ContDiff ℝ ∞ (fun y => g y i j) :=
    admBump_smul hS (contDiffOn_infty.mpr fun n => hZ.metric i j n) d hd
  have hφc : ContDiff ℝ ∞ φ := admBump_smul hS (contDiffOn_infty.mpr hZ.scalar) d hd
  have hUc (i j : Index) : ContDiff ℝ ∞ (fun y => U'.1 y i j) := admBump_smul hS (hU i j) d hd
  have hVc (i j : Index) : ContDiff ℝ ∞ (fun y => V'.1 y i j) := admBump_smul hS (hV i j) d hd
  have hUφc : ContDiff ℝ ∞ U'.2 := admBump_smul hS hUφ d hd
  have hVφc : ContDiff ℝ ∞ V'.2 := admBump_smul hS hVφ d hd
  have hgs : ∀ y, (g y)ᵀ = g y := symmetric_bumpExtension d hd fun y hy => (hZ.signature y hy).1.eq
  have hU's : ∀ y, (U'.1 y)ᵀ = U'.1 y := symmetric_bumpExtension d hd fun y hy => (hUs y hy).eq
  have hV's : ∀ y, (V'.1 y)ᵀ = V'.1 y := symmetric_bumpExtension d hd fun y hy => (hVs y hy).eq
  have hFe : F =ᶠ[𝓝 q] f := b.eventuallyEq_one.mono fun y hy => by simp [F, hy]
  have hJg : jacobian F =ᶠ[𝓝 q] jacobian f := hFe.fderiv.fun_comp matrixOf
  have hF₀ : F q = f q := hFe.eq_of_nhds
  have hFx : Tendsto F (𝓝 q) (𝓝 (f q)) := hF₀ ▸ hFC.continuous.continuousAt
  have he {E : Type} [MulAction ℝ E] (G : Four → E) :
      (fun y => d y • G y) =ᶠ[𝓝 (f q)] G := d.eventuallyEq_one.mono fun y hy => by
        change (d y : ℝ) = 1 at hy
        simp only [hy, one_smul]
  have hComp {E : Type} {A B : Four → E} (he : A =ᶠ[𝓝 (f q)] B) : A ∘ F =ᶠ[𝓝 q] B ∘ f :=
    (he.comp_tendsto hFx).trans (hFe.fun_comp B)
  have hPull {A B : Metric4} (he : A =ᶠ[𝓝 (f q)] B) : pullMetric F A =ᶠ[𝓝 q] pullMetric f B := by
    filter_upwards [hJg, hComp he] with y hD hA
    change A (F y) = B (f y) at hA
    simp only [pullMetric, hD, hA]
  have hGe : g =ᶠ[𝓝 (f q)] Z.1 := he Z.1
  have hDet : (g (F q)).det < 0 := by rw [hF₀, hGe.eq_of_nhds]; exact (hZ.signature _ hx).2.2
  have h := faceWard_current_pullMetric_abs c hFC hgc hUc hVc hφc hUφc hVφc
    hgs hU's hV's (hJg.eq_of_nhds ▸ hJ) hDet
  rw [hJg.eq_of_nhds, hF₀, current_germ (he Z.1) (he Z.2) ⟨he U.1, he U.2⟩ ⟨he V.1, he V.2⟩] at h
  exact (current_germ (hPull (he Z.1)) (hComp (he Z.2))
    ⟨hPull (he U.1), hComp (he U.2)⟩ ⟨hPull (he V.1), hComp (he V.2)⟩).symm.trans h

/-- Read the actual normal component of the transformed spacetime
density when the original date and radius depend only on the new
transverse and areal coordinates. The angular rows are unrestricted. -/
theorem faceWard_transverse_normalComponent
    (J : Tensor) (hJ : J.det ≠ 0) (j : Index → ℝ)
    {tN tR rN rR : ℝ} (hΔ : tN*rR-rN*tR ≠ 0)
    (htN : J 0 0 = tN) (htR : J 0 1 = tR)
    (hrN : J 1 0 = rN) (hrR : J 1 1 = rR)
    (ht₂ : J 0 2 = 0) (ht₃ : J 0 3 = 0)
    (hr₂ : J 1 2 = 0) (hr₃ : J 1 3 = 0) :
    (|J.det| • (J⁻¹ *ᵥ j)) 0 =
      (|J.det|/(tN*rR-rN*tR)) * (rR*j 0-tR*j 1) := by
  let Δ := tN*rR-rN*tR
  let w : Index → ℝ := ![rR/Δ, -tR/Δ, 0, 0]
  have hRow : w ᵥ* J = Pi.single 0 1 := by
    funext i
    fin_cases i <;> simp [w, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      htN, htR, hrN, hrR, ht₂, ht₃, hr₂, hr₃, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Pi.single]
    all_goals dsimp only [Δ]
    case «0» =>
      calc
        _ = (tN*rR-rN*tR)/(tN*rR-rN*tR) := by ring
        _ = 1 := div_self hΔ
    all_goals ring
  have hInv : w = J⁻¹.row 0 := by
    calc
      w = w ᵥ* (J * J⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ), Matrix.vecMul_one]
      _ = J⁻¹.row 0 := by rw [← Matrix.vecMul_vecMul, hRow, Matrix.single_one_vecMul]
  have hEntry (i : Index) : J⁻¹ 0 i = w i := (congrFun hInv i).symm
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hEntry, Fin.sum_univ_four]
  simp [w, Δ, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  ring

end QG.Scalar.Laboratory
