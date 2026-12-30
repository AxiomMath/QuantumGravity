import QG.Scalar.Measurements.Area.Focusing.AreaFocusingDividedLaunch
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingPhysicalGram
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadiusOptics

/-! Consume the actual angular Jacobi matrices in the physical affine chart. -/

noncomputable section

open Filter Metric Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Geometry (MatVariation)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private jacobiPath_hasDerivAt from QG.Scalar.Measurements.Area.Focusing.AreaFocusingDividedLaunch
open private variation_shift from QG.Scalar.Measurements.Area.Focusing.AreaFocusingOriginalJacobiPath
open private shape_at_positive_radius from QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation

/-- The trace expansion relation on the affine date itself, obtained from
the actual projected Jacobi matrix of the same rays and the same launch. -/
theorem OriginalJacobiPath.opticalExpansion {g : Metric4} {U W : Rays} {I : Set ℝ}
    (n : Angle) (J : OriginalJacobiPath g U W n.val I) (hI : IsOpen I) {t : ℝ}
    (ht : t ∈ I) (hDet : 0 < (J.M t).det)
    (hSym : ∀ s ∈ I, (g (U n.val s)).IsSymm)
    (hU : HasDerivAt (U n.val) (W n.val t) t) :
    OriginalOpticalExpansion g U n.val t := by
  let P := Project n.val
  let C := shape g U n.val
  let R (s : ℝ) := Real.sqrt (radiusSq g U s n.val)
  have hM := J.first t ht
  have hMC := (jacobiPath_hasDerivAt hM).continuousAt
  have hDetC := (continuous_id.matrix_det : Continuous (Matrix.det : Mat3 → ℝ)).continuousAt.comp hMC
  have hPos : ∀ᶠ s in 𝓝 t, 0 < (J.M s).det :=
    continuousAt_const.eventually_lt hDetC hDet
  have hN : ∀ᶠ s in 𝓝 t, s ∈ I := hI.mem_nhds ht
  have hRadius : ∀ᶠ s in 𝓝 t, 0 < radiusSq g U s n.val := by
    filter_upwards [hN,hPos] with s hs hd
    rw [radiusSq, add_sub_assoc, ← J.gram s hs, Matrix.det_mul,Matrix.det_transpose]
    exact Real.sqrt_pos.mpr (mul_pos hd hd)
  have hRad : R =ᶠ[𝓝 t] fun s => Real.sqrt (J.M s).det := by
    filter_upwards [hN,hPos] with s hs hd
    change Real.sqrt (Real.sqrt (screenMetric g U s n.val + 1 - P).det) = _
    apply affineJacobi_radius_of_padded_gram _ hd
    simpa only [add_sub_assoc] using J.gram s hs
  have hRDer : DifferentiableAt ℝ R t := by
    have hd : 0 < (J.M (t+0)).det := by simpa only [add_zero] using hDet
    have hv := (hM.det hd).sqrt hd.ne'
    have hTime : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id' t).sub_const t
    have hAdd (s : ℝ) : t + (s-t) = s := by ring
    have he := HasDerivAt.scomp_of_eq (h := fun s : ℝ => s-t) t hv hTime (sub_self t).symm
    simp only [Function.comp_def,hAdd,one_smul] at he
    exact he.differentiableAt.congr_of_eventuallyEq hRad
  have hGram : (fun s => (J.M s)ᵀ * J.M s) =ᶠ[𝓝 t]
      fun s => (R s)^2 • (C s * P) + (1-P) := by
    filter_upwards [hN,hRadius] with s hs hr
    exact (J.gram s hs).trans (affineScreen_gram_shape n s (hSym s hs) hr)
  have hCDer : DifferentiableAt ℝ C t := by
    let G (s : ℝ) := (J.M s)ᵀ * J.M s
    have hMt : MatVariation (fun s => (J.M (t+s))ᵀ) (J.V t)ᵀ := fun i j => hM j i
    have hG := (jacobiPath_hasDerivAt (M := G) (hMt.mul hM)).differentiableAt
    have hEq : C =ᶠ[𝓝 t] fun s => ((R s)^2)⁻¹ • (G s - (1-P)) + (1-P) := by
      filter_upwards [hN,hRadius] with s hs hr
      rw [show G s = screenMetric g U s n.val + (1-P) from J.gram s hs, add_sub_cancel_right]
      change (radiusSq g U s n.val)⁻¹ • screenMetric g U s n.val + 1 - P =
        ((Real.sqrt (radiusSq g U s n.val))^2)⁻¹ • screenMetric g U s n.val + (1-P)
      rw [Real.sq_sqrt hr.le,add_sub_assoc]
    have hPosR : 0 < R t := Real.sqrt_pos.mpr hRadius.self_of_nhds
    exact ((((hRDer.pow 2).inv (pow_ne_zero 2 hPosR.ne')).smul
      (hG.sub_const (1-P))).add_const (1-P)).congr_of_eventuallyEq hEq
  have hRate : deriv C t * P = deriv C t := by
    have hData := affineShape_traceFree_tangent n (hN.mono hSym) hRadius hCDer
    have hCU : IsUnit (C t).det :=
      (shape_at_positive_radius n (hSym t ht) hRadius.self_of_nhds).2.2 ▸ isUnit_one
    have h := congrArg (C t * ·) hData.2.2
    change C t * (((C t)⁻¹ * deriv C t) * P) = C t * ((C t)⁻¹ * deriv C t) at h
    simpa only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hCU, Matrix.one_mul] using h
  have hTime : ContinuousAt (fun s : ℝ => t+s) 0 := continuousAt_const.add continuousAt_id
  have hTime' : Tendsto (fun s : ℝ => t+s) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using hTime.tendsto
  let e : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  let entry (i j : Axis) : Mat3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  have hCVar : MatVariation (fun s => C (t+s)) (deriv C t) := fun i j =>
    variation_shift ((entry i j).hasFDerivAt.comp_hasDerivAt t hCDer.hasDerivAt)
  have hRateEq := affineJacobi_gram_rate hM hCVar (variation_shift hRDer.hasDerivAt) hRate
    (by simpa only [add_zero] using J.twist t ht) (hTime'.eventually hGram)
  exact originalOpticalExpansion_of_screenJacobi n (hN.mono hSym) hRadius hCDer
    (hN.mp (hPos.mono fun s hs hsi => ⟨hs,J.first s hsi⟩)) (J.second t ht)
    (by rw [hU.deriv]; exact J.trace t ht) hRad hGram.self_of_nhds
    (by simpa only [add_zero] using hRateEq)

end QG.Scalar.Laboratory

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 1000000 in
/-- The common physical radius chart supplies positive orientation on the
original transported screen. The signed Einstein–scalar equation then
gives the focusing equation on every original positive affine segment. -/
theorem signedScreen_physicalRadius_focusing {c : Constants} {g : ℝ → Metric4}
    {φ : ℝ → Function4} {U W : ℝ → Rays} {E : ℝ → Four →L[ℝ] Four}
    (tip : Four) {A : Set ℝ} (hA : IsOpen A) (hA₀ : (0 : ℝ) ∈ A)
    {N : Set Space3} (hN : IsOpen N) (hSphere : sphere (0 : Space3) 1 ⊆ N)
    {l u B : ℝ} (hl : l < 0) (hB : 0 < B) (hu : B < u)
    {O : ℝ → Set Four} (hO : ∀ a ∈ A, IsOpen (O a))
    (hSym : ∀ a ∈ A, ∀ q ∈ O a, (g a q).IsSymm)
    (hInv : ∀ a ∈ A, ∀ q ∈ O a, IsUnit (g a q).det)
    (hG : ∀ a ∈ A, ContDiffOn ℝ 2 (g a) (O a))
    (hU : ContDiffOn ℝ 5 (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2)
      ((A ×ˢ N) ×ˢ Ioo l u))
    (hW : ContDiffOn ℝ 2 (fun p : (ℝ × Space3) × ℝ => W p.1.1 p.1.2 p.2)
      ((A ×ˢ N) ×ˢ Ioo l u))
    (hMetric : ∀ i j, ContDiffOn ℝ 3
      (fun p : (ℝ × Space3) × ℝ => g p.1.1 (U p.1.1 p.1.2 p.2) i j)
      ((A ×ˢ N) ×ˢ Ioo l u))
    (hRay : ∀ a ∈ A, ∀ n ∈ N, ∀ t ∈ Ioo l u, U a n t ∈ O a ∧
      HasDerivAt (U a n) (W a n t) t ∧
      HasDerivAt (W a n) (-QG.Scalar.Fields.connectionAlong (g a) (U a n t) (W a n t) (W a n t)) t)
    (hLaunch : ∀ a ∈ A, ∀ n ∈ N, U a n 0 = tip ∧ W a n 0 = E a (-1,n))
    (hGram : ∀ a ∈ A, ∀ v w, metricPair (g a tip) (E a v) (E a w) = minkowski v w)
    (hVac : g 0 = fun _ => assemble 1 1 0)
    (hVacW : ∀ n ∈ N, ∀ t ∈ Ioo l u, W 0 n t = (-1,n))
    {S : ℝ → Space3 → ℝ → Space3 →L[ℝ] Four}
    (hS0 : ∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1, ∀ v : Space3, S a n 0 v = E a (0,v))
    (hS : ∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Ioo l u, ∀ v : Space3,
      HasDerivAt (fun r => S a n r v)
        (-QG.Scalar.Fields.connectionAlong (g a) (U a n t) (W a n t) (S a n t v)) t)
    (hField : ∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Ioc 0 B,
      fieldEq c (g a) (φ a) (U a n t) = 0 ∧ DifferentiableAt ℝ (φ a) (U a n t)) :
    ∃ a₀ > (0 : ℝ), ∃ d > (0 : ℝ), ∃ M : Set Space3, IsOpen M ∧
      sphere (0 : Space3) 1 ⊆ M ∧ M ⊆ {n | 0 < ‖n‖} ∧
      ∃ R τ : ((ℝ × Space3) × ℝ) → ℝ,
        let P := Ioo (-a₀) a₀ ×ˢ M
        let I := Ioo (-d) (B+d)
        let J := Ioo (-(d/2)) (B+d/2)
        P ×ˢ Icc (-d) (B+d) ⊆ (A ×ˢ N) ×ˢ Ioo l u ∧
        ContDiffOn ℝ 3 R (P ×ˢ I) ∧ ContDiffOn ℝ 3 τ (P ×ˢ J) ∧
        (∀ p ∈ P ×ˢ J, τ p ∈ I ∧ R (p.1,τ p) = p.2 ∧
          (∀ t ∈ I, R (p.1,t) = p.2 → τ p = t) ∧
          HasDerivAt (fun s => τ (p.1,s)) (deriv (fun s => R (p.1,s)) (τ p))⁻¹ p.2) ∧
        (∀ a ∈ Ioo (-a₀) a₀, ∀ n ∈ sphere (0 : Space3) 1,
          let ρ := fun t => Real.sqrt (radiusSq (g a) (U a) t n)
          let F := rayFocusingDensity c (g a) (φ a) (U a) n
          ρ 0 = 0 ∧ HasDerivWithinAt ρ 1 (Icc 0 B) 0 ∧ τ ((a,n),0) = 0 ∧
          HasDerivAt (fun r => τ ((a,n),r)) 1 0 ∧
          (∀ t ∈ I, 0 ≤ t → R ((a,n),t) = ρ t) ∧
          (∀ r ∈ J, 0 ≤ r → 0 ≤ τ ((a,n),r) ∧ ρ (τ ((a,n),r)) = r) ∧
          ContDiffOn ℝ 2 ρ (Icc 0 B) ∧
          ∀ t ∈ Ioc 0 B, 0 < ρ t ∧ iteratedDeriv 2 ρ t = -4 * Real.pi * c.G * ρ t * F t) ∧
        ∀ n ∈ sphere (0 : Space3) 1,
          (∀ t ∈ I, R ((0,n),t) = t) ∧ ∀ r ∈ J, τ ((0,n),r) = r := by
  obtain ⟨a₀,ha₀,d,hd,M,hM,hMS,hMN,R,τ,hBox,hR,hτ,hInverse,hPhys,hVacChart⟩ :=
    physicalRadius_common_chart tip hA hA₀ hN hSphere hl hB hu hU hMetric
      (fun a ha n hn t ht => (hRay a ha n hn t ht).2.1) hLaunch hGram hVac hVacW
  let A' := Ioo (-a₀) a₀
  let I := Ioo (-d) (B+d)
  have hTime : Icc 0 B ⊆ I := fun _ ht =>
    ⟨(neg_lt_zero.mpr hd).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hd)⟩
  have hZero : (0 : ℝ) ∈ Ioo l u := ⟨hl,hB.trans hu⟩
  have hToA (a : ℝ) (ha : a ∈ A') (n : Space3) (hn : n ∈ sphere (0 : Space3) 1) : a ∈ A :=
    (hBox (show ((a,n),0) ∈ (A' ×ˢ M) ×ˢ Icc (-d) (B+d) from
      ⟨⟨ha,hMS hn⟩,Ioo_subset_Icc_self (hTime ⟨le_rfl,hB.le⟩)⟩)).1.1
  have hJ0 : (0 : ℝ) ∈ Ioo (-(d/2)) (B+d/2) := by
    exact ⟨by linarith,by linarith⟩
  have hUnique (a : ℝ) (ha : a ∈ A') (n : Space3) (hn : n ∈ sphere (0 : Space3) 1)
      (t : ℝ) (ht : t ∈ I) (hz : R ((a,n),t) = 0) : τ ((a,n),0) = t :=
    (hInverse ((a,n),0) ⟨⟨ha,hMS hn⟩,hJ0⟩).2.2.1 t ht hz
  have hRay_t (a : ℝ) (ha : a ∈ A') (n : Space3) (hn : n ∈ sphere (0 : Space3) 1)
      (t : ℝ) (ht : t ∈ Ioc 0 B) :=
    hRay a (hToA a ha n hn) n (hSphere hn) t
      ⟨hl.trans_le ht.1.le,ht.2.trans_lt hu⟩
  have hOpt (a : ℝ) (ha : a ∈ A') (n : Space3) (hn : n ∈ sphere (0 : Space3) 1) :
      ∀ t ∈ Ioc 0 B, OriginalOpticalExpansion (g a) (U a) n t := by
    let angle : Angle := ⟨n,hn⟩
    have haA := hToA a ha n hn
    let slice (p : Space3 × ℝ) : (ℝ × Space3) × ℝ := ((a,p.1),p.2)
    have hSlice : ContDiff ℝ 2 slice := (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    have hBoxSlice : MapsTo slice (N ×ˢ Ioo l u) ((A ×ˢ N) ×ˢ Ioo l u) :=
      fun _ hp => ⟨⟨haA,hp.1⟩,hp.2⟩
    let path := originalJacobiPath hN (hO a haA) hZero (hSym a haA) (hInv a haA) (hG a haA)
      ((hU.of_le (by decide : (2 : ℕ∞ω) ≤ 5)).comp hSlice.contDiffOn hBoxSlice)
      (hW.comp hSlice.contDiffOn hBoxSlice) (hRay a haA) (hLaunch a haA) (hGram a haA)
      (hSphere hn) (mem_sphere_zero_iff_norm.mp hn) (hS0 a haA n hn) (hS a haA n hn)
    obtain ⟨_,_,hτ0,_,hRead,_⟩ := hPhys a ha n hn
    have hRad (t : ℝ) (ht : t ∈ Ioc 0 B) : 0 < radiusSq (g a) (U a) t n := by
      by_contra! hle
      have hz : R ((a,n),t) = 0 :=
        (hRead t (hTime ⟨ht.1.le,ht.2⟩) ht.1.le).trans (Real.sqrt_eq_zero_of_nonpos hle)
      exact ht.1.ne' ((hUnique a ha n hn t (hTime ⟨ht.1.le,ht.2⟩) hz).symm.trans hτ0)
    have hI : Icc 0 B ⊆ Ioo l u := fun _ ht => ⟨hl.trans_le ht.1,ht.2.trans_lt hu⟩
    have hDet := OriginalJacobiPath.det_pos angle path hZero hI hRad
    intro t ht
    exact path.opticalExpansion angle isOpen_Ioo (hI ⟨ht.1.le,ht.2⟩) (hDet t ht)
      (fun s hs => hSym a haA _ (hRay a haA n (hSphere hn) s hs).1) (hRay_t a ha n hn t ht).2.1
  have hFocus := focusing_of_physicalRadius_chart (c := c) (φ := φ) hB hd hMS hR
    (fun a ha n hn t ht => (hRay_t a ha n hn t ht).2.1.differentiableAt)
    (fun a ha n hn => (hPhys a ha n hn).2.2.2.2.1)
    (fun a ha n hn => (hPhys a ha n hn).2.2.1)
    hUnique (fun a ha n hn => (hPhys a ha n hn).1) (fun a ha n hn => (hPhys a ha n hn).2.1)
    (fun a ha n hn t ht => by
      have haA := hToA a ha n hn
      have hp := (hRay_t a ha n hn t ht).1
      exact ⟨hInv a haA _ hp,hSym a haA _ hp,hField a haA n hn t ht⟩) hOpt
  refine ⟨a₀,ha₀,d,hd,M,hM,hMS,hMN,R,τ,hBox,hR,hτ,hInverse,?_,hVacChart⟩
  intro a ha n hn
  obtain ⟨hVertex,hSlope,hInverseZero,hInverseSlope,hRead,hInverseRead⟩ := hPhys a ha n hn
  obtain ⟨hRegular,_,_,hEquation⟩ := hFocus a ha n hn
  exact ⟨hVertex,hSlope,hInverseZero,hInverseSlope,hRead,hInverseRead,hRegular,hEquation⟩

end QG.Scalar.Laboratory
