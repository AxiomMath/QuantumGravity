import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedMixedJets

/-! The intrinsic mixed Ricci equation on the original marked sphere. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge φr)
open QG.Scalar.Geometry.Gauge (coordinate pullMetric)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private basis_at_direction from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial
open private base stereo stereoTangent stereo_norm pole_coords slopeR base_d4 dneg sphereFactor
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_stereo_pole
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatRicci_chartCut_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartJets
open private flatRicci_fixedCut flatRicci_fixedCut_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciPoleNormalization
open private flatRicci_tensorChart_symm from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTensorChart
open private flatRicci_sphereFactor_atPole from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciDoubleDivergence
open private flatRicci_screen_zero from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciIntrinsicRows

set_option autoImplicit false
set_option maxHeartbeats 1750000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

def seedSphereScalar (D : Diamond e b z) (ψ : Function4) (p : QuotientPoint × Space3) : ℝ :=
  ψ (radialMap D.q p.1 p.2)

theorem seedSphere_scalar_contDiffAt (D : Diamond e b z) (ψ : Function4)
    {p : QuotientPoint × Space3} (hp : p.1 ∈ D.patch) {k : ℕ}
    (hψ : ContDiffAt ℝ k ψ (radialMap D.q p.1 p.2)) :
    ContDiffAt ℝ k (seedSphereScalar D ψ) p := by
  have hq := ((D.chart.2.2.1 k).1.contDiffAt (D.chart.1.mem_nhds hp)).comp p contDiffAt_fst
  exact hψ.comp p (hq.fst.prodMk (hq.snd.smul contDiffAt_snd))

/-- The normalized mixed equation keeps the radial scalar source of the
moved Green solution at every point of the patch. -/
theorem SeedDiamondRawInputs.signedGreen_seedSphere_mixed_at
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {u r : ℝ}, (u,r) ∈ D.patch →
        let a : QuotientPoint := (u,r)
        let ℓ (n : Space3) := seedRicciLapse D v.1 (a,n)
        let ℓ₁ (n : Space3) := flatRicciCutDerivative (seedRicciLapse D v.1) (a,n)
        let B₁ (n : Space3) := seedSphereBlockJet D v.1 (a,n)
        let ψ (n : Space3) := seedSphereScalar D v.2 (a,n)
        ∀ n : Space3, ‖n‖ = 1 → ∀ i : Axis,
          seedSphereMixedFluxAt D v.1 a i n + (2/r)*flatFaceSpherePartial ℓ i n -
            flatFaceSpherePartial ℓ₁ i n + flatFaceSphereTensorDiv B₁ i n =
            c.gamma * deriv (fun s => D.φ (u,s)) r * flatFaceSpherePartial ψ i n := by
  intro D J R A hR hA ξ v hGauge hBondi u r ha a ℓ ℓ₁ B₁ ψ n hn
  let p := facePastArealPole u r
  obtain ⟨E,hE⟩ := basis_at_direction n hn
  let F := EuclideanSpace.basisFun Axis ℝ
  let O := F.equiv E (Equiv.refl Axis)
  have hO : O (axis 0) = n := by
    have hF : F 0 = axis 0 := by simp [F,axis]
    rw [← hF,show O (F 0) = E 0 from OrthonormalBasis.equiv_apply_basis ..,hE]
  let y := O (stereo p)
  have hy : y = n := by
    change O (stereo p) = n
    rw [show stereo p = axis 0 from flatRicci_stereo_pole _ _,hO]
  have hUnit (q : Four) : ‖O (stereo q)‖ = 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using stereo_norm q
  have hp : base p = a := (pole_coords u r).1
  have hr : r ≠ 0 := (D.chart.2.2.2 a ha).2.1.ne'
  have hk : D.k a ≠ 0 := (D.chart.2.2.2 a ha).1.ne'
  have hV (a : QuotientPoint) (ha : a ∈ D.patch) : ContDiffAt ℝ 2 D.V a :=
    P.seedSphere_V_contDiffAt hχ hz a ha 2
  have hReg := P.seedSphere_signed_regular hχ hz hR hA hGauge
  have hMetric (a : QuotientPoint) (ha : a ∈ D.patch) (n : Space3) (hn : ‖n‖ = 1) :
      ContDiffAt ℝ 2 v.1 (radialMap D.q a n) ∧ (v.1 (radialMap D.q a n)).IsSymm :=
    ⟨(hReg a ha n hn 2).1,(hReg a ha n hn 2).2.2⟩
  have hFields (s : ℝ) (hs : (u,s) ∈ D.patch) (w : Space3) (hw : ‖w‖ = 1) :=
    seedSphere_fields_contDiffAt D v.1 (p := ((u,s),w)) hs (hMetric (u,s) hs w hw).1 (hV (u,s) hs)
  have hLine (w : Space3) : ContDiffAt ℝ 2 (fun w : Space3 => (a,w)) w :=
    contDiffAt_const.prodMk contDiffAt_id
  have hL := (hFields r ha y (hUnit p)).1
  have hL₁ : DifferentiableAt ℝ ℓ₁ y := by
    exact ((((hL.fderiv_right (m := 1) (by decide)).clm_apply
      (contDiffAt_const (c := (((0,1),0) : QuotientPoint × Space3)))).comp y
        ((hLine y).of_le (by decide))).differentiableAt_one)
  have hL₀ : DifferentiableAt ℝ ℓ y := (hL.comp y (hLine y)).differentiableAt two_ne_zero
  have hB₁ (i j : Axis) : DifferentiableAt ℝ (fun w => B₁ w i j) y := by
    have hB := seedSphere_block_contDiffAt D v.1 (p := (a,y)) ha (hMetric a ha y (hUnit p)).1 i j
    exact ((((hB.fderiv_right (m := 1) (by decide)).clm_apply
      (contDiffAt_const (c := (((0,1),0) : QuotientPoint × Space3)))).comp y
        ((hLine y).of_le (by decide))).differentiableAt_one)
  have hS (w : Space3) (hw : ‖w‖ = 1) : (B₁ w)ᵀ = B₁ w ∧ TTproject w (B₁ w) = B₁ w :=
    seedSphere_blockJet_screen D v.1 hBondi hMetric ha hw
  let K := pullMetric (flatRicci_chart D.q O) v.1
  let C₁ := flatRicciTensorChart O B₁
  let C (q : Four) := K q 2 2
  let S (q : Four) := K q 2 3
  let Y (q : Four) := ℓ (O (stereo q))
  let Y₁ (q : Four) := ℓ₁ (O (stereo q))
  let Z (q : Four) := ψ (O (stereo q))
  let Q := seedSphereMixedFluxAt D v.1 a
  have hJets := seedSphere_chartMixedJets_at D v.1 O ha hV (fun a ha w hw => (hMetric a ha w hw).1)
  dsimp only at hJets
  have hψjoint : ContDiffAt ℝ 1 (seedSphereScalar D v.2) (a,y) :=
    seedSphere_scalar_contDiffAt D v.2 (p := (a,y)) ha (hReg a ha y (hUnit p) 1).2.1
  have hψ : DifferentiableAt ℝ ψ y := (hψjoint.comp y ((hLine y).of_le (by decide))).differentiableAt_one
  have hScalar (j : Index) (hj : j = 2 ∨ j = 3) : d4 (v.2 ∘ flatRicci_chart D.q O) j p = d4 Z j p := by
    have hC : flatRicciChartCut O p = (a,y) := by simp only [flatRicciChartCut,hp,y]
    have h := hψjoint
    rw [← hC] at h
    have he : v.2 ∘ flatRicci_chart D.q O = fun q => seedSphereScalar D v.2 (flatRicciChartCut O q) := by
      funext q
      exact congrArg v.2 (flatRicci_chart_point D.q O q)
    rw [he]
    refine flatRicci_d4_angular_congr (F := fun q => seedSphereScalar D v.2 (flatRicciChartCut O q)) (G := Z) j hj
      ((h.comp p ((flatRicci_chartCut_contDiffAt O p).of_le (by decide))).differentiableAt_one)
      ((hψjoint.comp (f := flatRicci_fixedCut a O) p ((flatRicci_fixedCut_contDiffAt a O p).of_le (by decide))).differentiableAt_one) ?_
    intro q hq
    simp only [flatRicciChartCut,hq.trans hp,Z,ψ]
  have hφ : d4 (D.φ ∘ base) 1 p = deriv (fun s => D.φ (u,s)) r := by
    have hQ := ((D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds ha)).differentiableAt_one
    have hQP : DifferentiableAt ℝ D.φ (base p) := hp.symm ▸ hQ
    change d4 (fun q => D.φ (base q)) 1 p = _
    rw [base_d4 hQP]
    change slopeR D.φ p = deriv (fun s => D.φ (u,s)) r
    unfold slopeR
    rw [hp]
    exact (hQ.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r u).prodMk
      (hasDerivAt_id' r))).deriv.symm
  have hRic := P.signedGreen_seedRicci_mixed hχ hz hR hA hGauge hBondi O ha
  dsimp only at hRic
  have hMixed (j : Index) (hj : j = 2 ∨ j = 3) :
      (∑ i : Axis, O (stereoTangent j p) i * Q i y) + 2*d4 Y j p/r - d4 Y₁ j p +
        (d4 (C₁ 2 j) 2 p+d4 (C₁ 3 j) 3 p)/4 = c.gamma*deriv (fun s => D.φ (u,s)) r*d4 Z j p := by
    have hσ (q : Four) : C₁ 3 2 q = C₁ 2 3 q := flatRicci_tensorChart_symm q O ((hS _ (hUnit q)).1) 3 2
    have hSwap : C₁ 3 2 = C₁ 2 3 := funext hσ
    have hTr : C₁ 3 3 = fun q => -C₁ 2 2 q := by
      funext q
      have h := flatRicci_tensorChart_trace q O ((hS _ (hUnit q)).2)
      change C₁ 2 2 q+C₁ 3 3 q = 0 at h
      linarith only [h]
    let k := -D.k (u,r)
    let k₁ := slopeR (fun a => -D.k a) p
    let L (q : Four) := K q 0 1
    let U (j : Index) (q : Four) := K q 0 j
    have hk₀ : k ≠ 0 := neg_ne_zero.mpr hk
    have hLapse (j : Index) (hj : j = 2 ∨ j = 3) :
        -(d4 (d4 L 1) j p)/k + d4 L j p*k₁/k^2 + 2*d4 L j p/(r*k) =
          2*d4 Y j p/r-d4 Y₁ j p := by
      have h := hJets.1 j hj
      change d4 L j p = k*d4 Y j p ∧ d4 (d4 L 1) j p = k₁*d4 Y j p+k*d4 Y₁ j p at h
      rw [h.1,h.2]
      field_simp [hr,hk₀]
      ring
    have hShift (j : Index) (hj : j = 2 ∨ j = 3) :
        (d4 (d4 (U j) 1) 1 p-2*U j p/r^2)/k - k₁*(d4 (U j) 1 p-2*U j p/r)/k^2 =
        ∑ i : Axis, O (stereoTangent j p) i * Q i y := hJets.2.1 j hj
    have h22 := hJets.2.2 2 2 2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    have h23 := hJets.2.2 2 3 3 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
    have h32 := hJets.2.2 2 3 2 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
    have h33 := hJets.2.2 2 2 3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
    change d4 (d4 C 1) 2 p-2*d4 C 2 p/r = r^2*d4 (C₁ 2 2) 2 p at h22
    change d4 (d4 S 1) 3 p-2*d4 S 3 p/r = r^2*d4 (C₁ 2 3) 3 p at h23
    change d4 (d4 S 1) 2 p-2*d4 S 2 p/r = r^2*d4 (C₁ 2 3) 2 p at h32
    change d4 (d4 C 1) 3 p-2*d4 C 3 p/r = r^2*d4 (C₁ 2 2) 3 p at h33
    have hTensor₂ : (d4 (d4 C 1) 2 p+d4 (d4 S 1) 3 p-2*(d4 C 2 p+d4 S 3 p)/r)/(4*r^2) =
        (d4 (C₁ 2 2) 2 p+d4 (C₁ 3 2) 3 p)/4 := by
      rw [hSwap]
      calc
        _ = ((d4 (d4 C 1) 2 p-2*d4 C 2 p/r)+(d4 (d4 S 1) 3 p-2*d4 S 3 p/r))/(4*r^2) := by ring
        _ = _ := by rw [h22,h23]; field_simp [hr]
    have hTensor₃ : (d4 (d4 S 1) 2 p-d4 (d4 C 1) 3 p-2*(d4 S 2 p-d4 C 3 p)/r)/(4*r^2) =
        (d4 (C₁ 2 3) 2 p+d4 (C₁ 3 3) 3 p)/4 := by
      rw [hTr,dneg]
      calc
        _ = ((d4 (d4 S 1) 2 p-2*d4 S 2 p/r)-(d4 (d4 C 1) 3 p-2*d4 C 3 p/r))/(4*r^2) := by ring
        _ = _ := by rw [h32,h33]; field_simp [hr]; rfl
    rcases hj with rfl | rfl
    · have h := hRic.1
      rw [hφ,hScalar 2 (Or.inl rfl)] at h
      change c.gamma*deriv (fun s => D.φ (u,s)) r*d4 Z 2 p =
        -(d4 (d4 L 1) 2 p)/k + d4 L 2 p*k₁/k^2 + 2*d4 L 2 p/(r*k) +
          (d4 (d4 (U 2) 1) 1 p-2*U 2 p/r^2)/k - k₁*(d4 (U 2) 1 p-2*U 2 p/r)/k^2 +
          (d4 (d4 C 1) 2 p+d4 (d4 S 1) 3 p-2*(d4 C 2 p+d4 S 3 p)/r)/(4*r^2) at h
      rw [add_sub_assoc,hLapse 2 (Or.inl rfl),hShift 2 (Or.inl rfl),hTensor₂] at h
      linear_combination -h
    · have h := hRic.2
      rw [hφ,hScalar 3 (Or.inr rfl)] at h
      change c.gamma*deriv (fun s => D.φ (u,s)) r*d4 Z 3 p =
        -(d4 (d4 L 1) 3 p)/k + d4 L 3 p*k₁/k^2 + 2*d4 L 3 p/(r*k) +
          (d4 (d4 (U 3) 1) 1 p-2*U 3 p/r^2)/k - k₁*(d4 (U 3) 1 p-2*U 3 p/r)/k^2 +
          (d4 (d4 S 1) 2 p-d4 (d4 C 1) 3 p-2*(d4 S 2 p-d4 C 3 p)/r)/(4*r^2) at h
      rw [add_sub_assoc,hLapse 3 (Or.inr rfl),hShift 3 (Or.inr rfl),hTensor₃] at h
      linear_combination -h
  let g (i : Axis) := flatFaceSpherePartial ℓ i y
  let g₁ (i : Axis) := flatFaceSpherePartial ℓ₁ i y
  let f (i : Axis) := flatFaceSpherePartial ψ i y
  let d (i : Axis) := flatFaceSphereTensorDiv B₁ i y
  let w (i : Axis) := Q i y+(2/r)*g i-g₁ i+d i-c.gamma*deriv (fun s => D.φ (u,s)) r*f i
  have hNear : ∀ᶠ s in 𝓝 r, (u,s) ∈ D.patch :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds ha)
  have hm (s : ℝ) (hs : (u,s) ∈ D.patch) (i : Axis) := (hFields s hs y (hUnit p)).2.2 i
  have hq : (∑ i : Axis, y i*Q i y) = 0 := by
    have h0 := seedSphere_shift_normal D v.1 a (hUnit p)
    have h1 := seedSphere_shiftJet_normal D v.1 a (hUnit p) (fun i => (hm r ha i).differentiableAt two_ne_zero)
    have h2 := seedSphere_shiftJet₂_normal D v.1 a (hUnit p) (hNear.mono hm)
    let m (i : Axis) := seedSphereShift D v.1 i (a,y)
    let m₁ (i : Axis) := flatRicciCutDerivative (seedSphereShift D v.1 i) (a,y)
    let m₂ (i : Axis) := flatRicciCutDerivative (flatRicciCutDerivative (seedSphereShift D v.1 i)) (a,y)
    let k := D.k a
    let k₁ := deriv (fun s => D.k (u,s)) r
    have he (i : Axis) : y i*Q i y = (y i*m₂ i)/k -
        (2/(r^2*k))*(y i*m i) - (k₁/k^2)*(y i*m₁ i) + (2*k₁/(r*k^2))*(y i*m i) := by
      simp only [Q,seedSphereMixedFluxAt,a,k,k₁,m,m₁,m₂]
      field_simp [hr,hk]
      ring
    simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [← Finset.sum_div]
    change (∑ i : Axis, y i*m₂ i)/k-(2/(r^2*k))*(∑ i : Axis, y i*m i)-
      (k₁/k^2)*(∑ i : Axis, y i*m₁ i)+(2*k₁/(r*k^2))*(∑ i : Axis, y i*m i) = 0
    change (∑ i : Axis, y i*m i) = 0 at h0
    change (∑ i : Axis, y i*m₁ i) = 0 at h1
    change (∑ i : Axis, y i*m₂ i) = 0 at h2
    rw [h0,h1,h2]
    simp
  have hNw : (∑ i : Axis, y i*w i) = 0 := by
    have hg : (∑ i : Axis, y i*g i) = 0 := flatRicci_gradient_normal (f := ℓ) (hUnit p)
    have hg₁ : (∑ i : Axis, y i*g₁ i) = 0 := flatRicci_gradient_normal (f := ℓ₁) (hUnit p)
    have hf : (∑ i : Axis, y i*f i) = 0 := flatRicci_gradient_normal (f := ψ) (hUnit p)
    have hd : (∑ i : Axis, y i*d i) = 0 :=
      flatRicci_tensorDiv_normal p O (fun w hw => (hS w hw).2) hB₁
    simp only [w,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    have he (i : Axis) (b f : ℝ) : y i*(b*f) = b*(y i*f) := by ring
    simp only [he,← Finset.mul_sum,hq,hg,hg₁,hf,hd,mul_zero,sub_zero,add_zero]
  have he (j : Index) (hj : j = 2 ∨ j = 3) : (∑ i : Axis, O (stereoTangent j p) i*w i) = 0 := by
    let t := O (stereoTangent j p)
    have hg : (∑ i : Axis, t i*g i) = d4 Y j p := flatRicci_gradient_of_stereo p O hL₀ j
    have hg₁ : (∑ i : Axis, t i*g₁ i) = d4 Y₁ j p := flatRicci_gradient_of_stereo p O hL₁ j
    have hf : (∑ i : Axis, t i*f i) = d4 Z j p := flatRicci_gradient_of_stereo p O hψ j
    have hd := flatRicci_cartesianTensorDiv_of_stereo p O (B := B₁) ((hS y (hUnit p)).2)
      ((hS y (hUnit p)).1) hB₁ j hj
    change sphereFactor p * (∑ i : Axis, t i*d i) = d4 (C₁ 2 j) 2 p+d4 (C₁ 3 j) 3 p at hd
    rw [(flatRicci_sphereFactor_atPole u r).1] at hd
    change (∑ i : Axis, t i*w i) = 0
    simp only [w,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    have he (i : Axis) (b f : ℝ) : t i*(b*f) = b*(t i*f) := by ring
    simp only [he,← Finset.mul_sum,hg,hg₁,hf]
    linear_combination hMixed j hj + hd/4
  have hw := flatRicci_screen_zero O hNw (he 2 (Or.inl rfl)) (he 3 (Or.inr rfl))
  intro i
  have hi : w i = 0 := congrFun hw i
  simp only [w,g,g₁,f,d,hy] at hi
  linear_combination hi

/-- The normalized mixed equation keeps the radial scalar source of the
moved Green solution on the marked cut. -/
theorem SeedDiamondRawInputs.signedGreen_seedSphere_mixed
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {r : ℝ}, (0,r) ∈ D.patch →
        let a : QuotientPoint := (0,r)
        let ℓ (n : Space3) := seedRicciLapse D v.1 (a,n)
        let ℓ₁ (n : Space3) := flatRicciCutDerivative (seedRicciLapse D v.1) (a,n)
        let B₁ (n : Space3) := seedSphereBlockJet D v.1 (a,n)
        let ψ (n : Space3) := seedSphereScalar D v.2 (a,n)
        ∀ n : Space3, ‖n‖ = 1 → ∀ i : Axis,
          seedSphereMixedFlux D v.1 r i n + (2/r)*flatFaceSpherePartial ℓ i n -
            flatFaceSpherePartial ℓ₁ i n + flatFaceSphereTensorDiv B₁ i n =
            c.gamma * φr D r * flatFaceSpherePartial ψ i n := by
  intro D J R A hR hA ξ v hGauge hBondi r ha
  exact P.signedGreen_seedSphere_mixed_at hχ hz hR hA hGauge hBondi ha

end QG.Scalar.Laboratory
