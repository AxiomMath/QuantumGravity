import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedMixedFields

/-! The chart derivatives entering the physical mixed Ricci equations. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond)
open QG.Scalar.Geometry.Gauge (coordinate pullMetric d4_mul)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base radius stereo stereoTangent stereo_norm pole_coords dneg dadd base_d4 slopeR
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatRicci_chartCut_contDiffAt flatRicci_chartCovector_contDiffAt flatRicci_chartBlock_contDiffAt
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartJets
open private flatRicci_fixedCut_contDiffAt flatRicci_fixedBlock_contDiffAt
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciPoleNormalization
open private flatRicci_d4_congr flatRicci_d4_congr_germ flatRicci_d4_cutScale
  flatRicci_d4_mul_radius_sq from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadiusFactors

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {z : Label} {b : ℝ}

theorem seedSphere_chartMixedJets_at (D : Diamond e b z) (v : Metric4)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) {u r : ℝ} (ha : (u,r) ∈ D.patch)
    (hV : ∀ a ∈ D.patch, ContDiffAt ℝ 2 D.V a)
    (hv : ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → ContDiffAt ℝ 2 v (radialMap D.q a n)) :
    let a : QuotientPoint := (u,r)
    let p := facePastArealPole u r
    let K := pullMetric (flatRicci_chart D.q O) v
    let E (q : Four) := seedRicciLapse D v (a,O (stereo q))
    let E₁ (q : Four) := flatRicciCutDerivative (seedRicciLapse D v) (a,O (stereo q))
    let k := -D.k a
    let k₁ := slopeR (fun a => -D.k a) p
    let L (q : Four) := K q 0 1
    let U (i : Index) (q : Four) := K q 0 i
    let C₁ := flatRicciTensorChart O (fun n => seedSphereBlockJet D v (a,n))
    (∀ j, j = 2 ∨ j = 3 → d4 L j p = k*d4 E j p ∧
      d4 (d4 L 1) j p = k₁*d4 E j p+k*d4 E₁ j p) ∧
    (∀ j, j = 2 ∨ j = 3 →
      (d4 (d4 (U j) 1) 1 p-2*U j p/r^2)/k - k₁*(d4 (U j) 1 p-2*U j p/r)/k^2 =
        ∑ i : Axis, O (stereoTangent j p) i*seedSphereMixedFluxAt D v a i (O (stereo p))) ∧
    (∀ i j t, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) → (t = 2 ∨ t = 3) →
      d4 (d4 (fun q => K q i j) 1) t p - 2*d4 (fun q => K q i j) t p/r = r^2*d4 (C₁ i j) t p) := by
  intro a p K E E₁ k k₁ L U C₁
  let n := O (stereo p)
  let m := seedSphereShift D v
  let m₁ (i : Axis) := flatRicciCutDerivative (m i)
  let m₂ (i : Axis) := flatRicciCutDerivative (m₁ i)
  let Jm := flatRicciCovectorChart O m
  let Jm₁ := flatRicciCovectorChart O m₁
  let Jm₂ := flatRicciCovectorChart O m₂
  let B := seedSphereBlock D v
  let B₁ := seedSphereBlockJet D v
  let JB := flatRicciBlockChart O B
  let JB₁ := flatRicciBlockChart O B₁
  let C := flatRicciTensorChart O (fun y => B (a,y))
  let Kblock (i j : Index) (q : Four) := K q i j
  let ℓ := seedRicciLapse D v
  let ℓ₁ := flatRicciCutDerivative ℓ
  let κ (q : QuotientPoint) := -D.k q
  let κ₁ (q : QuotientPoint) := fderiv ℝ κ q (0,1)
  have hp : base p = a := (pole_coords u r).1
  have hr : radius p = r := (pole_coords u r).2.1
  have hr₀ : r ≠ 0 := (D.chart.2.2.2 a ha).2.1.ne'
  have hk : k ≠ 0 := neg_ne_zero.mpr (D.chart.2.2.2 a ha).1.ne'
  have hp' : base p ∈ D.patch := hp.symm ▸ ha
  have hPatch : ∀ᶠ q in 𝓝 p, base q ∈ D.patch :=
    ((coordinate 0).prod (coordinate 1)).continuous.continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds hp')
  have hn (q : Four) : ‖O (stereo q)‖ = 1 := by simpa only [LinearIsometryEquiv.norm_map] using stereo_norm q
  have hFields {q : Four} (hq : base q ∈ D.patch) := seedSphere_chart_fields D v O hq
  have hSmooth {q : Four} (hq : base q ∈ D.patch) :
      ContDiffAt ℝ 2 v (radialMap D.q (base q) (O (stereo q))) := hv (base q) hq (O (stereo q)) (hn q)
  have hJoint (q : Four) (hq : base q ∈ D.patch) :=
    seedSphere_fields_contDiffAt D v (p := flatRicciChartCut O q) hq (hSmooth hq) (hV _ hq)
  have hm (q : Four) (hq : base q ∈ D.patch) (i : Axis) :
      ContDiffAt ℝ 2 (m i) (flatRicciChartCut O q) := (hJoint q hq).2.2 i
  have hB (q : Four) (hq : base q ∈ D.patch) (i j : Axis) :
      ContDiffAt ℝ 2 (fun w => B w i j) (flatRicciChartCut O q) :=
    seedSphere_block_contDiffAt D v (p := flatRicciChartCut O q) hq (hSmooth hq) i j
  have hm₁ (q : Four) (hq : base q ∈ D.patch) (i : Axis) :
      ContDiffAt ℝ 1 (m₁ i) (flatRicciChartCut O q) :=
    ((hm q hq i).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
  have hB₁ (q : Four) (hq : base q ∈ D.patch) (i j : Axis) :
      ContDiffAt ℝ 1 (fun w => B₁ w i j) (flatRicciChartCut O q) :=
    ((hB q hq i j).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
  have hκ (a : QuotientPoint) (ha : a ∈ D.patch) : ContDiffAt ℝ 2 κ a :=
    ((D.chart.2.2.1 2).2.1.contDiffAt (D.chart.1.mem_nhds ha)).neg
  have hκ₁ (a : QuotientPoint) (ha : a ∈ D.patch) : ContDiffAt ℝ 1 κ₁ a :=
    (((hκ a ha).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const)
  have hℓ₁ (q : Four) (hq : base q ∈ D.patch) : ContDiffAt ℝ 1 ℓ₁ (flatRicciChartCut O q) :=
    (((hJoint q hq).1.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const)
  have hN : flatRicciChartCut O p = (a,n) := by simp only [flatRicciChartCut,hp,n]
  have hCutLine : ContDiffAt ℝ 2 (fun y : Space3 => (a,y)) n := contDiffAt_const.prodMk contDiffAt_id
  have hBase : ContDiff ℝ 2 base := ((coordinate 0).prod (coordinate 1)).contDiff
  have hK₁ : k₁ = -deriv (fun s => D.k (u,s)) r := by
    have hD := ((hκ a ha).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r u).prodMk (hasDerivAt_id' r))
    have h' : deriv (fun s => κ (u,s)) r = κ₁ a := hD.deriv
    have hk1 : k₁ = κ₁ a := by
      change fderiv ℝ (fun a => -D.k a) (base p) (0,1) = _
      rw [hp]
    rw [hk1,← h']
    have hK : DifferentiableAt ℝ (fun s => D.k (u,s)) r :=
      ((D.chart.2.2.1 2).2.1.contDiffAt (D.chart.1.mem_nhds ha)).differentiableAt
        two_ne_zero |>.comp r ((contDiffAt_const.prodMk contDiffAt_id : ContDiffAt ℝ 1 (fun s : ℝ => ((u,s) : QuotientPoint)) r).differentiableAt_one)
    exact hK.hasDerivAt.neg.deriv
  have hJB (i j : Index) : ContDiffAt ℝ 2 (JB i j) p :=
    flatRicci_chartBlock_contDiffAt O le_rfl (hB p hp') i j
  have hJB₁ (i j : Index) : ContDiffAt ℝ 1 (JB₁ i j) p :=
    flatRicci_chartBlock_contDiffAt O (by norm_num) (hB₁ p hp') i j
  have hgC (i j : Index) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
      Kblock i j =ᶠ[𝓝 p] fun q => (radius q)^2*JB i j q :=
    hPatch.mono fun q hq => (hFields hq).2.2 i j hi hj
  have hDrB (i j : Index) : d4 (JB i j) 1 =ᶠ[𝓝 p] JB₁ i j :=
    hPatch.mono fun q hq => flatRicci_d4_chartBlock_radial O
      (fun k l => (hB q hq k l).differentiableAt two_ne_zero) i j
  have hAngB (i j k : Index) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) (hk : k = 2 ∨ k = 3) :
      d4 (Kblock i j) k p = r^2*d4 (C i j) k p := by
    have hK : ContDiffAt ℝ 2 (Kblock i j) p :=
      (((coordinate 1).contDiff.contDiffAt.pow 2).mul (hJB i j)).congr_of_eventuallyEq (hgC i j hi hj)
    have hC : ContDiffAt ℝ 2 (C i j) p :=
      flatRicci_fixedBlock_contDiffAt O le_rfl (fun u w => by
        have hh := hB p hp' u w
        rw [hN] at hh
        exact hh.comp n hCutLine) i j
    refine flatRicci_d4_cutScale k hk (hK.differentiableAt two_ne_zero)
      (hC.differentiableAt two_ne_zero) (r^2) fun q hq => ?_
    have hqa : base q = a := hq.trans hp
    have he := (hFields (show base q ∈ D.patch by rw [hqa]; exact ha)).2.2 i j hi hj
    change Kblock i j q = _ at he
    simpa only [JB,C,flatRicciBlockChart,flatRicciTensorChart,flatRicciChartCut,hqa,
      show radius q = r from congrArg Prod.snd hqa] using he
  have hAngB₁ (i j k : Index) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) (hk : k = 2 ∨ k = 3) :
      d4 (d4 (Kblock i j) 1) k p = 2*r*d4 (C i j) k p+r^2*d4 (C₁ i j) k p := by
    let G (q : Four) := 2*radius q*JB i j q+(radius q)^2*JB₁ i j q
    let F (q : Four) := 2*r*C i j q+r^2*C₁ i j q
    have he : d4 (Kblock i j) 1 =ᶠ[𝓝 p] G := by
      filter_upwards [flatRicci_d4_congr_germ (hgC i j hi hj) 1,hPatch,hDrB i j] with q hq hqp hderiv
      rw [hq,flatRicci_d4_mul_radius_sq
        ((flatRicci_chartBlock_contDiffAt O le_rfl (hB q hqp) i j).differentiableAt two_ne_zero),hderiv]
    have hR : DifferentiableAt ℝ radius p := (coordinate 1).differentiableAt
    have hG : DifferentiableAt ℝ G p :=
      ((hR.const_mul 2).fun_mul ((hJB i j).differentiableAt two_ne_zero)).fun_add
        ((hR.pow 2).fun_mul ((hJB₁ i j).differentiableAt one_ne_zero))
    have hC : ContDiffAt ℝ 2 (C i j) p :=
      flatRicci_fixedBlock_contDiffAt O le_rfl (fun u w => by
        have hh := hB p hp' u w
        rw [hN] at hh
        exact hh.comp n hCutLine) i j
    have hC₁ : ContDiffAt ℝ 1 (C₁ i j) p :=
      flatRicci_fixedBlock_contDiffAt O (by norm_num) (fun u w => by
        have hh := hB₁ p hp' u w
        rw [hN] at hh
        exact hh.comp n (hCutLine.of_le (by decide))) i j
    have hF : DifferentiableAt ℝ F p :=
      ((hC.differentiableAt two_ne_zero).const_mul _).fun_add
        ((hC₁.differentiableAt one_ne_zero).const_mul _)
    rw [flatRicci_d4_congr he k,flatRicci_d4_angular_congr k hk hG hF]
    · dsimp only [F]
      rw [dadd ((hC.differentiableAt two_ne_zero).const_mul _) ((hC₁.differentiableAt one_ne_zero).const_mul _)]
      simp only [d4, fderiv_const_mul (hC.differentiableAt two_ne_zero),
        fderiv_const_mul (hC₁.differentiableAt one_ne_zero), _root_.smul_apply, smul_eq_mul]
    · intro q hq
      have hqa : base q = a := hq.trans hp
      simp only [G,F,JB,JB₁,C,C₁,flatRicciBlockChart,flatRicciTensorChart,flatRicciChartCut,B₁,seedSphereBlockJet,B,
        hqa,show radius q = r from congrArg Prod.snd hqa]
  refine ⟨?_,?_,?_⟩
  · intro j hj
    let Y (q : Four) := ℓ (flatRicciChartCut O q)
    let Y₁ (q : Four) := ℓ₁ (flatRicciChartCut O q)
    let F (q : Four) := κ (base q)*Y q
    let G (q : Four) := κ₁ (base q)*Y q+κ (base q)*Y₁ q
    have hL : L =ᶠ[𝓝 p] F := hPatch.mono fun q hq => (hFields hq).1
    have hY (q : Four) (hq : base q ∈ D.patch) : ContDiffAt ℝ 2 Y q :=
      (hJoint q hq).1.comp q (flatRicci_chartCut_contDiffAt O q)
    have hY₁ : ContDiffAt ℝ 1 Y₁ p :=
      (hℓ₁ p hp').comp p ((flatRicci_chartCut_contDiffAt O p).of_le (by decide))
    have hF : ContDiffAt ℝ 2 F p := ((hκ _ hp').comp p hBase.contDiffAt).mul (hY p hp')
    have hG : ContDiffAt ℝ 1 G p := (((hκ₁ _ hp').comp p (hBase.of_le (by decide)).contDiffAt).mul
      ((hY p hp').of_le (by decide))).add (((hκ _ hp').of_le (by decide : (1:ℕ∞ω) ≤ 2)).comp p
        (hBase.of_le (by decide)).contDiffAt |>.mul hY₁)
    have hE : ContDiffAt ℝ 2 E p := by
      have h := (hJoint p hp').1
      rw [hN] at h
      exact h.comp p (flatRicci_fixedCut_contDiffAt a O p)
    have hE₁ : ContDiffAt ℝ 1 E₁ p := by
      have h := hℓ₁ p hp'
      rw [hN] at h
      exact h.comp p ((flatRicci_fixedCut_contDiffAt a O p).of_le (by decide))
    constructor
    · rw [flatRicci_d4_congr hL j]
      exact flatRicci_d4_cutScale j hj (hF.differentiableAt two_ne_zero)
        (hE.differentiableAt two_ne_zero) k fun q hq => by
          simp only [F,Y,E,flatRicciChartCut,hq.trans hp,k,κ]
          rfl
    · have hg : d4 L 1 =ᶠ[𝓝 p] G := by
        filter_upwards [flatRicci_d4_congr_germ hL 1,hPatch] with q hq hq'
        rw [hq]
        change d4 (fun w => κ (base w)*Y w) 1 q = G q
        rw [d4_mul (f := fun w => κ (base w)) (((hκ _ hq').differentiableAt two_ne_zero).comp q (hBase.differentiable two_ne_zero q))
          ((hY q hq').differentiableAt two_ne_zero),
          base_d4 ((hκ _ hq').differentiableAt two_ne_zero),flatRicci_d4_chartScalar_radial O
            ((hJoint q hq').1.differentiableAt two_ne_zero)]
        rfl
      have hC (q : Four) (hq : base q = base p) : G q = k₁*E q+k*E₁ q := by
        simp only [G,Y,Y₁,E,E₁,flatRicciChartCut,hq.trans hp,k,k₁,κ,κ₁,slopeR,hp]
        rfl
      have hD := ((hE.differentiableAt two_ne_zero).const_mul k₁).fun_add
        ((hE₁.differentiableAt one_ne_zero).const_mul k)
      rw [flatRicci_d4_congr hg j, flatRicci_d4_angular_congr j hj (hG.differentiableAt_one) hD hC,
        dadd ((hE.differentiableAt two_ne_zero).const_mul k₁) ((hE₁.differentiableAt one_ne_zero).const_mul k)]
      simp only [d4,fderiv_const_mul (hE.differentiableAt two_ne_zero),
        fderiv_const_mul (hE₁.differentiableAt one_ne_zero), _root_.smul_apply, smul_eq_mul]
  · intro j hj
    have hu : U j =ᶠ[𝓝 p] fun q => -Jm j q := hPatch.mono fun q hq => (hFields hq).2.1 j hj
    have hu₁ : d4 (U j) 1 =ᶠ[𝓝 p] fun q => -Jm₁ j q := by
      filter_upwards [flatRicci_d4_congr_germ hu 1,hPatch] with q hq hq'
      rw [hq,dneg,flatRicci_d4_chartCovector_radial O (fun i => (hm q hq' i).differentiableAt two_ne_zero)]
    have hu₂ : d4 (d4 (U j) 1) 1 p = -Jm₂ j p := by
      rw [flatRicci_d4_congr hu₁ 1,dneg,flatRicci_d4_chartCovector_radial O
        (fun i => (hm₁ p hp' i).differentiableAt one_ne_zero)]
    rw [hu.eq_of_nhds,hu₁.eq_of_nhds,hu₂,hK₁]
    have ek : k = -D.k (u,r) := rfl
    rw [ek]
    simp only [Jm,Jm₁,Jm₂,flatRicciCovectorChart,hN,seedSphereMixedFluxAt,div_eq_mul_inv,
      even_two.neg_pow, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [m,m₁,m₂,a,n]; ring
  · intro i j t hi hj ht
    rw [hAngB₁ i j t hi hj ht,hAngB i j t hi hj ht]
    field_simp [hr₀]
    ring

theorem seedSphere_chartMixedJets (D : Diamond e b z) (v : Metric4)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) {r : ℝ} (ha : (0,r) ∈ D.patch)
    (hV : ∀ a ∈ D.patch, ContDiffAt ℝ 2 D.V a)
    (hv : ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → ContDiffAt ℝ 2 v (radialMap D.q a n)) :
    let a : QuotientPoint := (0,r)
    let p := facePastArealPole 0 r
    let K := pullMetric (flatRicci_chart D.q O) v
    let E (q : Four) := seedRicciLapse D v (a,O (stereo q))
    let E₁ (q : Four) := flatRicciCutDerivative (seedRicciLapse D v) (a,O (stereo q))
    let k := -D.k a
    let k₁ := slopeR (fun a => -D.k a) p
    let L (q : Four) := K q 0 1
    let U (i : Index) (q : Four) := K q 0 i
    let C₁ := flatRicciTensorChart O (fun n => seedSphereBlockJet D v (a,n))
    (∀ j, j = 2 ∨ j = 3 → d4 L j p = k*d4 E j p ∧
      d4 (d4 L 1) j p = k₁*d4 E j p+k*d4 E₁ j p) ∧
    (∀ j, j = 2 ∨ j = 3 →
      (d4 (d4 (U j) 1) 1 p-2*U j p/r^2)/k - k₁*(d4 (U j) 1 p-2*U j p/r)/k^2 =
        ∑ i : Axis, O (stereoTangent j p) i*seedSphereMixedFlux D v r i (O (stereo p))) ∧
    (∀ i j t, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) → (t = 2 ∨ t = 3) →
      d4 (d4 (fun q => K q i j) 1) t p - 2*d4 (fun q => K q i j) t p/r = r^2*d4 (C₁ i j) t p) :=
  seedSphere_chartMixedJets_at D v O ha hV hv

end QG.Scalar.Laboratory
