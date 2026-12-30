import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiNormalizedLie

/-! One curved displacement supplies the canonical Bondi and vertex gauges. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Bondi polarGauge)
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private flatFaceLie_add flatFaceMetricPair_scale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceCommonMove
open private seedBondi_tensor_smooth_at from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiNormalizedLie
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply)

set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem seedBondi_pair_at {m : ℕ} {q : FlatFaceRayPoint}
    {H : FlatFaceRayPoint → Tensor} {V W : FlatFaceRayPoint → Four}
    (hH : ContDiffAt ℝ m H q) (hV : ContDiffAt ℝ m V q) (hW : ContDiffAt ℝ m W q) :
    ContDiffAt ℝ m (fun p => metricPair (H p) (V p) (W p)) q := by
  have hCoord {f : FlatFaceRayPoint → Four} (hf : ContDiffAt ℝ m f q) (i : Index) :
      ContDiffAt ℝ m (fun p => at4 (f p) i) q := by
    simpa only [Function.comp_def,coordinate_apply] using (coordinate i).contDiff.contDiffAt.comp q hf
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (((seedBondi_tensor_smooth_at.mp hH) i j).mul (hCoord hV i)).mul (hCoord hW j)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

/-- For one complete source and the two Green signs, the common axis and
Bondi corrections satisfy the canonical gauges simultaneously. The
quadratic metric coefficient and scalar extend through every vertex.
The scalar value on the axis is independent of the angular direction. -/
theorem SeedDiamondRawInputs.signedGreen_bondiMove_axis
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ (ξ : Four → Four) (K : FlatFaceRayPoint → Tensor) (E : FlatFaceRayPoint → ℝ),
        polarGauge D.q D.patch ξ (movePoints D.g D.field (A-R) ξ) ∧
        Bondi D (movePoints D.g D.field (A-R) ξ).1 ∧
        (∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ,
          ContDiffAt ℝ m K (a,n)) ∧
        (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
          (movePoints D.g D.field (A-R) ξ).1 (radialMap D.q a n) = a.2^2 • K (a,n)) ∧
        (∀ a ∈ P.U ×ˢ P.S, ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m E (a,n)) ∧
        (∀ u ∈ P.U, ∀ n : Space3, E ((u,0),n) = E ((u,0),0)) ∧
        ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
          E (a,n) = (movePoints D.g D.field (A-R) ξ).2 (radialMap D.q a n) := by
  intro D J R A hR hA
  obtain ⟨X,H,hX,hH,hAxis,hξ,hBondi⟩ := P.signedGreen_bondiRows hχ hz hR hA
  let Y := P.bondiCorrection H
  let ξ := X + Y
  let v := movePoints D.g D.field (A-R) ξ
  let V := seedBondiLift P.q
  let Z := seedBondiCorrectionCore P.q P.fields.k H
  let K := H + P.bondiLieCore D.g H
  let O : Set Four := Prod.fst ⁻¹' D.slab
  let Q := seedAxis_region P.U P.S
  have hO : IsOpen O := D.regular.1.preimage continuous_fst
  have hQ : IsOpen Q := seedAxis_region_open P.open_u P.open_s
  have hV (m : ℕ) : ContDiffOn ℝ m V Q := P.bondiLift_smooth m
  have hVO : MapsTo V Q O := fun p hp => P.date p.1 hp.1
  have hZ (m : ℕ) : ContDiffOn ℝ m Z Q := P.bondiCorrectionCore_smooth hH m
  have hK (a : QuotientPoint) (ha : a ∈ P.U ×ˢ P.S) (hr : 0 ≤ a.2) (n : Space3) (m : ℕ) :
      ContDiffAt ℝ m K (a,n) :=
    ((hH m).contDiffAt (hQ.mem_nhds ⟨ha,mem_univ _⟩)).add
      (P.bondiLieCore_smooth hχ hz hH ha hr n m)
  have hMetric (a : QuotientPoint) (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2)
      (n : Space3) (hn : ‖n‖ = 1) : v.1 (V (a,n)) = a.2^2 • K (a,n) := by
    let p := V (a,n)
    have hpO : p ∈ O := P.date a ha
    have hX' := ((hX 1).contDiffAt (hO.mem_nhds hpO)).differentiableAt_one
    have hY' := (P.bondiCorrection_smooth hH ha hr hn 1).differentiableAt_one
    change (A-R).1 p + lie D.g (X+Y) p = _
    rw [flatFaceLie_add (g := D.g) (p := p) hX' hY',← add_assoc]
    change ((A-R).1 + lie D.g X) (V (a,n)) + lie D.g Y (radialMap P.q a n) = _
    rw [show V (a,n) = radialMap P.q a n from rfl,hAxis a ha n,
      P.bondiLieCore_eq hH ha hr hn D.g]
    exact (smul_add (a.2^2) (H (a,n)) _).symm
  have h₀ : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  let W (p : FlatFaceRayPoint) : Four := ((P.q (p.1.1,0)).1,0)
  have hW (m : ℕ) : ContDiffOn ℝ m W Q :=
    ((((contDiffOn_infty.mp P.smooth m).comp
      (contDiffOn_fst.fst.prodMk contDiffOn_const) (fun _ hp => ⟨hp.1.1,h₀⟩)).fst).prodMk contDiffOn_const)
  have hWO : MapsTo W Q O := fun p hp => P.date (p.1.1,0) ⟨hp.1.1,h₀⟩
  let F (p : FlatFaceRayPoint) := X (V p) - X (W p)
  let B := flatFaceRayMean 0 (flatFaceRadialD F)
  have hF (m : ℕ) : ContDiffOn ℝ m F Q :=
    ((hX m).comp (hV m) hVO).sub ((hX m).comp (hW m) hWO)
  have hB (m : ℕ) : ContDiffOn ℝ m B Q :=
    seedAxis_mean_smooth P.open_u P.open_s P.convex_s h₀
      (seedAxis_radial_smooth P.open_u P.open_s (hF (m+1)))
  have hFactor : ∀ p ∈ Q, F p = p.1.2 • B p :=
    seedAxis_firstFactor P.open_u P.open_s P.convex_s h₀ (hF 1)
      (fun u hu n => by simp [F,V,W,seedBondiLift,radialMap,(P.fields.vertex u hu).1])
  let shift (u : ℝ) := X ((P.q (u,0)).1,0)
  let F₁ (p : FlatFaceRayPoint) := B p + p.1.2^2 • Z p
  let F₂ (p : FlatFaceRayPoint) := p.1.2^2 • K p
  let F₃ (p : FlatFaceRayPoint) := (A-R).2 (V p) + fderiv ℝ D.field (V p)
    (X (V p) + p.1.2^3 • Z p)
  have hF₁ (m : ℕ) : ContDiffOn ℝ m F₁ Q :=
    (hB m).add ((contDiffOn_fst.snd.pow 2).smul (hZ m))
  have hF₁agree (a : QuotientPoint) (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2)
      (n : Space3) (hn : ‖n‖ = 1) : ξ (V (a,n)) - shift a.1 = a.2 • F₁ (a,n) := by
    have hY : Y (V (a,n)) = a.2^3 • Z (a,n) := by
      change P.bondiCorrection H (radialMap P.q a n) = _
      rw [SeedDiamondRawInputs.bondiCorrection,P.bondiReadPoint_eq ha hr hn]
    change X (V (a,n)) + Y (V (a,n)) - shift a.1 = _
    rw [hY,add_sub_right_comm]
    change F (a,n) + _ = _
    rw [hFactor (a,n) ⟨ha,mem_univ _⟩]
    simp only [F₁,smul_add,smul_smul,pow_succ']
  have hField : ContDiffOn ℝ ∞ D.field O := by
    intro p hp
    obtain ⟨d,hd,hy,hsize,ht⟩ := diamond_regular_date (D := D) (show p.1 ∈ D.slab from hp)
    obtain ⟨I,hI,hc,hSmooth⟩ := (e.regularSlices _ d hy hsize hd).smooth
    exact (hSmooth.scalar.contDiffAt ((hI.prod isOpen_univ).mem_nhds
      ⟨hc (abs_le.mp ht),mem_univ _⟩)).contDiffWithinAt
  have hF₃ (m : ℕ) : ContDiffOn ℝ m F₃ Q :=
    (((hA.1 m).2.sub (hR.1 m).2).comp (hV m) hVO).add
      (((contDiffOn_infty.mp (hField.fderiv_of_isOpen hO (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))) m).comp
        (hV m) hVO).clm_apply (((hX m).comp (hV m) hVO).add ((contDiffOn_fst.snd.pow 3).smul (hZ m))))
  have hF₃agree (a : QuotientPoint) (ha : a ∈ D.patch) (n : Space3) (hn : ‖n‖ = 1) :
      F₃ (a,n) = v.2 (radialMap D.q a n) := by
    have hY : Y (V (a,n)) = a.2^3 • Z (a,n) := by
      change P.bondiCorrection H (radialMap P.q a n) = _
      rw [SeedDiamondRawInputs.bondiCorrection,P.bondiReadPoint_eq ⟨ha.1,ha.2.1⟩ ha.2.2 hn]
    change _ = (A-R).2 (V (a,n)) + fderiv ℝ D.field (V (a,n)) (X (V (a,n)) + Y (V (a,n)))
    rw [hY]
  have hF₃axis (u : ℝ) (hu : u ∈ P.U) (n : Space3) : F₃ ((u,0),n) = F₃ ((u,0),0) := by
    simp [F₃,V,seedBondiLift,radialMap,(P.fields.vertex u hu).1]
  obtain ⟨ε,hε,hBox⟩ := Metric.mem_nhds_iff.mp
    ((P.open_u.prod P.open_s).mem_nhds (show (0 : QuotientPoint) ∈ P.U ×ˢ P.S from ⟨P.zero_u,h₀⟩))
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  have hδε : δ < ε := half_lt_self hε
  let C₀ : Set FlatFaceRayPoint := (Icc (-δ) δ ×ˢ Icc 0 δ) ×ˢ Metric.sphere 0 1
  have hCompact : IsCompact C₀ := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere 0 1)
  have hChart (a : QuotientPoint) (hu : a.1 ∈ Icc (-δ) δ) (hr : a.2 ∈ Icc 0 δ) :
      a ∈ P.U ×ˢ P.S := by
    apply hBox
    rw [Metric.mem_ball,Prod.dist_eq]
    change max (dist a.1 0) (dist a.2 0) < ε
    rw [max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_lt,abs_lt]
    exact ⟨⟨(neg_lt_neg hδε).trans_le hu.1,hu.2.trans_lt hδε⟩,
      ⟨(neg_lt_zero.mpr hε).trans_le hr.1,hr.2.trans_lt hδε⟩⟩
  have hC : C₀ ⊆ Q := fun p hp => ⟨hChart p.1 hp.1.1 hp.1.2,mem_univ _⟩
  have hPatch (a : QuotientPoint) (ha : a ∈ Ioo (-δ) δ ×ˢ Ioo 0 δ) : a ∈ D.patch := by
    change a ∈ P.U ×ˢ (P.S ∩ Ioi 0)
    have hh := hChart a ⟨ha.1.1.le,ha.1.2.le⟩ ⟨ha.2.1.le,ha.2.2.le⟩
    exact ⟨hh.1,hh.2,ha.2.1⟩
  have hTip (u : ℝ) (hu : u ∈ Ioo (-δ) δ) (n : Space3) : ((u,0),n) ∈ Q :=
    ⟨hChart (u,0) ⟨hu.1.le,hu.2.le⟩ ⟨le_rfl,hδ.le⟩,mem_univ _⟩
  have hIn (a : QuotientPoint) (ha : a ∈ Ioo (-δ) δ ×ˢ Ioo 0 δ)
      (n : Space3) (hn : ‖n‖ = 1) : (a,n) ∈ C₀ :=
    ⟨⟨⟨ha.1.1.le,ha.1.2.le⟩,⟨ha.2.1.le,ha.2.2.le⟩⟩,mem_sphere_zero_iff_norm.mpr hn⟩
  have hShift (m : ℕ) : ContDiffOn ℝ m shift (Ioo (-δ) δ) := by
    let f (u : ℝ) : FlatFaceRayPoint := ((u,0),0)
    have hf : ContDiff ℝ m f := (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
    exact (((hX m).comp (hW m) hWO).comp hf.contDiffOn fun u hu => hTip u hu 0)
  let B₁ (p : FlatFaceRayPoint) := ‖F₁ p‖
  let B₂ (p : FlatFaceRayPoint) := ‖fderiv ℝ X (V p)‖
  let B₃ (p : FlatFaceRayPoint × Four) := ‖p.1.1.2^2 • P.bondiScaledJet H p.1 p.2‖
  let C₁ := C₀ ×ˢ Metric.sphere (0 : Four) 1
  have hB₁ : ContinuousOn B₁ C₀ := ((hF₁ 0).continuousOn.mono hC).norm
  have hB₂ : ContinuousOn B₂ C₀ :=
    ((hX 1).continuousOn_fderiv_of_isOpen hO le_rfl).norm.comp
      ((hV 0).continuousOn.mono hC) (fun p hp => hVO (hC hp))
  have hB₃ : ContinuousOn B₃ C₁ := by
    intro p hp
    have hP := P.bondiScaledJet_smooth hH (hC hp.1).1 hp.1.1.2.1 p.1.2 p.2 0
    exact (((continuous_fst.fst.snd.pow 2).continuousAt).smul hP.continuousAt).norm.continuousWithinAt
  obtain ⟨M₁,hM₁⟩ := hCompact.bddAbove_image hB₁
  obtain ⟨M₂,hM₂⟩ := hCompact.bddAbove_image hB₂
  obtain ⟨M₃,hM₃⟩ := (hCompact.prod (isCompact_sphere 0 1)).bddAbove_image hB₃
  let C := max M₁ 0 + max M₂ 0 + max M₃ 0 + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨ξ,K,F₃,?_,hBondi,hK,?_,fun _ ha n m =>
    (hF₃ m).contDiffAt (hQ.mem_nhds ⟨ha,mem_univ n⟩),hF₃axis,hF₃agree⟩
  · refine ⟨hξ,δ,hδ,C,hCpos,shift,hPatch,hShift,⟨F₁,?_,?_⟩,⟨F₂,?_,?_⟩,⟨F₃,?_,?_⟩,?_,?_⟩
    · exact fun n _ u hu m => (hF₁ m).contDiffAt (hQ.mem_nhds (hTip u hu n))
    · intro a ha n hn
      change F₁ (a,n) = a.2⁻¹ • (ξ (V (a,n)) - shift a.1)
      rw [hF₁agree a (hC (hIn a ha n hn)).1 ha.2.1 n hn,smul_smul,inv_mul_cancel₀ ha.2.1.ne',one_smul]
    · intro n _ u hu m
      exact (contDiffAt_fst.snd.pow 2).smul (hK (u,0) (hTip u hu n).1 le_rfl n m)
    · intro a ha n hn
      exact (hMetric a (hC (hIn a ha n hn)).1 ha.2.1 n hn).symm
    · exact fun n _ u hu m => (hF₃ m).contDiffAt (hQ.mem_nhds (hTip u hu n))
    · exact fun a ha n hn => hF₃agree a (hPatch a ha) n hn
    · intro i j
      let L (p : FlatFaceRayPoint) := metricPair (K p)
        (seedBondiScreen P.q (axis i) p) (seedBondiScreen P.q (axis j) p)
      refine ⟨L,?_,?_⟩
      · intro n _ u hu m
        have hN := hQ.mem_nhds (hTip u hu n)
        have hK' := hK (u,0) (hTip u hu n).1 le_rfl n m
        -- The local product of the smooth tensor and the two screen fields.
        have hS (k : Axis) := (P.bondiScreen_smooth (axis k) m).contDiffAt hN
        exact seedBondi_pair_at hK' (hS i) (hS j)
      · intro a ha n hn
        have ha' := (hC (hIn a ha n hn)).1
        change L (a,n) = metricPair (v.1 (V (a,n))) (polarFrame P.q a n 0 (axis i))
          (polarFrame P.q a n 0 (axis j)) / a.2^4
        rw [hMetric a ha' ha.2.1 n hn,P.bondiScreen_eq ha' n (axis i),
          P.bondiScreen_eq ha' n (axis j),flatFaceMetricPair_scale]
        change L (a,n) = (a.2^2 * a.2 * a.2) * L (a,n) / a.2^4
        field_simp [ha.2.1.ne']
    · intro a ha n hn p
      have hP := hIn a ha n hn
      have ha' := (hC hP).1
      have hpO : p ∈ O := P.date a ha'
      have hXp := ((hX 1).contDiffAt (hO.mem_nhds hpO)).differentiableAt_one
      have hYp := (P.bondiCorrection_smooth hH ha' ha.2.1 hn 1).differentiableAt_one
      have hMax₂ : ‖fderiv ℝ X p‖ ≤ max M₂ 0 :=
        (hM₂ (mem_image_of_mem B₂ hP)).trans (le_max_left _ _)
      have hMax₃ : ‖fderiv ℝ Y p‖ ≤ max M₃ 0 := by
        apply ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_right _ _)
        intro w hw
        change ‖fderiv ℝ (P.bondiCorrection H) (radialMap P.q a n) w‖ ≤ _
        rw [P.bondiCorrection_fderiv_scaled hH ha' ha.2.1 hn]
        exact (hM₃ (mem_image_of_mem B₃ (show ((a,n),w) ∈ C₁ from
          ⟨hP,mem_sphere_zero_iff_norm.mpr hw⟩))).trans (le_max_left _ _)
      constructor
      · change ‖ξ (V (a,n)) - shift a.1‖ ≤ C*a.2
        rw [hF₁agree a ha' ha.2.1 n hn,norm_smul,Real.norm_eq_abs,abs_of_pos ha.2.1,mul_comm C]
        have hM₁C : M₁ ≤ C := by
          dsimp [C]
          linarith [le_max_left M₁ 0,le_max_right M₂ 0,le_max_right M₃ 0]
        exact mul_le_mul_of_nonneg_left ((hM₁ (mem_image_of_mem B₁ hP)).trans hM₁C) ha.2.1.le
      · change ‖fderiv ℝ (X+Y) p‖ ≤ C
        rw [fderiv_add hXp hYp]
        exact (norm_add_le _ _).trans (by dsimp [C]; linarith [le_max_right M₁ 0])
  · intro a ha n hn
    have hb : a ∈ P.U ×ˢ (P.S ∩ Ioi 0) := ha
    exact hMetric a ⟨hb.1,hb.2.1⟩ hb.2.2 n hn

/-- For one complete source and the two Green signs, the common axis and
Bondi corrections satisfy the canonical gauges simultaneously. The
quadratic metric coefficient has smooth extensions at the vertex. -/
theorem SeedDiamondRawInputs.signedGreen_bondiMove
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ (ξ : Four → Four) (K : FlatFaceRayPoint → Tensor),
        polarGauge D.q D.patch ξ (movePoints D.g D.field (A-R) ξ) ∧
        Bondi D (movePoints D.g D.field (A-R) ξ).1 ∧
        (∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ,
          ContDiffAt ℝ m K (a,n)) ∧
        ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
          (movePoints D.g D.field (A-R) ξ).1 (radialMap D.q a n) = a.2^2 • K (a,n) := by
  intro D J R A hR hA
  obtain ⟨ξ,K,_,hg,hb,hK,hmetric,_⟩ := P.signedGreen_bondiMove_axis hχ hz hR hA
  exact ⟨ξ,K,hg,hb,hK,hmetric⟩

end QG.Scalar.Laboratory
