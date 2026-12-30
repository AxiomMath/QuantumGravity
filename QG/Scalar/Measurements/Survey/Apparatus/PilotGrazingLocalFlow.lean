import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingMargin
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingFiniteLocalFlow

/-! Common normalized local flow for the canonical Hamiltonian. -/

noncomputable section
open WithLp Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel QG.Canonical QG.Scalar.Geometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Autonomous suspension of the actual ADM-time Hamilton equations. -/
def pilotConeSpray (g : Metric4) (a : ℝ × Space3 × Space3) : ℝ × Space3 × Space3 :=
  (1, pilotConeVector g a.1 a.2.1 a.2.2)

/-- Two joint derivatives of the full cone symbol give one joint derivative
of its exact canonical spray. Both partial derivatives are taken in their
original Cartesian variables. -/
theorem pilotConeSpray_contDiffOn {g : Metric4} {U : Set (ℝ × Space3 × Space3)}
    (hU : IsOpen U)
    (hC : ContDiffOn ℝ 2 (fun a : ℝ × Space3 × Space3 =>
      ScalarModel.Stations.coneFrequency g a.1 a.2.1 a.2.2) U) :
    ContDiffOn ℝ 1 (pilotConeSpray g) U := by
  let B (a : ℝ × Space3 × Space3) := ScalarModel.Stations.coneFrequency g a.1 a.2.1 a.2.2
  have hD := hC.fderivWithin hU.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  suffices hPos : ContDiffOn ℝ 1 (fun a => (pilotConeVector g a.1 a.2.1 a.2.2).1) U by
    suffices hCov : ContDiffOn ℝ 1 (fun a => (pilotConeVector g a.1 a.2.1 a.2.2).2) U by
      exact contDiffOn_const.prodMk (hPos.prodMk hCov)
    apply contDiffOn_euclidean.mpr
    intro i
    apply ContDiffOn.neg
    apply (hD.clm_apply (contDiffOn_const (c := ((0 : ℝ),axis i,(0 : Space3))))).congr
    intro a ha
    have hB := (hC.contDiffAt (hU.mem_nhds ha)).differentiableAt (by norm_num)
    have hInsert : HasFDerivAt (fun y : Space3 => (a.1,y,a.2.2))
        ((0 : Space3 →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Space3).prod
          (0 : Space3 →L[ℝ] Space3))) a.2.1 :=
      (hasFDerivAt_const a.1 a.2.1).prodMk ((hasFDerivAt_id a.2.1).prodMk
        (hasFDerivAt_const a.2.2 a.2.1))
    have h := hB.hasFDerivAt.comp a.2.1 hInsert
    rw [fderivWithin_of_isOpen hU ha]
    change fderiv ℝ (B ∘ fun y : Space3 => (a.1,y,a.2.2)) a.2.1 (axis i) = _
    rw [h.fderiv]
    simp
  apply contDiffOn_euclidean.mpr
  intro i
  apply (hD.clm_apply (contDiffOn_const (c := ((0 : ℝ),(0 : Space3),axis i)))).congr
  intro a ha
  have hB := (hC.contDiffAt (hU.mem_nhds ha)).differentiableAt (by norm_num)
  have hInsert : HasFDerivAt (fun p : Space3 => (a.1,a.2.1,p))
      ((0 : Space3 →L[ℝ] ℝ).prod ((0 : Space3 →L[ℝ] Space3).prod
        (ContinuousLinearMap.id ℝ Space3))) a.2.2 :=
    (hasFDerivAt_const a.1 a.2.2).prodMk ((hasFDerivAt_const a.2.1 a.2.2).prodMk
      (hasFDerivAt_id a.2.2))
  have h := hB.hasFDerivAt.comp a.2.2 hInsert
  rw [fderivWithin_of_isOpen hU ha]
  change fderiv ℝ (B ∘ fun p : Space3 => (a.1,a.2.1,p)) a.2.2 (axis i) = _
  rw [h.fderiv]
  simp

/-- A single neighborhood of the unit inward germ supplies a common time
for the attached canonical rays, with both carrier bounds and the open
annulus built into the local domain of the flow. -/
theorem exists_pilotGrazing_normalizedFlow {g : Metric4} {b lo hi T : ℝ} {n : Space3}
    (hT : 0 < T) (hb : ‖b • n‖ ∈ Ioo lo hi) (hn : ‖n‖ = 1)
    {U : Set (ℝ × Space3 × Space3)} (hU : IsOpen U) (hc : (0,b • n,-n) ∈ U)
    (hs : ContDiffOn ℝ 1 (pilotConeSpray g) U) :
    ∃ T₁ > 0, T₁ ≤ T ∧ ∃ ρ > 0, ∀ y₀ p₀ : Space3,
      ((0 : ℝ),y₀,p₀) ∈ ball (0,b • n,-n) ρ →
      ∃ y p : ℝ → Space3, ScalarModel.Stations.ray g 0 T₁ y p ∧
        y 0 = y₀ ∧ p 0 = p₀ ∧
        ∀ t ∈ Icc 0 T₁, ‖y t‖ ∈ Ioo lo hi ∧ ‖p t‖ ∈ Ioo (1 / 2) 2 := by
  let W : Set (ℝ × Space3 × Space3) :=
    {a | ‖a.2.1‖ ∈ Ioo lo hi ∧ ‖a.2.2‖ ∈ Ioo (1 / 2 : ℝ) 2}
  have hW : IsOpen W := by
    exact (isOpen_Ioo.preimage (by fun_prop : Continuous (fun a : ℝ × Space3 × Space3 => ‖a.2.1‖))).inter
      (isOpen_Ioo.preimage (by fun_prop : Continuous (fun a : ℝ × Space3 × Space3 => ‖a.2.2‖)))
  have hbase : (0,b • n,-n) ∈ U ∩ W := by
    refine ⟨hc,hb,?_⟩
    change ‖-n‖ ∈ Ioo (1 / 2 : ℝ) 2
    rw [norm_neg, hn]
    norm_num
  obtain ⟨ρ,hρ,Φ,_,hInit,hODE⟩ := exists_contDiff_local_flow (by decide : 1 ≤ (1 : ℕ))
    (hU.inter hW) (hs.mono inter_subset_left) hbase
  let T₁ := min T (ρ / 2)
  have hT₁ : 0 < T₁ := lt_min hT (half_pos hρ)
  refine ⟨T₁,hT₁,min_le_left _ _,ρ,hρ,?_⟩
  intro y₀ p₀ hStart
  let a : ℝ × Space3 × Space3 := (0,y₀,p₀)
  let y (t : ℝ) := (Φ (a,t)).2.1
  let p (t : ℝ) := (Φ (a,t)).2.2
  have hTime (t : ℝ) (ht : t ∈ Ioo (-ρ) ρ) : (Φ (a,t)).1 = t := by
    let f (s : ℝ) := (Φ (a,s)).1 - s
    have hDeriv (s : ℝ) (hs' : s ∈ Ioo (-ρ) ρ) : HasDerivAt f 0 s := by
      have hd := (hODE a hStart s hs').2.fst
      change HasDerivAt (fun s => (Φ (a,s)).1) 1 s at hd
      have h' := hd.fun_sub (hasDerivAt_id s)
      change HasDerivAt f ((1 : ℝ) - 1) s at h'
      rwa [sub_self] at h'
    have h₀ : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.mpr hρ,hρ⟩
    have hEq := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-ρ) ρ).isPreconnected
      (fun s hs' => (hDeriv s hs').differentiableAt.differentiableWithinAt)
      (fun s hs' => (hDeriv s hs').deriv) ht h₀
    have hf₀ : f 0 = 0 := by simp [f, hInit a hStart, a]
    exact sub_eq_zero.mp (hEq.trans hf₀)
  have hDate (t : ℝ) (ht : t ∈ Icc 0 T₁) : t ∈ Ioo (-ρ) ρ :=
    ⟨(neg_lt_zero.mpr hρ).trans_le ht.1, (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)⟩
  have hAnn (t : ℝ) (ht : t ∈ Icc 0 T₁) : ‖y t‖ ∈ Ioo lo hi ∧ ‖p t‖ ∈ Ioo (1 / 2) 2 :=
    (hODE a hStart t (hDate t ht)).1.2
  refine ⟨y,p,?_,?_,?_,hAnn⟩
  · intro t ht
    have hd := (hODE a hStart t (hDate t ht)).2.snd
    change HasDerivAt (fun s => (Φ (a,s)).2)
      (pilotConeVector g (Φ (a,t)).1 (y t) (p t)) t at hd
    rw [hTime t (hDate t ht)] at hd
    exact ⟨norm_pos_iff.mp ((by norm_num : 0 < (1 : ℝ) / 2).trans (hAnn t ht).2.1),
      hd.fst, hd.snd⟩
  · simp [y,hInit a hStart,a]
  · simp [p,hInit a hStart,a]

private theorem coneVector_scale
    {g : Metric4} {v V : ℝ → ℝ → ℝ} {lo hi t K : ℝ} {y p : Space3}
    (symbol : ∀ z : Space3, ‖z‖ ∈ Ioo lo hi →
      ∀ q, ScalarModel.Stations.coneFrequency g t z q = pilotRadialCone v V t z q)
    (hy : y ≠ 0) (hp : p ≠ 0) (hz : ‖y‖ ∈ Ioo lo hi)
    (hv : DifferentiableAt ℝ (v t) ‖y‖) (hV : DifferentiableAt ℝ (V t) ‖y‖) (hK : 0 < K) :
    pilotConeVector g t y (K • p) =
      ((pilotConeVector g t y p).1, K • (pilotConeVector g t y p).2) := by
  rw [pilotGrazing_cone_vector symbol hy (smul_ne_zero hK.ne' hp) hz hv hV,
    pilotGrazing_cone_vector symbol hy hp hz hv hV]
  simp only [norm_smul, Real.norm_of_nonneg hK.le, real_inner_smul_right,
    smul_add, smul_smul]
  congr 2
  · field_simp [hK.ne']
  · ring_nf
  · rw [mul_comm (V t ‖y‖ / ‖y‖) K]

/-- A positive Euclidean carrier scaling preserves the position on the actual
canonical ray. The covector grows by precisely the original carrier factor. -/
theorem pilotGrazing_ray_scale {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b : ℝ} {z : Label} {G : Canonical.Null.Diamond e b z}
    (J : PilotGrazingChart G) {T K : ℝ} {y p : ℝ → Space3}
    (hT : T ≤ J.T) (hK : 0 < K) (hray : ScalarModel.Stations.ray G.g 0 T y p)
    (hAnn : ∀ t ∈ Icc 0 T, ‖y t‖ ∈ Ioo J.lo J.hi) :
    ScalarModel.Stations.ray G.g 0 T y (fun t => K • p t) := by
  intro t ht
  obtain ⟨hp, hy', hp'⟩ := hray t ht
  have ht' : t ∈ Icc 0 J.T := ⟨ht.1,ht.2.trans hT⟩
  have hAnn' := hAnn t ht
  obtain ⟨hv,hV⟩ := J.radial_smooth t ht' _ hAnn'
  have hy : y t ≠ 0 := norm_pos_iff.mp (J.radius_pos.trans hAnn'.1)
  have he := coneVector_scale (J.radial_symbol t ht') hy hp hAnn' hv hV hK
  change HasDerivAt y (pilotConeVector G.g t (y t) (p t)).1 t at hy'
  change HasDerivAt p (pilotConeVector G.g t (y t) (p t)).2 t at hp'
  refine ⟨smul_ne_zero hK.ne' hp,?_,?_⟩
  · change HasDerivAt y (pilotConeVector G.g t (y t) (K • p t)).1 t
    rw [he]
    exact hy'
  · change HasDerivAt (fun t => K • p t) (pilotConeVector G.g t (y t) (K • p t)).2 t
    rw [he]
    exact hp'.const_smul K

private def PilotGrazingChart.restrict {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b : ℝ} {z : Label} {G : Canonical.Null.Diamond e b z}
    (J : PilotGrazingChart G) {T : ℝ} (hT : 0 < T) (h : T ≤ J.T) : PilotGrazingChart G := {
  J with
  T := T
  time_pos := hT
  face := fun t ht => J.face t ⟨ht.1,ht.2.trans h⟩
  face_ode := fun t ht => J.face_ode t ⟨ht.1,ht.2.trans h⟩
  radial_symbol := fun t ht => J.radial_symbol t ⟨ht.1,ht.2.trans h⟩
  radial_smooth := fun t ht => J.radial_smooth t ⟨ht.1,ht.2.trans h⟩
  speed := fun t ht => J.speed t ⟨ht.1,ht.2.trans h⟩
  inward_lip := fun t ht => J.inward_lip t ⟨ht.1,ht.2.trans h⟩
}

/-- A uniform family of actual predicted canonical rays for the literal launch. The chart
and a smooth signed germ of its canonical spray supply the geometry. Each positive carrier
uses the same attained time and annulus bounds. -/
theorem exists_pilotGrazing_predictedRay {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b : ℝ} {z : Label} {G : Canonical.Null.Diamond e b z}
    (J : PilotGrazingChart G) (D : PilotSettings.Design) (O : ScalarModel.Null.Disk) (hb : b ∈ Ioo J.lo J.hi)
    {U : Set (ℝ × Space3 × Space3)} (hU : IsOpen U) (hc : (0,b • O.center,-O.center) ∈ U)
    (hs : ContDiffOn ℝ 2 (fun a : ℝ × Space3 × Space3 =>
      ScalarModel.Stations.coneFrequency G.g a.1 a.2.1 a.2.2) U) :
    ∃ τ > 0, τ ≤ J.T ∧ ∀ᶠ N : ℕ in atTop, ∀ K > 0, ∃ y p : ℝ → Space3,
      ScalarModel.Stations.ray G.g 0 τ y p ∧
      y 0 = (b - D.depth / N) • O.center ∧
      b - ‖y 0‖ = D.depth / N ∧ ‖p 0‖ = K ∧
      1 - (⟪y 0,p 0⟫_ℝ / (‖y 0‖ * K)) ^ 2 = D.grazingSine ^ 2 / N ∧
      StationPlacement.direction (y 0) = O.center ∧
      ∀ t ∈ Icc 0 τ,
        ‖y t‖ ∈ Ioo J.lo J.hi ∧ K / 2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2 * K ∧
        D.depth / (2 * N) ≤ J.R t - ‖y t‖ ∧ J.R t - ‖y t‖ ≤ 2 * D.depth / N ∧
        ⟪y t,p t⟫_ℝ < 0 ∧
        Metric.ball (StationPlacement.direction (y t)) (O.radius / 2) ⊆ O.region := by
  have hb' : 0 < b := J.radius_pos.trans hb.1
  have hRim : ‖b • O.center‖ ∈ Ioo J.lo J.hi := by
    rwa [norm_smul, Real.norm_of_nonneg hb'.le, O.unit, mul_one]
  obtain ⟨T₁,hT₁,hT₁J,ρ,hρ,hFlow⟩ := exists_pilotGrazing_normalizedFlow J.time_pos hRim O.unit hU hc
    (pilotConeSpray_contDiffOn hU hs)
  let J₁ := J.restrict hT₁ hT₁J
  let S := (b / (J.lo * (1 / 2))) ^ 2 * D.grazingSine ^ 2
  obtain ⟨τ,hτ,hτ₁,hMargin⟩ := pilotGrazing_ray_margin J₁ D O
    (by norm_num : 0 < (1 : ℝ) / 2)
  refine ⟨τ,hτ,hτ₁.trans hT₁J,?_⟩
  have hBig : ∀ᶠ N : ℕ in atTop, max 1 (2 * S) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_pilotGrazingLaunch_near D O hb' hρ, hBig] with N hNear hN
  intro K hK
  obtain ⟨y₀,q₀,hNear,hY₀,hYpos,hDepth,hQ₀,hIn,hSine,hCenter⟩ := hNear
  obtain ⟨y,q,hRay,hY,hQ,hAnn⟩ := hFlow y₀ q₀ hNear
  let p (t : ℝ) : Space3 := K • q t
  have hRay' : ScalarModel.Stations.ray G.g 0 T₁ y p :=
    pilotGrazing_ray_scale J hT₁J hK hRay (fun t ht => (hAnn t ht).1)
  have hP (t : ℝ) : ‖p t‖ = K * ‖q t‖ := by
    dsimp only [p]
    rw [norm_smul, Real.norm_of_nonneg hK.le]
  have hP₀ : ‖p 0‖ = K := by rw [hP,hQ,hQ₀,mul_one]
  have hIn' : ⟪y 0,p 0⟫_ℝ < 0 := by
    dsimp only [p]
    rw [real_inner_smul_right, hY, hQ]
    exact mul_neg_of_pos_of_neg hK hIn
  have hSine' : 1 - (⟪y 0,p 0⟫_ℝ / (‖y 0‖ * K)) ^ 2 = D.grazingSine ^ 2 / N := by
    dsimp only [p]
    have he : K * ⟪y₀,q₀⟫_ℝ / (‖y₀‖ * K) = ⟪y₀,q₀⟫_ℝ / ‖y₀‖ := by
      field_simp
    rwa [real_inner_smul_right, hY, hQ, he]
  have hCompare (t : ℝ) (ht : t ∈ Icc 0 T₁) :
      ‖y t‖ ∈ Ioo J.lo J.hi ∧ (1 / 2 : ℝ) * K ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2 * K := by
    have h := hAnn t ht
    rw [hP, mul_comm (1 / 2 : ℝ), mul_comm (2 : ℝ)]
    exact ⟨h.1,mul_le_mul_of_nonneg_left h.2.1.le hK.le,mul_le_mul_of_nonneg_left h.2.2.le hK.le⟩
  have hReached := hMargin hN hK hRay' (fun t ht => ⟨(hCompare t ht).1,(hCompare t ht).2.1⟩)
    (hY ▸ hDepth) hP₀ hIn' hSine' (hY ▸ hCenter)
  have hSub : Icc (0 : ℝ) τ ⊆ Icc 0 T₁ := Icc_subset_Icc_right hτ₁
  refine ⟨y,p,fun t ht => hRay' t (hSub ht),hY.trans hY₀,hY ▸ hDepth,hP₀,hSine',hY ▸ hCenter,?_⟩
  intro t ht
  obtain ⟨hAnn',hLower,hUpper⟩ := hCompare t (hSub ht)
  obtain ⟨hGap,hGap',hInward,_,hDisk⟩ := hReached t ht
  exact ⟨hAnn',by linarith,hUpper,hGap,hGap',hInward,hDisk⟩

end QG.Scalar.Laboratory.NativePilotAdmission
