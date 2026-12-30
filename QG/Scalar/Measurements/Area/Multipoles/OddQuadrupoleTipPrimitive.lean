import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical
import QG.Canonical.FlatCone
import QG.Scalar.Geometry.Spacetime.NormalGaussVariation

/-! The vertex-anchored tensor primitive for the odd quadrupole. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Matrix Topology

namespace QG.Scalar.Laboratory

open private annular_free_scalar_continuous continuousAt_matched_ray position_real_smul
  hasDerivAt_mul_at_zero from QG.Scalar.Measurements.Area.Modular.AreaInverse
open private connectionAlong_comm metricPair_comm from QG.Scalar.Geometry.Spacetime.NormalGaussVariation

open QG.Scalar.Geometry QG.Scalar.Fields Gauge

set_option maxHeartbeats 800000 in
/-- The angular variation of a null affine-geodesic family is orthogonal
to the generator when its mixed coefficient vanishes at the vertex.
The evolution is used only at interior positive affine parameters. -/
theorem forwardNull_gauss_variation {O : Set Four} (hO : IsOpen O) {g : Metric4}
    (hSym : ∀ x ∈ O, (g x)ᵀ = g x) (hDet : ∀ x ∈ O, IsUnit (g x).det)
    (hG : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun q => g q i j) x)
    {I : Set ℝ} (hI : IsOpen I) (hI₀ : (0 : ℝ) ∈ I) {b : ℝ} (hb : 0 < b)
    {Z : ℝ × ℝ → Four × Four} (hZ : ContDiffOn ℝ 2 Z (I ×ˢ Ioo 0 b))
    (hIn : ∀ s ∈ I, ∀ t ∈ Ioo (0 : ℝ) b, (Z (s,t)).1 ∈ O)
    (hGeod : ∀ s ∈ I, ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt (fun u => Z (s,u)) (geodesicSpray g (Z (s,t))) t)
    (hNull : ∀ s ∈ I, ∀ t ∈ Ioo (0 : ℝ) b,
      metricPair (g (Z (s,t)).1) (Z (s,t)).2 (Z (s,t)).2 = 0)
    (hTip : Tendsto (fun t => metricPair (g (Z (0,t)).1) (Z (0,t)).2
      (fderiv ℝ (fun p => (Z p).1) (0,t) (1,0))) (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) b) :
    metricPair (g (Z (0,t)).1) (Z (0,t)).2 (deriv (fun s => (Z (s,t)).1) 0) = 0 := by
  let X (p : ℝ × ℝ) := (Z p).1
  let V (p : ℝ × ℝ) := (Z p).2
  let Y (u : ℝ) := fderiv ℝ X (0,u) (1,0)
  let D (u : ℝ) := fderiv ℝ V (0,u) (1,0)
  let M (u : ℝ) := metricPair (g (X (0,u))) (V (0,u)) (Y u)
  have hX : ContDiffOn ℝ 2 X (I ×ˢ Ioo 0 b) := hZ.fst
  have hV : ContDiffOn ℝ 2 V (I ×ˢ Ioo 0 b) := hZ.snd
  have hTime (s : ℝ) (hs : s ∈ I) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) b) :
      HasDerivAt (fun v => X (s,v)) (V (s,u)) u := (hGeod s hs u hu).fst
  have hXvar (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) b) : HasDerivAt (fun s => X (s,u)) (Y u) 0 := by
    have hAt := hX.contDiffAt ((hI.prod isOpen_Ioo).mem_nhds
      (show ((0 : ℝ),u) ∈ I ×ˢ Ioo 0 b from ⟨hI₀,hu⟩))
    exact (hAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) u))
  have hVvar (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) b) : HasDerivAt (fun s => V (s,u)) (D u) 0 := by
    have hAt := hV.contDiffAt ((hI.prod isOpen_Ioo).mem_nhds
      (show ((0 : ℝ),u) ∈ I ×ˢ Ioo 0 b from ⟨hI₀,hu⟩))
    exact (hAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) u))
  have hM (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) b) : HasDerivAt M 0 u := by
    have hx := hIn 0 hI₀ u hu
    have hSwap := connectionAlong_comm (Filter.mem_of_superset (hO.mem_nhds hx) fun p hp => hSym p hp)
      (Y u) (V (0,u))
    let W := D u + connectionAlong g (X (0,u)) (Y u) (V (0,u))
    have hEnergy := hasDerivAt_metricPair_covariant hO hSym hx (hDet _ hx) (hG _ hx)
      (hXvar u hu) (hVvar u hu) (hVvar u hu)
    have hEnergy₀ : HasDerivAt (fun s => metricPair (g (X (s,u))) (V (s,u)) (V (s,u))) 0 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [hI.mem_nhds hI₀] with s hs
      exact hNull s hs u hu
    have hW : metricPair (g (X (0,u))) (V (0,u)) W = 0 := by
      have he := hEnergy.unique hEnergy₀
      change metricPair (g (X (0,u))) W (V (0,u)) +
        metricPair (g (X (0,u))) (V (0,u)) W = 0 at he
      rw [metricPair_comm (hSym _ hx) W (V (0,u))] at he
      linarith only [he]
    have hVar := hasDerivAt_positionVariation hI isOpen_Ioo hZ.fst hTime hI₀ hu
    have hVel := (hGeod 0 hI₀ u hu).snd
    have he := hasDerivAt_metricPair_covariant hO hSym hx (hDet _ hx) (hG _ hx)
      (hTime 0 hI₀ u hu) hVel hVar
    change HasDerivAt M (metricPair (g (X (0,u)))
      (-connectionAlong g (X (0,u)) (V (0,u)) (V (0,u)) +
        connectionAlong g (X (0,u)) (V (0,u)) (V (0,u))) (Y u) +
      metricPair (g (X (0,u))) (V (0,u))
        (D u + connectionAlong g (X (0,u)) (V (0,u)) (Y u))) u at he
    have hZero : metricPair (g (X (0,u))) 0 (Y u) = 0 := by
      simp [metricPair, show at4 (0 : Four) = 0 from funext (Fin.cases rfl fun _ => rfl)]
    rw [neg_add_cancel, hZero, zero_add, ← hSwap, show D u +
      connectionAlong g (X (0,u)) (Y u) (V (0,u)) = W from rfl, hW] at he
    exact he
  have hConst : M =ᶠ[𝓝[>] (0 : ℝ)] fun _ => M t := by
    filter_upwards [Ioo_mem_nhdsGT hb] with u hu
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun u hu => (hM u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hM u hu).deriv) hu ht
  have hValue : M t = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' hConst.symm) hTip
  rw [(hXvar t ht).deriv]
  exact hValue

private theorem annularFreeComponent_continuous (c : Constants) {z : Amp} (hz : Annular z)
    (i : Component) :
    Continuous (fun p : Four => position (freeFlight p.1 (toEnergy c z)) i p.2) := by
  let f : Amp := fun k => Sum.elim (fun _ => 0) (fun _ => z k i)
  have hf : Annular f := by
    refine ⟨⟨?_, ae_of_all _ ?_⟩, ?_, ?_⟩
    · intro a
      cases a with
      | inl p => exact MemLp.zero
      | inr u => exact hz.1.1 i
    · intro k
      simp [Screen, f, tt]
    · intro a m
      cases a with
      | inl p => exact contDiff_const
      | inr u => exact hz.2.1 i m
    · obtain ⟨s,t,hs,hst,hz₀⟩ := hz.2.2
      refine ⟨s,t,hs,hst,fun k hk => ?_⟩
      funext a
      cases a <;> simp [f, hz₀ k hk]
  have hFlight (t : ℝ) (k : Space3) :
      freeFlight t (toEnergy c f) k sc = freeFlight t (toEnergy c z) k i := by
    simp only [freeFlight, toEnergy, weightedAmp, Pi.smul_apply, f, sc, Sum.elim_inr]
  have hPosition (p : Four) : position (freeFlight p.1 (toEnergy c f)) sc p.2 =
      position (freeFlight p.1 (toEnergy c z)) i p.2 := by
    simp only [position, realMate, hFlight]
  exact (annular_free_scalar_continuous c hf).congr hPosition

/-- In the canonical TT metric the spatial entry varies by the free position
wave at the undeformed matched ray. All lapse and shift entries are constant. -/
theorem oddQuadrupole_matchedSpatialMetric_hasDerivAt {c : Constants} {I : Band}
    {z : Amp} (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (n : Angle) {r : ℝ} (hr : 0 < r) (i j : Axis) :
    HasDerivAt (fun a => Canonical.FlatCone.metric c z a (U a n.val r) i.succ j.succ)
      (c.kappa * position (freeFlight (2 * I.center - r) (toEnergy c z)) (tt i j) (r • n.val)) 0 := by
  let F (p : Four) := position (freeFlight p.1 (toEnergy c z)) (tt i j) p.2
  have hc := (annularFreeComponent_continuous c hz (tt i j)).continuousAt.comp
    (continuousAt_matched_ray hU n hr)
  have h := (hasDerivAt_mul_at_zero hc).const_mul c.kappa |>.const_add (kr i j)
  have hPoint : U 0 n.val r = (2 * I.center - r, r • n.val) := by
    rw [hU.1]
    change (2 * I.center + r * (-1), 0 + r • n.val) = _
    simp [sub_eq_add_neg]
  have hEq (a : ℝ) : Canonical.FlatCone.metric c z a (U a n.val r) i.succ j.succ =
      kr i j + c.kappa * (a * F (U a n.val r)) := by
    simp [Canonical.FlatCone.metric, metricPath, liftMetric, assemble, spatialMetric,
      Canonical.FlatCone.wave, position_real_smul, F]
  simp_rw [hEq]
  change HasDerivAt (fun a => kr i j + c.kappa * (a * F (U a n.val r)))
    (c.kappa * F (2 * I.center - r, r • n.val)) 0
  rw [← hPoint]
  exact h

/-- The three projected radial equations imply the generator-gauge strain
law. `q`, `qₜ` and `qᵣ` are the mixed TT moment and its two spacetime
derivatives restricted to the marked cone. `v` is the tangential ray
variation divided by `κ r`. -/
theorem oddQuadrupole_strainLaw_of_projectedEquations {q qₜ qᵣ v : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) (hₜ : DifferentiableAt ℝ qₜ r)
    (hq : HasDerivAt q (qᵣ r - qₜ r) r)
    (hᵣ : HasDerivAt qᵣ (-deriv qₜ r - 4 / r * qᵣ r + 4 / r ^ 2 * q r) r)
    (hv : HasDerivAt v (-q r / r) r) :
    let strain := fun x => -(x * qᵣ x + 3 * q x + 4 * v x) / Real.sqrt 12
    let master := fun x => x ^ 2 * qₜ x / Real.sqrt 12
    DifferentiableAt ℝ strain r ∧ DifferentiableAt ℝ (fun x => x * master x) r ∧
      r ^ 2 * deriv strain r = deriv (fun x => x * master x) r := by
  intro strain master
  have hStrain := (((((hasDerivAt_id' r).mul hᵣ).add (hq.const_mul 3)).add
    (hv.const_mul 4)).neg).div_const (Real.sqrt 12)
  have hMaster := (hasDerivAt_id' r).mul ((((hasDerivAt_id' r).pow 2).mul
    hₜ.hasDerivAt).div_const (Real.sqrt 12))
  change HasDerivAt strain _ r at hStrain
  change HasDerivAt (fun x => x * master x) _ r at hMaster
  refine ⟨hStrain.differentiableAt, hMaster.differentiableAt, ?_⟩
  rw [hStrain.deriv, hMaster.deriv]
  change r ^ 2 * (-(1 * qᵣ r + r * (-deriv qₜ r - 4 / r * qᵣ r + 4 / r ^ 2 * q r) +
    3 * (qᵣ r - qₜ r) + 4 * (-q r / r)) / Real.sqrt 12) =
    1 * (r ^ 2 * qₜ r / Real.sqrt 12) + r *
      (((2 : ℝ) * r ^ (2 - 1) * 1 * qₜ r + r ^ 2 * deriv qₜ r) / Real.sqrt 12)
  field_simp [hr.ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 12)]
  ring

/-- Recover the master profile from the generator-gauge strain identity.
The boundary premise is the vanishing of the weighted vertex term. -/
theorem tensorT_radiusStrain_eq_of_master {strain master : ℝ → ℝ}
    (hRead : ContinuousOn (fun r => r * strain r) (Ici 0))
    (hTip : Tendsto (fun r => r ^ 2 * strain r - r * master r) (𝓝[>] 0) (𝓝 0))
    (hStrain : ∀ r > 0, DifferentiableAt ℝ strain r)
    (hMaster : ∀ r > 0, DifferentiableAt ℝ (fun x => x * master x) r)
    (hLaw : ∀ r > 0, r ^ 2 * deriv strain r = deriv (fun x => x * master x) r) :
    EqOn (tensorT (fun r => r * strain r)) master (Ioi 0) := by
  let G (r : ℝ) := r ^ 2 * strain r - r * master r
  have hG (r : ℝ) (hr : 0 < r) : HasDerivAt G (2 * (r * strain r)) r := by
    have h := (((hasDerivAt_id' r).pow 2).mul (hStrain r hr).hasDerivAt).sub
      (hMaster r hr).hasDerivAt
    refine h.congr_deriv ?_
    change (2 : ℝ) * r ^ (2 - 1) * 1 * strain r + r ^ 2 * deriv strain r -
      deriv (fun x => x * master x) r = _
    rw [← hLaw r hr]
    ring
  intro r hr
  have hr₀ : 0 < r := hr
  have hInt : IntervalIntegrable (fun x => x * strain x) volume 0 r :=
    (hRead.mono fun _ hx => hx.1).intervalIntegrable_of_Icc hr₀.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr₀
    (fun x hx => hG x hx.1) (hInt.const_mul 2) hTip
    ((hG r hr₀).continuousAt.continuousWithinAt.tendsto)
  rw [intervalIntegral.integral_const_mul, sub_zero] at hFTC
  change tensorT (fun x => x * strain x) r = master r
  unfold tensorT
  dsimp only [G] at hFTC
  field_simp [hr₀.ne']
  linear_combination -hFTC

/-- The frozen non-scalar profile uses the same vertex-anchored primitive. -/
theorem oddQuadrupoleProfile_eq_master_of_strain (c : Constants) (H : Harmonics)
    (z : Amp) (U : ℝ → Rays) (j : Fin 5) {strain master : ℝ → ℝ}
    (hVariation : EqOn
      (fun r => variationTrace c H (Canonical.FlatCone.metric c z)
        (fun a => scalarPath (Canonical.FlatCone.wave c z a)) U r (oddQuadrupoleMode j))
      (fun r => r * strain r) (Ici 0))
    (hRead : ContinuousOn (fun r => r * strain r) (Ici 0))
    (hTip : Tendsto (fun r => r ^ 2 * strain r - r * master r) (𝓝[>] 0) (𝓝 0))
    (hStrain : ∀ r > 0, DifferentiableAt ℝ strain r)
    (hMaster : ∀ r > 0, DifferentiableAt ℝ (fun x => x * master x) r)
    (hLaw : ∀ r > 0, r ^ 2 * deriv strain r = deriv (fun x => x * master x) r) :
    EqOn (Canonical.FlatCone.profile c H z U (oddQuadrupoleMode j)) master (Ioi 0) := by
  intro r hr
  have hr₀ : 0 < r := hr
  have hn : (oddQuadrupoleMode j).type ≠ .scalar := by change Species.odd ≠ .scalar; decide
  simp only [Canonical.FlatCone.profile, transformShape, ite_eq_right hn]
  have hEq := tensorT_radiusStrain_eq_of_master hRead hTip hStrain hMaster hLaw hr
  unfold tensorT at hEq ⊢
  rw [hVariation hr₀.le]
  have hi : (∫ x in (0 : ℝ)..r, variationTrace c H (Canonical.FlatCone.metric c z)
      (fun a => scalarPath (Canonical.FlatCone.wave c z a)) U x (oddQuadrupoleMode j)) =
      ∫ x in (0 : ℝ)..r, x * strain x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hr₀.le] at hx
    exact hVariation hx.1
  rw [hi]
  exact hEq

end QG.Scalar.Laboratory
