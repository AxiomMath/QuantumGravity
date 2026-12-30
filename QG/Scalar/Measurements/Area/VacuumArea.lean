import QG.Scalar.Measurements.Area.SharpArea
import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Geometry.Dirichlet.Descent
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Exact round-screen area of the matched vacuum cone. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ENNReal Matrix

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

private theorem at4_eq_zero {v : Four} (h : ∀ i, at4 v i = 0) : v = 0 := by
  apply Prod.ext
  · exact h 0
  · apply PiLp.ext
    exact fun i => h i.succ

private theorem vacuumConnection (g : Tensor) (p : Four) (i j k : Index) :
    connection (fun _ => g) p i j k = 0 := by
  simp [connection, d4]

/-- The interior geodesic equation fixes a constant velocity. The matched
vertex derivative identifies that velocity on the closed interval. -/
private theorem affine_of_const_metric {g : Tensor} {u : ℝ → Four} {b : ℝ}
    (hb : 0 < b) (hGeo : geodesic (fun _ => g) u (Icc 0 b))
    {tip v : Four} (hTip : u 0 = tip) (hv : HasDerivWithinAt u v (Icc 0 b) 0) :
    ∀ t ∈ Icc 0 b, u t = tip + t • v := by
  let s := Ioo (0 : ℝ) b
  have hOpen : IsOpen s := isOpen_Ioo
  have hCv : Convex ℝ s := convex_Ioo _ _
  have hDiff : ∀ t ∈ s, ContDiffAt ℝ 2 u t := by
    intro t ht
    exact ((hGeo.1 2).mono Ioo_subset_Icc_self).contDiffAt (hOpen.mem_nhds ht)
  have hAccel (t : ℝ) (ht : t ∈ s) : deriv (deriv u) t = 0 := by
    apply at4_eq_zero
    intro i
    have h := hGeo.2 t (Ioo_subset_Icc_self ht) i
    simpa [vacuumConnection, show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ,
      iteratedDeriv_one] using h
  let t₀ := b/2
  have ht₀ : t₀ ∈ s := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let v₀ := deriv u t₀
  have hVelocity (t : ℝ) (ht : t ∈ s) : deriv u t = v₀ := by
    have hD : ∀ z ∈ s, DifferentiableAt ℝ (deriv u) z :=
      fun z hz => (((hDiff z hz).fderiv_right (m := 1) (by decide)).differentiableAt
        (by decide)).clm_apply (differentiableAt_const _)
    refine hCv.is_const_of_fderivWithin_eq_zero (fun z hz => (hD z hz).differentiableWithinAt)
      (fun z hz => ?_) ht ht₀
    have hd : HasDerivAt (deriv u) 0 z := by rw [← hAccel z hz]; exact (hD z hz).hasDerivAt
    rw [hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hOpen.uniqueDiffWithinAt hz)]
    simp
  let q := fun t : ℝ => u t - t • v₀
  have hQ (t : ℝ) (ht : t ∈ s) : HasDerivAt q 0 t := by
    have hd := ((hDiff t ht).differentiableAt (by decide)).hasDerivAt
    have hvAt : HasDerivAt (fun x : ℝ => x • v₀) v₀ t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v₀
    have hDifference := (hd.sub hvAt).congr_deriv (by rw [hVelocity t ht, sub_self])
    exact hDifference.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have he : EqOn q (fun _ => q t₀) s := by
    intro t ht
    refine hCv.is_const_of_fderivWithin_eq_zero
      (fun z hz => (hQ z hz).differentiableAt.differentiableWithinAt) (fun z hz => ?_) ht ht₀
    rw [(hQ z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hOpen.uniqueDiffWithinAt hz)]
    simp
  have hc : closure s = Icc 0 b := closure_Ioo hb.ne
  have hOn : EqOn q (fun _ => q t₀) (Icc 0 b) := by
    exact he.of_subset_closure ((hGeo.1 0).continuousOn.sub
      (continuous_id.smul continuous_const).continuousOn) continuousOn_const
      Ioo_subset_Icc_self (by rw [hc])
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hBase : q t₀ = tip := by simpa [q, hTip] using (hOn h0).symm
  have hAffine : EqOn u (fun t : ℝ => tip + t • v₀) (Icc 0 b) := by
    intro t ht
    exact sub_eq_iff_eq_add.mp ((hOn ht).trans hBase)
  have hv₀ : HasDerivWithinAt u v₀ (Icc 0 b) 0 := by
    have hl : HasDerivAt (fun t : ℝ => tip + t • v₀) v₀ 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v₀).const_add tip
    exact hl.hasDerivWithinAt.congr_of_mem hAffine h0
  have hu := (uniqueDiffOn_Icc hb) 0 h0
  have hEq : v = v₀ := (hv.derivWithin hu).symm.trans (hv₀.derivWithin hu)
  intro t ht
  exact hEq ▸ hAffine ht

private theorem minkowski_pair_smul (r : ℝ) (v w : Four) :
    minkowski (r • v) (r • w) = r^2 * minkowski v w := by
  simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    real_inner_smul_left, real_inner_smul_right]
  ring

private theorem orthogonal_path {n z : Space3} (hn : ‖n‖ = 1) (hz : ⟪n,z⟫_ℝ = 0) :
    ∃ p : ℝ → Space3, p 0 = n ∧ HasDerivAt p z 0 ∧ ∀ t, ‖p t‖ = 1 := by
  let a (t : ℝ) := 1 + t^2 * ‖z‖^2
  let p (t : ℝ) := (Real.sqrt (a t))⁻¹ • (n + t • z)
  have ha₀ : a 0 = 1 := by simp [a]
  have ha : HasDerivAt a 0 0 := by
    simpa [a] using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖z‖^2)).const_add 1
  have haPos (t : ℝ) : 0 < a t := by dsimp [a]; positivity
  have hInv : HasDerivAt (fun t => (Real.sqrt (a t))⁻¹) 0 0 := by
    exact ((ha.sqrt (haPos 0).ne').inv (Real.sqrt_pos.mpr (haPos 0)).ne').congr_deriv
      (by simp)
  have hPath : HasDerivAt p z 0 := by
    have h := (hInv.smul (((hasDerivAt_id (0 : ℝ)).smul_const z).const_add n)).congr_deriv
      (show _ = z by simp only [id_eq, ha₀, Real.sqrt_one, inv_one, one_smul, zero_smul, add_zero])
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  refine ⟨p, by simp [p, ha₀], hPath, fun t => ?_⟩
  have hSq : ‖n + t • z‖^2 = a t := by
    rw [norm_add_sq_real, real_inner_smul_right, hz, hn, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    simp [a]
  change ‖(Real.sqrt (a t))⁻¹ • (n + t • z)‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (haPos t))),
    ← Real.sqrt_sq (norm_nonneg (n + t • z)), hSq, inv_mul_cancel₀ (Real.sqrt_pos.mpr (haPos t)).ne']

/-- Read the angular derivative along a curve that remains on the sphere,
where the affine ray formula holds. -/
private theorem tangent_screen_derivative {U : Rays} {tip : Four} {r : ℝ}
    {E : Four →L[ℝ] Four} (hRay : ∀ n, ‖n‖ = 1 → U n r = tip + r • E (-1,n))
    {n z : Space3} (hn : ‖n‖ = 1) (hz : ⟪n,z⟫_ℝ = 0)
    (hDiff : DifferentiableAt ℝ (fun m => U m r) n) :
    fderiv ℝ (fun m => U m r) n z = r • E (0,z) := by
  obtain ⟨p, hp, hp', hpSphere⟩ := orthogonal_path hn hz
  have hDF : HasFDerivAt (fun m => U m r) (fderiv ℝ (fun m => U m r) n) (p 0) :=
    hp ▸ hDiff.hasFDerivAt
  have hD : HasDerivAt (fun t => U (p t) r)
      (fderiv ℝ (fun m => U m r) n z) 0 :=
    hDF.comp_hasDerivAt (0:ℝ) hp'
  have hPair : HasDerivAt (fun t => ((-1 : ℝ), p t)) (0,z) 0 :=
    (hasDerivAt_const (0:ℝ) (-1:ℝ)).prodMk hp'
  have hLin : HasDerivAt (fun t => tip + r • E (-1,p t)) (r • E (0,z)) 0 :=
    ((E.hasFDerivAt.comp_hasDerivAt 0 hPair).const_smul r).const_add tip
  exact hD.unique (hLin.congr_of_eventuallyEq
    (Eventually.of_forall fun t => hRay (p t) (hpSphere t)))

private theorem tangent_axis_inner (n : Space3) (hn : ‖n‖ = 1) (i j : Axis) :
    ⟪axis i - n i • n, axis j - n j • n⟫_ℝ = Project n i j := by
  have hn' := real_inner_self_eq_norm_sq n
  have hr (i : Axis) : ⟪n,axis i⟫_ℝ = n i := by simp [axis, EuclideanSpace.inner_single_right]
  have hl (i : Axis) : ⟪axis i,n⟫_ℝ = n i := by rw [real_inner_comm, hr]
  have hii : ⟪axis i,axis j⟫_ℝ = kr i j := by
    simp [axis, EuclideanSpace.inner_single_left, kr]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hl, hr, hii, hn', Project, Matrix.of_apply, hn, one_pow, div_one]
  ring

private theorem tangent_axis_orthogonal (n : Space3) (hn : ‖n‖ = 1) (i : Axis) :
    ⟪n,axis i - n i • n⟫_ℝ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  simp [axis, EuclideanSpace.inner_single_right]

private theorem round_screen_det {n : Space3} (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 < r) :
    ((r^2 : ℝ) • Project n + 1 - Project n).det = r^4 := by
  let u : Axis → ℝ := fun i => (1/(r^2)-1) * n i
  let v : Axis → ℝ := fun i => n i
  have hMatrix : (r^2 : ℝ) • Project n + 1 - Project n =
      (r^2 : ℝ) • (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Project, Matrix.of_apply,
      hn, one_pow, div_one, smul_eq_mul, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, u, v, Matrix.one_apply, kr]
    split_ifs <;> field_simp <;> ring
  have hNorm : ∑ i : Axis, n i * n i = 1 := by
    have h := real_inner_self_eq_norm_sq n
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hn] at h
    simpa only [star_trivial, one_pow] using h
  have hDot : v ⬝ᵥ u = 1/(r^2)-1 := by
    simp only [dotProduct, u, v, mul_left_comm, ← Finset.mul_sum, hNorm, mul_one]
  rw [hMatrix, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, hDot]
  norm_num [Fintype.card_fin]
  field_simp

private theorem solid_mass : solid.real univ = 4 * Real.pi := by
  rw [Measure.real, solid, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

private def vacuumTensor : Tensor := assemble 1 1 0

private theorem flatScreen_area {c : Constants} {φ : Function4}
    {U : Rays} {tip : Four} {b r : ℝ} (hr : 0 < r) (hrb : r ≤ b)
    (hCone : coneCondition c (fun _ => vacuumTensor) φ tip b U)
    (E : Four →L[ℝ] Four) (hFrame : ∀ v w, metricPair vacuumTensor (E v) (E w) = minkowski v w)
    (hObserved : ∀ n, ‖n‖ = 1 → U n 0 = tip ∧ HasDerivWithinAt (U n) (E (-1,n)) (Icc 0 b) 0) :
    area (fun _ => vacuumTensor) U r = 4 * Real.pi * r^2 := by
  have hb : 0 < b := hr.trans_le hrb
  have hr' : r ∈ Icc 0 b := ⟨hr.le, hrb⟩
  obtain ⟨_, _, _, hSmooth, hGeo⟩ := hCone
  have hRays (n : Space3) (hn : ‖n‖ = 1) : U n r = tip + r • E (-1,n) :=
    affine_of_const_metric hb (hGeo n hn).2.2.1 (hObserved n hn).1 (hObserved n hn).2 r hr'
  let S := {n : Space3 | 0 < ‖n‖}
  have hOpen : IsOpen S := isOpen_lt continuous_const continuous_norm
  have hDiff : DifferentiableOn ℝ (fun n => U n r) S := by
    have hMap : MapsTo (fun n : Space3 => (n,r)) S (S ×ˢ Icc 0 b) :=
      fun n hn => ⟨hn,hr'⟩
    have hPair : ContDiffOn ℝ 1 (fun n : Space3 => (n,r)) S :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    exact ((hSmooth 1).comp hPair hMap).differentiableOn (by decide)
  have hRadius (n : Space3) (hn : ‖n‖ = 1) :
      radiusSq (fun _ => vacuumTensor) U r n = r^2 := by
    have hnS : n ∈ S := by change 0 < ‖n‖; rw [hn]; exact zero_lt_one
    have hDn := (hDiff n hnS).differentiableAt (hOpen.mem_nhds hnS)
    have hScreen : screenMetric (fun _ => vacuumTensor) U r n = (r^2 : ℝ) • Project n := by
      ext i j
      simp only [screenMetric, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [tangent_screen_derivative hRays hn (tangent_axis_orthogonal n hn i) hDn,
        tangent_screen_derivative hRays hn (tangent_axis_orthogonal n hn j) hDn,
        ← E.map_smul, ← E.map_smul, hFrame, minkowski_pair_smul]
      simp only [minkowski, zero_mul, neg_zero, zero_add, tangent_axis_inner n hn]
    rw [radiusSq, hScreen, round_screen_det hn hr, show r^4 = (r^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg r)]
  have hInt : (fun n : Angle => radiusSq (fun _ => vacuumTensor) U r n) = fun _ => r^2 := by
    funext n
    exact hRadius n.val (by simp)
  rw [area, hInt, integral_const, solid_mass, smul_eq_mul]

private theorem smoothList_zero (S : Set ℝ) : smoothList 0 S := by
  refine ⟨⟨∅, isCompact_empty, empty_subset _, fun j => ?_⟩, fun j n => ?_, fun n m => ?_⟩
  · simp
  · exact contDiff_const
  · simp

private theorem vacuum_test {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {H : Harmonics} {I : Band} (B : Canonical.Null.FlatInverse e H I) :
    B.test 0 =ᵐ[volume] 0 := by
  have h0 := smoothList_zero I.range
  filter_upwards [B.realLinear 0 0 h0 h0 1] with k hk
  change B.test 0 k = 0
  change B.inverse (transformShape (1 • 0 + 0)) k =
    (1 • B.inverse (transformShape 0) + B.inverse (transformShape 0)) k at hk
  simp only [smul_zero, add_zero, one_smul, Pi.add_apply] at hk
  exact add_left_cancel (by simpa only [add_zero] using hk.symm :
    B.inverse (transformShape 0) k + B.inverse (transformShape 0) k =
      B.inverse (transformShape 0) k + 0)

private theorem vacuum_liftMetric (c : Constants) (r : Space3) :
    liftMetric c 0 0 r = vacuumTensor := by
  have he : spatialMetric c 0 0 r = (1 : Mat3) := by
    ext i j
    simp [spatialMetric, position, inverseReal, realMate, kr, Matrix.one_apply]
  simp only [liftMetric, he, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, add_zero, vacuumTensor]
  rfl

private theorem vacuum_weight {y : Amp} (hy : y =ᵐ[volume] 0) (m : ℕ) :
    xWeight m y =ᵐ[volume] 0 := by
  filter_upwards [hy] with k hk
  simp [xWeight, weightedAmp, hk]

private theorem vacuum_smooth {y : Amp} (hy : y =ᵐ[volume] 0) : SmoothEnergy y := by
  intro m
  have hw := vacuum_weight hy m
  refine ⟨fun i => (memLp_congr_ae (hw.fun_comp fun v => v i)).2 ?_, ?_⟩
  · exact Boson.zero_amplitude.1 i
  · filter_upwards [hw] with k hk
    rw [hk]
    exact Boson.screen_zero k

private theorem vacuum_metric_of_ae {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {y : Amp} (hy : y =ᵐ[volume] 0) : metricPath c e.lift (e.flow y) = fun _ => vacuumTensor := by
  have hs := vacuum_smooth hy
  have hw := vacuum_weight hy 6
  have hN : xNorm 6 y = 0 := by
    unfold xNorm normAmp
    rw [Boson.realFrame_pair_congr hw hw]
    exact Boson.normAmp_zero
  funext p
  have htPos : 0 < e.time / (1+|p.1|) := div_pos e.positive.2.2.1 (by positivity)
  have hEvolution {δ : ℝ} (hδ : δ ∈ Ioc 0 e.small) (ht : δ ≤ e.time/(1+|p.1|)) :=
    e.evolution y δ hs (hN.trans_le hδ.1.le) hδ
  have hTime {δ : ℝ} (hδ : 0 < δ) (ht : δ ≤ e.time/(1+|p.1|)) : |p.1| ≤ e.time / δ := by
    apply (le_div_iff₀ hδ).2
    have hd := (le_div_iff₀ (show 0 < 1 + |p.1| by positivity)).1 ht
    linarith
  let δ := min e.small (e.time/(1+|p.1|))
  have hd : δ ∈ Ioc 0 e.small := ⟨lt_min e.positive.2.1 htPos, min_le_left _ _⟩
  have ht : δ ≤ e.time/(1+|p.1|) := min_le_right _ _
  obtain ⟨hIn, hSmooth, _⟩ := (hEvolution hd ht).1.2 p.1 (abs_le.mp (hTime hd.1 ht))
  -- A vacuum input fits every positive energy bound. On the same development,
  -- use arbitrarily small bounds whose time windows still contain this point.
  have hNorm : xNorm 6 (e.flow y p.1) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (Real.sqrt_nonneg _)
    have hBound : 0 < e.bound := lt_of_lt_of_le zero_lt_one e.positive.2.2.2.1
    let δ' := min δ (ε/e.bound)
    have hδ' : δ' ∈ Ioc 0 e.small := ⟨lt_min hd.1 (div_pos hε hBound),
      (min_le_left _ _).trans hd.2⟩
    have ht' : δ' ≤ e.time/(1+|p.1|) := (min_le_left _ _).trans ht
    have hN := (hEvolution hδ' ht').2.2 p.1 (hTime hδ'.1 ht') |>.1
    have hε' : e.bound * δ' ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ hBound).1 (min_le_right _ _)
    simpa only [zero_add] using hN.trans hε'
  have hWeight := QG.Scalar.Geometry.norm_eq_zero_ae (hSmooth 6) hNorm
  have hFlow : e.flow y p.1 =ᵐ[volume] 0 := by
    filter_upwards [hWeight] with k hk
    have hk' : (bracket k ^ 6) • e.flow y p.1 k = 0 := hk
    exact (smul_eq_zero.mp hk').resolve_left (by unfold bracket; positivity)
  have hl := (e.constrained (e.flow y p.1) hIn hSmooth).2.2.2 hFlow
  change liftMetric c (e.flow y p.1) (e.lift (e.flow y p.1)) p.2 = vacuumTensor
  rw [hl, QG.Scalar.Geometry.liftMetric_congr c hFlow, vacuum_liftMetric]

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
variable {H : Harmonics} {I : Band} {w : Field x} {B : Canonical.Null.FlatInverse e H I}

/-- The actual matched cone at the zero profile has the round vacuum area
for every sufficiently small signed amplitude on the same inverse. -/
theorem vacuum_loss_eventually_zero (B : Canonical.Null.FlatInverse e H I) :
    ∀ᶠ a in 𝓝 (0:ℝ), Canonical.Null.loss e I (B.test 0) (B.bundle 0) a = 0 := by
  let y := toEnergy c (B.test 0)
  have hy (a : ℝ) : a • y =ᵐ[volume] 0 := by
    filter_upwards [vacuum_test B] with k hk
    simp [y, toEnergy, weightedAmp, hk]
  have hy₀ : y =ᵐ[volume] 0 := by simpa only [one_smul] using hy 1
  have hS := vacuum_smooth hy₀
  have hr := (show 0 < I.B by dsimp [Band.B]; linarith [I.inside.1, I.inside.2])
  obtain ⟨_, hMatched, hBundle⟩ := B.traces 0 (smoothList_zero _) hS
  obtain ⟨E, _, _, hObserver⟩ := hMatched
  obtain ⟨ε, hε, _, hObserved⟩ := hObserver I.B hr
  have hNear : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hε) hε
  filter_upwards [(hBundle I.B hr).1, hNear] with a hcone ha
  have hg : metricPath c e.lift (e.flow (a • toEnergy c (B.inverse (transformShape 0)))) =
      fun _ => vacuumTensor := vacuum_metric_of_ae e (hy a)
  obtain ⟨_, hPair, hInitial⟩ := hObserved a ha
  have hArea := flatScreen_area hr le_rfl
    (by simpa only [hg] using hcone.2) (E a)
    (by simpa only [hg] using hPair)
    (fun n hn => ⟨(hInitial n hn).1, (hInitial n hn).2.1⟩)
  simp only [Canonical.Null.loss, Canonical.Null.FlatInverse.test, hg, hArea, sub_self]

/-- The same matched area loss vanishes at every sufficiently large dilation. -/
theorem vacuum_areaLoss_eventually_zero (B : Canonical.Null.FlatInverse e H I) :
    ∀ᶠ L in atTop, B.areaLoss 0 L = 0 := by
  have h : Tendsto (fun L : ℝ => 1/L) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [h.eventually (vacuum_loss_eventually_zero B)] with L hL
  exact mul_eq_zero_of_right _ hL

/-- The sharp slope uses fixed menus and the nonzero rare-prior estimate
on this inverse. The zero-profile area follows from the matched vacuum cone. -/
theorem sharpSlope_of_fixedMenus {Gm : ℝ} (hG : Gm = c.G)
    (fixed : Canonical.Null.FixedMenus w B)
    (rare : ∀ Y, Y ≠ 0 → B.Admitted Y → ∀ S, chosen S Y →
      Canonical.Null.RarePrior w B S Y Gm) :
    Canonical.Null.SharpSlope w B Gm :=
  sharpSlope_of_fixedMenus_and_rarePrior hG fixed rare
    ((vacuum_areaLoss_eventually_zero B).mono fun _ hL => hL.ge)

end QG.Scalar.Laboratory
