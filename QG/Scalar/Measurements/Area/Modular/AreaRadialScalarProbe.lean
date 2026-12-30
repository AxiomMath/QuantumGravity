import QG.Scalar.Measurements.Area.Modular.AreaInverse
import QG.Boson.Products
import QG.Scalar.Measurements.Area.VacuumArea
import QG.Scalar.Geometry.Radial.Evolution.RadialBase
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Radial physical probes of every installed interval profile. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ComplexConjugate ContDiff InnerProductSpace Topology
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Boson QG.Scalar.Geometry
open private affine_of_const_metric tangent_screen_derivative tangent_axis_orthogonal
  tangent_axis_inner minkowski_pair_smul round_screen_det vacuumTensor from QG.Scalar.Measurements.Area.VacuumArea
open private annular_free_scalar_continuous continuousAt_matched_ray hasDerivAt_mul_at_zero
  position_real_smul from QG.Scalar.Measurements.Area.Modular.AreaInverse
open private inverseReal_radial from QG.Scalar.Geometry.Radial.Evolution.RadialBase

private theorem scalarFlatCone_metric (c : Constants) {z : Amp}
    (hz : ∀ k i j, z k (tt i j) = 0) (a : ℝ) :
    QG.Canonical.FlatCone.metric c z a = fun _ => vacuumTensor := by
  funext p
  have hPos (i j : Axis) :
      position (QG.Canonical.FlatCone.wave c z a p.1) (tt i j) p.2 = 0 := by
    have hZero (k : Space3) : QG.Canonical.FlatCone.wave c z a p.1 k (tt i j) = 0 := by
      simp [QG.Canonical.FlatCone.wave, freeFlight, toEnergy, weightedAmp, hz]
    simp [position,inverseReal,realMate,hZero]
  have hs : spatialMetric c (QG.Canonical.FlatCone.wave c z a p.1) 0 p.2 = 1 := by
    ext i j
    simp [spatialMetric,hPos,kr,Matrix.one_apply]
  simp only [QG.Canonical.FlatCone.metric,metricPath,liftMetric,hs,Prod.snd_zero,
    Prod.fst_zero,Pi.zero_apply,add_zero,vacuumTensor]
  rfl

private theorem scalarFlatCone_shape {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : QG.Canonical.FlatCone.RaysAt c I z U)
    (hz : ∀ k i j, z k (tt i j) = 0) {r : ℝ} (hr : 0 < r)
    (n : Space3) (hn : ‖n‖ = 1) :
    (fun a => shape (QG.Canonical.FlatCone.metric c z a) (U a) n r) =ᶠ[𝓝 0]
      fun _ => (1 : Mat3) := by
  let b := r + 1
  have hb : 0 < b := by dsimp [b]; linarith
  have hrb : r ∈ Icc 0 b := ⟨hr.le,by dsimp [b]; linarith⟩
  obtain ⟨E,_,screen,hMatched⟩ := hU.2.1
  obtain ⟨ε,hε,hReg,hFrame⟩ := hMatched b hb
  let D := {v : Space3 | 0 < ‖v‖}
  have hD : IsOpen D := isOpen_lt continuous_const continuous_norm
  have hnD : n ∈ D := by change 0 < ‖n‖; rw [hn]; exact zero_lt_one
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε,hU.2.2 b hb] with a ha hGeo
  have hRay (v : Space3) (hv : ‖v‖ = 1) :
      U a v r = (2 * I.center,0) + r • E a (-1,v) := by
    have hh := hGeo v hv
    rw [scalarFlatCone_metric c hz a] at hh
    obtain ⟨hTip,hVel,_,_⟩ := (hFrame a ha).2.2 v hv
    exact affine_of_const_metric hb hh hTip hVel r hrb
  have hReg' : ContDiffOn ℝ 1 (fun m : Space3 => U a m r) D := by
    exact ((hReg 1).2.1.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
      (fun m hm => ⟨ha,hm,hrb⟩))
  have hDiff := ((hReg'.contDiffAt (hD.mem_nhds hnD)).differentiableAt one_ne_zero)
  have hScreen : screenMetric (fun _ => vacuumTensor) (U a) r n = (r^2 : ℝ) • Project n := by
    ext i j
    simp only [screenMetric, Matrix.of_apply, Matrix.smul_apply,smul_eq_mul]
    rw [tangent_screen_derivative hRay hn (tangent_axis_orthogonal n hn i) hDiff,
      tangent_screen_derivative hRay hn (tangent_axis_orthogonal n hn j) hDiff,
      ← (E a).map_smul, ← (E a).map_smul]
    have he (v w : Four) : metricPair vacuumTensor (E a v) (E a w) = minkowski v w := by
      simpa only [scalarFlatCone_metric c hz a] using (hFrame a ha).2.1 v w
    rw [he,minkowski_pair_smul]
    simp only [minkowski,zero_mul,neg_zero,zero_add,tangent_axis_inner n hn]
  rw [scalarFlatCone_metric c hz a]
  have hRadius : radiusSq (fun _ => vacuumTensor) (U a) r n = r^2 := by
    rw [radiusSq,hScreen,round_screen_det hn hr,show r^4 = (r^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg r)]
  rw [shape,hRadius,hScreen,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_smul]
  abel

private theorem radialConeScalar_position (c : Constants) {z : Amp}
    (hz : ∀ v w : Space3, ‖v‖ = ‖w‖ → z v sc = z w sc) (t : ℝ)
    {x y : Space3} (hxy : ‖x‖ = ‖y‖) :
    position (freeFlight t (toEnergy c z)) sc x = position (freeFlight t (toEnergy c z)) sc y := by
  let U : Space3 ≃ₗᵢ[ℝ] Space3 := (ℝ ∙ (x-y))ᗮ.reflection
  have hU : U x = y := Submodule.reflection_sub hxy
  rw [← hU]
  unfold position
  apply (inverseReal_radial _ U x).symm
  intro V k
  have h (l : Space3) : freeFlight t (toEnergy c z) (V l) sc = freeFlight t (toEnergy c z) l sc := by
    simp [freeFlight,toEnergy,weightedAmp,V.norm_map,hz _ _ (V.norm_map l)]
  have hNeg : -(V k) = V (-k) := (V.map_neg k).symm
  rw [h,realMate,realMate,hNeg,h,V.norm_map]

private theorem scalarFlatCone_scalar_profile {c : Constants} {H : Harmonics} {I : Band}
    {z : Amp}
    (hz : Continuous fun p : Four => position (freeFlight p.1 (toEnergy c z)) sc p.2)
    {U : ℝ → Rays} (hU : QG.Canonical.FlatCone.RaysAt c I z U)
    {r : ℝ} (hr : 0 < r) (j : ModeIndex) (hj : j.type = .scalar) :
    QG.Canonical.FlatCone.profile c H z U j r =
      r * readScalar H j (fun n => position (freeFlight (2*I.center-r) (toEnergy c z)) sc (r • n)) := by
  simp only [QG.Canonical.FlatCone.profile,transformShape,variationTrace,hj,ite_true]
  congr 1
  unfold readScalar
  apply integral_congr_ae
  exact ae_of_all _ fun n => by
    have hc := hz.continuousAt.comp (continuousAt_matched_ray hU n hr)
    have hD := (hasDerivAt_mul_at_zero hc).deriv
    simp only [Function.comp_apply] at hD
    have hp : U 0 n.val r = (2*I.center-r,r • n.val) := by
      rw [hU.1]
      change (2 * I.center + r * (-1), 0 + r • n.val) = _
      simp [sub_eq_add_neg]
    dsimp only
    simp_rw [scalarPath,QG.Canonical.FlatCone.wave,position_real_smul]
    rw [hD,hp]

/-- The angular profile of a radial scalar wave on the matched flat cone
has exactly the scalar degree-zero row. -/
theorem radialScalarFlatCone_profile {c : Constants} {H : Harmonics} {I : Band}
    {z : Amp}
    (hz : Continuous fun p : Four => position (freeFlight p.1 (toEnergy c z)) sc p.2)
    (hTT : ∀ k i j, z k (tt i j) = 0)
    (hRadial : ∀ v w : Space3, ‖v‖ = ‖w‖ → z v sc = z w sc)
    {U : ℝ → Rays} (hU : QG.Canonical.FlatCone.RaysAt c I z U)
    {r : ℝ} (hr : 0 < r) (j : ModeIndex) :
    QG.Canonical.FlatCone.profile c H z U j r = scalarMonopole (flatScalarTrace c H I z) j r := by
  by_cases hj : j = scalarMonopoleMode
  · subst j
    rw [scalarMonopole_at_mode]
    exact scalarFlatCone_scalar_profile hz hU hr _ rfl
  have hZero : scalarMonopole (flatScalarTrace c H I z) j r = 0 := by simp [scalarMonopole,hj]
  rw [hZero]
  by_cases hs : j.type = .scalar
  · rw [scalarFlatCone_scalar_profile hz hU hr j hs]
    let u := position (freeFlight (2*I.center-r) (toEnergy c z)) sc (r • axis 0)
    have hRead : readScalar H j (fun n => position (freeFlight (2*I.center-r) (toEnergy c z)) sc (r • n)) =
        (u / H.atMode scalarMonopoleMode 0) *
          ∫ n : Angle, H.atMode scalarMonopoleMode n.val * H.atMode j n.val ∂solid := by
      have hA : H.atMode scalarMonopoleMode 0 ≠ 0 := by
        intro hA
        have ho := H.orthogonal 0 0 scalarMonopoleMode.component scalarMonopoleMode.component
        change (∫ n : Angle, H.atMode scalarMonopoleMode n.val * H.atMode scalarMonopoleMode n.val ∂solid) = 1 at ho
        simp_rw [degreeZero_harmonic_eq H, hA,zero_mul,integral_zero] at ho
        exact zero_ne_one ho
      rw [readScalar,← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun n => by
        have hn : ‖r • n.val‖ = ‖r • axis 0‖ := by
          rw [norm_smul,norm_smul,mem_sphere_zero_iff_norm.mp n.property]; simp [axis]
        dsimp only
        rw [radialConeScalar_position c hRadial _ hn, degreeZero_harmonic_eq H]
        change u * H.atMode j n.val = _
        rw [degreeZero_harmonic_eq H n.val]
        field_simp
    rw [hRead]
    have hOrth := H.orthogonal 0 j.degree scalarMonopoleMode.component j.component
    change (∫ n : Angle, H.atMode scalarMonopoleMode n.val * H.atMode j n.val ∂solid) =
      if 0 = j.degree ∧ 0 = j.component.val then 1 else 0 at hOrth
    rw [hOrth,ite_eq_right ?_,mul_zero,mul_zero]
    intro h
    apply hj
    rcases j with ⟨type,degree,component,hValid⟩
    dsimp only at hs h
    obtain ⟨rfl,hc⟩ := h
    subst type
    have hcEq : component = scalarMonopoleMode.component := Fin.ext hc.symm
    subst component
    rfl
  · have hzero (s : ℝ) (hs' : 0 < s) : variationTrace c H (QG.Canonical.FlatCone.metric c z)
        (fun a => scalarPath (QG.Canonical.FlatCone.wave c z a)) U s j = 0 := by
      simp only [variationTrace,hs,ite_false,readTensor]
      have he (n : Angle) :
          deriv (fun a => shape (QG.Canonical.FlatCone.metric c z a) (U a) n.val s) 0 = 0 := by
        have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
        exact (scalarFlatCone_shape hU hTT hs' n.val hn).deriv_eq.trans (deriv_const _ _)
      simp [he,dot3]
    simp only [QG.Canonical.FlatCone.profile,transformShape,hs,ite_false,tensorT,hzero r hr]
    have hzInt : (∫ t in 0..r, variationTrace c H (QG.Canonical.FlatCone.metric c z)
        (fun a => scalarPath (QG.Canonical.FlatCone.wave c z a)) U t j) = 0 := by
      rw [intervalIntegral.integral_of_le hr.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hzero t ht.1
    simp [hzInt]

private theorem radialScalarFlatCone_im_zero {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : QG.Canonical.Null.FlatInverse e H I) {Y : Profile}
    (hY : smoothList Y I.range) (h0 : Y scalarMonopoleMode = 0)
    {z : Amp} (hz : Annular z) (hTT : ∀ k i j, z k (tt i j) = 0)
    (hRadial : ∀ v w : Space3, ‖v‖ = ‖w‖ → z v sc = z w sc) :
    (pairAmp z (B.test Y)).im = 0 := by
  obtain ⟨U,hU,hDual⟩ := B.duality z hz
  obtain ⟨_,hSum⟩ := hDual Y hY
  have hZero (j : ModeIndex) (t : ℝ) (ht : 0 < t) :
      deriv (QG.Canonical.FlatCone.profile c H z U j) t * transformShape Y j t = 0 := by
    by_cases hj : j = scalarMonopoleMode
    · subst j
      rw [show transformShape Y scalarMonopoleMode = Y scalarMonopoleMode from rfl, h0]
      simp
    have hEq : QG.Canonical.FlatCone.profile c H z U j =ᶠ[𝓝 t] (0 : ℝ → ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      rw [radialScalarFlatCone_profile (annular_free_scalar_continuous c hz) hTT hRadial hU hr]
      simp [scalarMonopole, hj]
    rw [hEq.deriv_eq, show deriv (0 : ℝ → ℝ) t = 0 from deriv_const _ _, zero_mul]
  have hInt (j : ModeIndex) :
      (∫ t in Ioi 0, deriv (QG.Canonical.FlatCone.profile c H z U j) t * transformShape Y j t) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (hZero j)
  simp only [hInt] at hSum
  have h := hSum.unique (hasSum_zero : HasSum (fun _ : ModeIndex => (0 : ℝ)) 0)
  exact (mul_eq_zero.mp h).resolve_left c.quantum.ne'

/-- The whole-cone pairing of any annular radial scalar probe with a
physical interval profile having zero monopole row vanishes. -/
theorem radialScalarFlatCone_pair_zero {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : QG.Canonical.Null.FlatInverse e H I) {Y : Profile}
    (hY : smoothList Y I.range) (h0 : Y scalarMonopoleMode = 0)
    {z : Amp} (hz : Annular z) (hTT : ∀ k i j, z k (tt i j) = 0)
    (hRadial : ∀ v w : Space3, ‖v‖ = ‖w‖ → z v sc = z w sc) :
    pairAmp z (B.test Y) = 0 := by
  have hi := radialScalarFlatCone_im_zero B hY h0 hz hTT hRadial
  have hzI : Annular (Complex.I • z) := by
    refine ⟨amplitude_smul _ hz.1, fun i m => ?_, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul] using contDiff_const.mul (hz.2.1 i m)
    · obtain ⟨r,R,hr,hR,hzero⟩ := hz.2.2
      exact ⟨r,R,hr,hR,fun k hk => by simp [hzero k hk]⟩
  have hr := radialScalarFlatCone_im_zero B hY h0 hzI
    (fun k i j => by simp [hTT]) (fun v w h => by simp [hRadial v w h])
  rw [pair_smul_left, Complex.conj_I, neg_mul, Complex.neg_im, Complex.I_mul_im] at hr
  exact Complex.ext (neg_eq_zero.mp hr) hi

end QG.Scalar.Laboratory
