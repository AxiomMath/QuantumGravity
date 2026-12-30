import QG.Scalar.Measurements.Survey.Apparatus.PilotRimRadialJet
import QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE

/-! The radial minus angular part of the stationary spatial Einstein
source on the exact conformal scalar slice. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Geometry QG.Scalar.Geometry
open QG.Canonical.BH.FractionSymbol
open private conformal_conn from QG.Scalar.Geometry.Radial.Evolution.RadialHamiltonian
open private norm_radialPoint_of_pos radial_profile_contDiffOn radial_partialD
  partialD_axis_eq_deriv partialD_zero_coord_mul from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE
open private rimShell_smoothModel rimPower_firstCorrection from QG.Scalar.Measurements.Survey.Apparatus.PilotRimRadialJet

set_option maxHeartbeats 1200000

def diagonalHessianDiff (f : Function3) (x : Space3) : ℝ :=
  partialD (partialD f 0) 0 x - partialD (partialD f 1) 1 x

private theorem diagonalHessianDiff_mul {f g : Function3} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : Space3) :
    diagonalHessianDiff (fun y => f y * g y) x =
      f x * diagonalHessianDiff g x + g x * diagonalHessianDiff f x +
        2 * (partialD f 0 x * partialD g 0 x - partialD f 1 x * partialD g 1 x) := by
  have hfd := hf.differentiable (by decide)
  have hgd := hg.differentiable (by decide)
  have he (i : Axis) : partialD (fun y => f y * g y) i =
      fun y => f y * partialD g i y + g y * partialD f i y :=
    funext fun y => partialD_mul (hfd y) (hgd y) i
  have hd (i : Axis) : partialD (partialD (fun y => f y * g y) i) i x =
      f x * partialD (partialD g i) i x + g x * partialD (partialD f i) i x +
        2 * partialD f i x * partialD g i x := by
    have h₁ := (partialD_smooth (m := 1) hf i).differentiable one_ne_zero x
    have h₂ := (partialD_smooth (m := 1) hg i).differentiable one_ne_zero x
    rw [he]
    change fderiv ℝ (fun y => f y * partialD g i y + g y * partialD f i y) x (axis i) = _
    have hAdd := fderiv_fun_add ((hfd x).mul h₂) ((hgd x).mul h₁)
    change fderiv ℝ (fun y => f y * partialD g i y + g y * partialD f i y) x = _ at hAdd
    rw [hAdd, add_apply]
    change partialD (fun y => f y * partialD g i y) i x +
      partialD (fun y => g y * partialD f i y) i x = _
    rw [partialD_mul (hfd x) h₂, partialD_mul (hgd x) h₁]
    ring
  simp only [diagonalHessianDiff,hd]
  ring

/-- The angular trace cancels in the difference of the two Ricci
components in the original Euclidean coordinate frame. -/
theorem rimConformalRicci_diagonalDiff {ψ : Function3} (hψ : ContDiff ℝ 2 ψ)
    (hp : ∀ x, 0 < ψ x) (x : Space3) :
    ricci3 (Energy.conformalMetric ψ) x 0 0 - ricci3 (Energy.conformalMetric ψ) x 1 1 =
      -2 / ψ x * diagonalHessianDiff ψ x +
        6 / (ψ x)^2 * ((partialD ψ 0 x)^2 - (partialD ψ 1 x)^2) := by
  let v (i : Axis) (y : Space3) := partialD ψ i y * (ψ y)⁻¹
  have hψd := hψ.differentiable (by decide)
  have hInv : DifferentiableAt ℝ (fun y => (ψ y)⁻¹) x := (hψd x).inv (hp x).ne'
  have hψd' (i : Axis) := (partialD_smooth (m := 1) hψ i).differentiable one_ne_zero x
  have hv (i : Axis) : DifferentiableAt ℝ (v i) x := (hψd' i).mul hInv
  have hvD (i j : Axis) : partialD (v i) j x =
      (ψ x)⁻¹ * partialD (partialD ψ i) j x - v i x * v j x := by
    have hDInv : partialD (fun y => (ψ y)⁻¹) j x =
        -(ψ x)⁻¹ * partialD ψ j x * (ψ x)⁻¹ := by
      have hi := (hasFDerivAt_inv' (hp x).ne').comp x (hψd x).hasFDerivAt
      have he := hi.fderiv
      change fderiv ℝ (fun y => (ψ y)⁻¹) x = _ at he
      rw [partialD,he]
      simp [partialD, ContinuousLinearMap.mulLeftRight_apply, neg_mul]
    rw [show v i = fun y => partialD ψ i y * (ψ y)⁻¹ from rfl,
      partialD_mul (hψd' i) hInv,hDInv]
    dsimp only [v]
    ring
  have hΓ (a i j : Axis) : (fun y => gamma3 (Energy.conformalMetric ψ) y a i j) =
      fun y => 2 * (v i y * kr a j + v j y * kr a i - v a y * kr i j) := by
    funext y
    rw [conformal_conn (hp y) (hψd y)]
    unfold v
    ring
  have hΓD (a i j k : Axis) : partialD
      (fun y => gamma3 (Energy.conformalMetric ψ) y a i j) k x =
        2 * (partialD (v i) k x * kr a j + partialD (v j) k x * kr a i -
          partialD (v a) k x * kr i j) := by
    rw [hΓ]
    have d₁ := (hv i).hasFDerivAt.mul_const (kr a j)
    have d₂ := (hv j).hasFDerivAt.mul_const (kr a i)
    have d₃ := (hv a).hasFDerivAt.mul_const (kr i j)
    have he := (((d₁.add d₂).sub d₃).const_mul 2).fderiv
    change fderiv ℝ (fun y => 2 * (v i y * kr a j + v j y * kr a i - v a y * kr i j)) x = _ at he
    rw [partialD, he]
    simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, partialD]
    ring
  simp only [ricci3,hΓD,show ∀ a i j, gamma3 (Energy.conformalMetric ψ) x a i j =
    2 * (v i x * kr a j + v j x * kr a i - v a x * kr i j) from
    fun a i j => congrFun (hΓ a i j) x]
  norm_num [Fin.sum_univ_three,kr,diagonalHessianDiff,hvD,v]
  field_simp [(hp x).ne']
  ring

private theorem rimConformalLapseHessian_diagonalDiff {ψ n : Function3}
    (hψ : ContDiff ℝ 2 ψ) (hp : 0 < ψ x) :
    covHess (Energy.conformalMetric ψ) n 0 0 x - covHess (Energy.conformalMetric ψ) n 1 1 x =
      diagonalHessianDiff n x - 4 / ψ x *
        (partialD ψ 0 x * partialD n 0 x - partialD ψ 1 x * partialD n 1 x) := by
  simp only [covHess, conformal_conn hp (hψ.differentiable (by decide) x)]
  norm_num [Fin.sum_univ_three,kr,diagonalHessianDiff]
  field_simp [hp.ne']
  ring

/-- Radial minus angular reading of the flat trace-free spatial source.
The subtracted trace is identical in these two diagonal components. -/
def rimTraceFreeSpatialSource (ψ n : Function3) (x : Space3) : ℝ :=
  let h := Energy.conformalMetric ψ
  (covHess h n 0 0 x - n x * ricci3 h x 0 0) -
    (covHess h n 1 1 x - n x * ricci3 h x 1 1)

/-- In lapse-product coordinates the quadratic pure conformal gradient
terms cancel exactly. -/
theorem rimTraceFreeSpatialSource_lapseProduct {ψ n : Function3} (hψ : ContDiff ℝ 2 ψ)
    (hn : ContDiff ℝ 2 n) (hp : ∀ x, 0 < ψ x) (x : Space3) :
    let L := fun y => n y * ψ y
    rimTraceFreeSpatialSource ψ n x =
      diagonalHessianDiff L x / ψ x + L x / (ψ x)^2 * diagonalHessianDiff ψ x -
        6 / (ψ x)^2 *
          (partialD ψ 0 x * partialD L 0 x - partialD ψ 1 x * partialD L 1 x) := by
  intro L
  have hProd (i : Axis) : partialD L i x =
      n x * partialD ψ i x + ψ x * partialD n i x :=
    partialD_mul (hn.differentiable (by decide) x) (hψ.differentiable (by decide) x) i
  unfold rimTraceFreeSpatialSource
  change _ - _ = _
  rw [show ∀ a b c d n : ℝ, (a - n*b) - (c - n*d) = (a-c) - n*(b-d) by
      intros; ring, rimConformalLapseHessian_diagonalDiff hψ (hp x),
    rimConformalRicci_diagonalDiff hψ hp, show L = _ from rfl,
    diagonalHessianDiff_mul hn hψ,hProd,hProd]
  field_simp [(hp x).ne']
  ring

/-- The radial-minus-angular flat Hessian on the positive axis reads the
original radial derivatives in the Euclidean frame. -/
theorem rimRadial_hessian_diff {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun x : Space3 => f ‖x‖)) {r : ℝ} (hr : 0 < r) :
    diagonalHessianDiff (fun x : Space3 => f ‖x‖) (radialPoint r) =
      deriv (deriv f) r - deriv f r / r := by
  let u (x : Space3) := f ‖x‖
  let x := radialPoint r
  have hxnorm : ‖x‖ = r := norm_radialPoint_of_pos hr
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hxnorm.symm ▸ hr.ne')
  have hProfile := radial_profile_contDiffOn hf
  have hD (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ f t :=
    (hProfile.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by decide)
  have hDr : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := by
    have hd := hProfile.fderiv_of_isOpen isOpen_Ioi (by decide : (1 : ℕ∞ω) + 1 ≤ 2)
    simpa only [fderiv_apply_one_eq_deriv] using hd.clm_apply (contDiffOn_const (c := (1 : ℝ)))
  have hRad : partialD (partialD u 0) 0 x = deriv (deriv f) r := by
    rw [partialD_axis_eq_deriv ((partialD_smooth (m := 1) hf 0).differentiable one_ne_zero x)]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [partialD_axis_eq_deriv (hf.differentiable (by decide) (radialPoint t))]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact congrArg f (norm_radialPoint_of_pos hs)
  have hAng : partialD (partialD u 1) 1 x = deriv f r / r := by
    have hxi : x 1 = 0 := by simp [x,radialPoint,axis,PiLp.smul_apply]
    have he : partialD u 1 =ᶠ[𝓝 x] fun y : Space3 => y 1 * (deriv f ‖y‖ / ‖y‖) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set Space3)ᶜ from hx)] with y hy
      rw [radial_partialD hy (hD _ (norm_pos_iff.mpr hy))]
      ring
    have hNorm : DifferentiableAt ℝ (norm : Space3 → ℝ) x :=
      (contDiffAt_id.norm ℝ hx).differentiableAt (n := 1) one_ne_zero
    have hPr : DifferentiableAt ℝ (deriv f) ‖x‖ :=
      (hDr.contDiffAt (Ioi_mem_nhds (norm_pos_iff.mpr hx))).differentiableAt one_ne_zero
    have hReg : DifferentiableAt ℝ (fun y : Space3 => deriv f ‖y‖ / ‖y‖) x := by
      simp only [div_eq_mul_inv]
      exact (hPr.comp x hNorm).mul (hNorm.inv (norm_ne_zero_iff.mpr hx))
    change fderiv ℝ (partialD u 1) x (axis 1) = _
    rw [he.fderiv_eq]
    change partialD (fun y : Space3 => y 1 * (deriv f ‖y‖ / ‖y‖)) 1 x = _
    rw [partialD_zero_coord_mul hxi hReg,hxnorm]
  change partialD (partialD u 0) 0 x - partialD (partialD u 1) 1 x = _
  rw [hRad,hAng]

private theorem rimRadial_first_entries {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun x : Space3 => f ‖x‖)) {r : ℝ} (hr : 0 < r) :
    partialD (fun x : Space3 => f ‖x‖) 0 (radialPoint r) = deriv f r ∧
      partialD (fun x : Space3 => f ‖x‖) 1 (radialPoint r) = 0 := by
  have hxnorm := norm_radialPoint_of_pos hr
  have hx : radialPoint r ≠ 0 := norm_ne_zero_iff.mp (hxnorm.symm ▸ hr.ne')
  have hProfile := radial_profile_contDiffOn hf
  have hd : DifferentiableAt ℝ f ‖radialPoint r‖ :=
    (hProfile.contDiffAt (Ioi_mem_nhds (norm_pos_iff.mpr hx))).differentiableAt (by decide)
  rw [radial_partialD hx hd,radial_partialD hx hd,hxnorm]
  simp [radialPoint,axis,PiLp.smul_apply,hr.ne']

/-- The exact scalar source on any positive radius of a smooth positive
radial slice. The same lapse product occurs in the physical Poisson law. -/
theorem rimTraceFreeSpatialSource_radial {ψ n : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 (fun x : Space3 => ψ ‖x‖))
    (hn : ContDiff ℝ 2 (fun x : Space3 => n ‖x‖)) (hp : ∀ r ≥ 0, 0 < ψ r)
    {r : ℝ} (hr : 0 < r) :
    let L := fun r => n r * ψ r
    let H := fun (f : ℝ → ℝ) => deriv (deriv f) r - deriv f r / r
    rimTraceFreeSpatialSource (fun x => ψ ‖x‖) (fun x => n ‖x‖) (radialPoint r) =
      H L / ψ r + L r / (ψ r)^2 * H ψ - 6 / (ψ r)^2 * deriv ψ r * deriv L r := by
  intro L H
  have hL : ContDiff ℝ 2 (fun x : Space3 => L ‖x‖) := hn.mul hψ
  obtain ⟨hψ₀,hψ₁⟩ := rimRadial_first_entries hψ hr
  obtain ⟨hL₀,hL₁⟩ := rimRadial_first_entries hL hr
  rw [rimTraceFreeSpatialSource_lapseProduct hψ hn (fun x => hp _ (norm_nonneg x)),
    rimRadial_hessian_diff hL hr,rimRadial_hessian_diff hψ hr,
    hψ₀,hψ₁,hL₀,hL₁,norm_radialPoint_of_pos hr]
  unfold H L
  dsimp only
  rw [norm_radialPoint_of_pos hr]
  ring


open private rimShellIntegral_hasDerivAt from QG.Scalar.Measurements.Survey.Apparatus.PilotRimRadialJet

local notation "Profile" R => C(Icc (0 : ℝ) R, ℝ)
private abbrev Collar (a d : ℝ) := C(Icc a d, ℝ)

private def rimCollarRestrict {R a d : ℝ} (ha : 0 ≤ a) (hd : d ≤ R) :
    (Profile R) →L[ℝ] (Collar a d) :=
  ContinuousMap.compCLM ℝ ℝ
    ⟨fun r => ⟨r,ha.trans r.2.1,r.2.2.trans hd⟩,continuous_subtype_val.subtype_mk _⟩

/-- Literal shell Hessian difference, a bounded linear reading for the
sup norm on a fixed compact positive collar. -/
def rimNewtonHessianDiffOperator {R a d : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hd : d ≤ R) :
    (Profile R) →L[ℝ] (Collar a d) := by
  let w : Collar a d := ⟨fun r => 3 / (r : ℝ),
    continuous_const.div continuous_subtype_val (fun r => (ha.trans_le r.2.1).ne')⟩
  exact -rimCollarRestrict ha.le hd -
    (ContinuousLinearMap.mul ℝ (Collar a d) w).comp (rimNewtonRadialOperator hR ha)

theorem rimNewtonHessianDiffOperator_apply {R a d : ℝ} (hR : 0 ≤ R)
    (ha : 0 < a) (hd : d ≤ R) (f : Profile R) (r : Icc a d) :
    rimNewtonHessianDiffOperator hR ha hd f r =
      -f ⟨r,ha.le.trans r.2.1,r.2.2.trans hd⟩ -
        3 / (r : ℝ) * rimNewtonRadialOperator hR ha f r := rfl

/-- Differentiating the split shell a second time takes one local
density term and the enclosed radial moment. -/
theorem rimShell_hessianDiff {R r : ℝ} (hR : 0 ≤ R) (hr : r ∈ Ioo 0 R) (u : Profile R) :
    let F := fun t : ℝ => ∫ s in Icc (0 : ℝ) R, rimShellKernel t s * u (projIcc 0 R hR s)
    deriv (deriv F) r - deriv F r / r =
      -u (projIcc 0 R hR r) - 3 / r * deriv F r := by
  intro F
  let f (s : ℝ) := u (projIcc 0 R hR s)
  let M (t : ℝ) := ∫ s in (0 : ℝ)..t, s^2 * f s
  have hf : Continuous (fun s => s^2 * f s) :=
    (continuous_id.pow 2).mul (u.continuous.comp continuous_projIcc)
  have hMd : HasDerivAt M (r^2 * f r) r :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hF : deriv F =ᶠ[𝓝 r] fun t => -M t / t^2 := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact (rimShellIntegral_hasDerivAt hR ht u).deriv
  have hD' := hMd.neg.div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 hr.1.ne')
  have hD := (hD'.congr_of_eventuallyEq hF).deriv
  rw [hD,hF.self_of_nhds]
  simp only [Pi.pow_apply,Pi.neg_apply,Nat.reduceSub,Nat.cast_ofNat,mul_one,pow_one]
  change (-(r^2 * f r)*r^2 - (-M r)*(2*r)) / (r^2)^2 - (-M r / r^2) / r =
    -f r - 3 / r * (-M r / r^2)
  field_simp [hr.1.ne']
  ring

/-- The compact operator agrees with the ordinary radial Hessian
difference on the literal shell. -/
theorem rimNewtonHessianDiffOperator_hessianDiff {R a d : ℝ} (hR : 0 ≤ R)
    (ha : 0 < a) (hd : d < R) (f : Profile R) (r : Icc a d) :
    let F := fun t : ℝ => ∫ s in Icc (0 : ℝ) R, rimShellKernel t s * f (projIcc 0 R hR s)
    deriv (deriv F) r - deriv F r / r =
      rimNewtonHessianDiffOperator hR ha hd.le f r := by
  intro F
  have hr : (r : ℝ) ∈ Ioo 0 R := ⟨ha.trans_le r.2.1,r.2.2.trans_lt hd⟩
  rw [rimShell_hessianDiff hR hr f,rimNewtonHessianDiffOperator_apply,
    projIcc_of_mem hR ⟨hr.1.le,hr.2.le⟩]
  rw [(rimNewtonRadialOperator_hasDerivAt hR ha hd f r).deriv]


private theorem rimShell_traceFree_expansion {R a d c : ℝ}
    (N : (Profile R) →L[ℝ] (Profile R)) (I D K : (Profile R) →L[ℝ] (Collar a d))
    (F : ℝ → Profile R) (hF : ContDiffAt ℝ ∞ F c) (u Ψ L : Param → Profile R)
    (hNear : Tendsto u (𝓝[{p : Param | 0 < p.1}] (0,c)) (𝓝 1))
    (hEq : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] (0,c),
      u p * Ψ p = 1 ∧ Ψ p = 1 + p.1 • N (F p.2 * u p^7) ∧
        L p = 1 - (7*p.1) • N (F p.2 * u p^8 * L p))
    (hOne : I 1 = 1) :
    let G (p : Param) := F p.2 * u p^7
    let J (p : Param) := F p.2 * u p^8 * L p
    ∃ E : Param → Collar a d, ContDiffAt ℝ 1 E (0,c) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] (0,c),
        p.1 • ((-7 : ℝ) • (I (u p) * K (J p)) +
          I (L p) * (I (u p))^2 * K (G p) +
          (42 * p.1) • ((I (u p))^2 * D (G p) * D (J p))) =
        (-6 * p.1) • K (F p.2) + p.1^2 • E p := by
  intro G J
  obtain ⟨U,P,V,hU,_,hV,hModel,hActual⟩ := rimShell_smoothModel N F hF u Ψ L hNear hEq
  let f (p : Param) := F p.2
  let g (p : Param) := f p * U p^7
  let j (p : Param) := f p * U p^8 * V p
  let h (p : Param) := -(U p * N (g p))
  let k (p : Param) := (-7 : ℝ) • N (j p)
  let Q (m : ℕ) (p : Param) := h p * ∑ i ∈ Finset.range m, U p^i
  let g₂ (p : Param) := f p * Q 7 p
  let j₂ (p : Param) := f p * (Q 8 p * V p + k p)
  let M (p : Param) := I (V p) * (I (U p))^2
  let M₂ (p : Param) :=
    I (V p) * ((2 : ℝ) • I (h p) + p.1 • (I (h p))^2) + I (k p)
  let E (p : Param) :=
    (-7 : ℝ) • (I (h p) * K (f p) + I (U p) * K (j₂ p)) +
    M₂ p * K (f p) + M p * K (g₂ p) +
    (42 : ℝ) • ((I (U p))^2 * D (g p) * D (j p))
  have hf : ContDiffAt ℝ 1 f (0,c) := (hF.of_le (by simp)).comp _ contDiffAt_snd
  have hg : ContDiffAt ℝ 1 g (0,c) := by unfold g; fun_prop
  have hj : ContDiffAt ℝ 1 j (0,c) := by unfold j; fun_prop
  have hh : ContDiffAt ℝ 1 h (0,c) := by unfold h; fun_prop
  have hk : ContDiffAt ℝ 1 k (0,c) := by unfold k; fun_prop
  have hQ (m : ℕ) : ContDiffAt ℝ 1 (Q m) (0,c) := by
    unfold Q
    exact hh.mul (ContDiffAt.sum fun i _ => hU.pow i)
  have hg₂ : ContDiffAt ℝ 1 g₂ (0,c) := by unfold g₂; fun_prop
  have hj₂ : ContDiffAt ℝ 1 j₂ (0,c) := by unfold j₂; fun_prop
  have hM : ContDiffAt ℝ 1 M (0,c) := by unfold M; fun_prop
  have hM₂ : ContDiffAt ℝ 1 M₂ (0,c) := by unfold M₂; fun_prop
  refine ⟨E,by unfold E; fun_prop,?_⟩
  have hId : Tendsto (fun p : Param => p)
      (𝓝[{p : Param | 0 < p.1}] (0,c)) (𝓝 (0,c)) := nhdsWithin_le_nhds
  filter_upwards [hActual,hId.eventually hModel] with p ⟨hu,hΨ,hL⟩ ⟨hUP,hP,hVeq⟩
  have hUeq : U p = 1 + p.1 • h p := by
    rw [hP,mul_add,mul_one,mul_smul_comm] at hUP
    exact (eq_sub_of_add_eq hUP).trans (by simp [h,g,f,sub_eq_add_neg])
  have hVe : V p = 1 + p.1 • k p := by
    rw [hVeq]
    simp [k,j,f,smul_smul,sub_eq_add_neg,mul_comm]
  have hPow (m : ℕ) : U p^m = 1 + p.1 • Q m p := rimPower_firstCorrection hUeq m
  have hG : g p = f p + p.1 • g₂ p := by
    change f p * U p^7 = _
    rw [hPow,mul_add,mul_one,mul_smul_comm]
  have hJ : j p = f p + p.1 • j₂ p := by
    change f p * U p^8 * V p = _
    calc
      _ = f p * (V p + p.1 • (Q 8 p * V p)) := by
        rw [mul_assoc,hPow,add_mul,one_mul,smul_mul_assoc]
      _ = _ := by
        rw [show V p + p.1 • (Q 8 p * V p) = 1 + p.1 • (Q 8 p * V p + k p) by
          rw [hVe,smul_add]
          abel]
        rw [mul_add,mul_one,mul_smul_comm]
  have hIU : I (U p) = 1 + p.1 • I (h p) := by
    rw [hUeq,map_add,map_smul,hOne]
  have hIV : I (V p) = 1 + p.1 • I (k p) := by
    rw [hVe,map_add,map_smul,hOne]
  have hLocal : G p = g p ∧ J p = j p := by simp [G,J,g,j,f,hu,hL]
  rw [hLocal.1,hLocal.2,hu,hL]
  have hM' : M p = 1 + p.1 • M₂ p := by
    unfold M M₂
    apply ContinuousMap.ext
    intro r
    have hUr := congrArg (fun f : Collar a d => f r) hIU
    have hVr := congrArg (fun f : Collar a d => f r) hIV
    simp only [ContinuousMap.add_apply,ContinuousMap.one_apply,ContinuousMap.smul_apply,smul_eq_mul] at hUr hVr
    simp only [ContinuousMap.add_apply,ContinuousMap.one_apply,ContinuousMap.smul_apply,
      ContinuousMap.mul_apply,ContinuousMap.pow_apply,smul_eq_mul]
    rw [hUr]
    linear_combination hVr
  have hKg : K (g p) = K (f p) + p.1 • K (g₂ p) := by rw [hG,map_add,map_smul]
  have hKj : K (j p) = K (f p) + p.1 • K (j₂ p) := by rw [hJ,map_add,map_smul]
  change p.1 • ((-7 : ℝ) • (I (U p) * K (j p)) + M p * K (g p) +
    (42 * p.1) • ((I (U p))^2 * D (g p) * D (j p))) = _
  apply ContinuousMap.ext
  intro r
  have hRead (v w : Collar a d) (h : v = 1 + p.1 • w) : v r = 1 + p.1 * w r := by
    simpa only [ContinuousMap.add_apply,ContinuousMap.one_apply,ContinuousMap.smul_apply,smul_eq_mul]
      using congrArg (fun f : Collar a d => f r) h
  have huR := hRead _ _ hIU
  have hMR := hRead _ _ hM'
  have hjR := congrArg (fun f : Collar a d => f r) hKj
  have hgR := congrArg (fun f : Collar a d => f r) hKg
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul] at hjR hgR
  dsimp only [E]
  simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  linear_combination (-7*p.1*(I (U p)) r) * hjR -
    (7*p.1*(K (f p)) r) * huR + p.1 * (M p) r * hgR + p.1 * (K (f p)) r * hMR

private theorem rimAffineShell_readings {R a d : ℝ} (hR : 0 ≤ R)
    (ha : 0 < a) (hd : d < R) {u : Profile R} {f : ℝ → ℝ} {v s : ℝ}
    (hAff : ∀ y : Icc (0 : ℝ) R, f y = v + s * rimNewtonOperator hR u y)
    (r : Icc a d) :
    deriv f r = s * rimNewtonRadialOperator hR ha u r ∧
      deriv (deriv f) r - deriv f r / r = s * rimNewtonHessianDiffOperator hR ha hd.le u r := by
  let S (t : ℝ) := ∫ z in Icc (0 : ℝ) R, rimShellKernel t z * u (projIcc 0 R hR z)
  have hr : (r : ℝ) ∈ Ioo 0 R := ⟨ha.trans_le r.2.1,r.2.2.trans_lt hd⟩
  have he : f =ᶠ[𝓝 (r : ℝ)] fun t => v + s * S t := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    let t₀ : Icc (0 : ℝ) R := ⟨t,ht.1.le,ht.2.le⟩
    exact (hAff t₀).trans (by rw [rimNewtonOperator_apply])
  have hFirst : deriv f =ᶠ[𝓝 (r : ℝ)] fun t => s * deriv S t := by
    filter_upwards [eventually_eventually_nhds.mpr he] with t ht
    have ht' : f =ᶠ[𝓝 t] fun x => v + s * S x := ht
    rw [ht'.deriv_eq,deriv_const_add,deriv_const_mul_field]
  have hf := hFirst.self_of_nhds
  have hTwo := hFirst.deriv_eq.trans (deriv_const_mul_field s)
  refine ⟨hf.trans (congrArg (s * ·) (rimNewtonRadialOperator_hasDerivAt hR ha hd u r).deriv),?_⟩
  rw [hTwo,hf,show ∀ x y z s : ℝ, s*x - s*y/z = s*(x-y/z) by intros; ring]
  exact congrArg (s * ·) (rimNewtonHessianDiffOperator_hessianDiff hR ha hd u r)

open private rimSeed_energy_scalar from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch
open private norm_radialPoint_of_nonneg from QG.Scalar.Measurements.Survey.Apparatus.PilotRimLapseShell

/-- The actual stationary seed on any fixed positive compact collar
inside the Newton integration radius. The error is differentiable in
strength and shape as a map into the collar sup norm. -/
theorem rimStationary_seed_traceFreeExpansion {κ : Constants} {χ : Test} (hχ : Completion χ)
    {R a d c : ℝ} (ha : 0 < a) (had : a ≤ d) (hd : d < R)
    (hSupp : ∀ s > R, completionProfile χ s = 0)
    (z : Param → Label) (aux : Param → Aux) (ψ : Param → ℝ → ℝ)
    (hActual : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      Seed κ χ p (z p) ∧ Energy.Stationary κ (energyData κ (z p)) 0 (aux p) ∧
        (∀ x : Space3, (aux p).1.1 x = ψ p ‖x‖ ^ 4 - 1) ∧
        (∀ x : Space3, 0 ≤ ψ p ‖x‖) ∧
        spatialMomentum κ (energyData κ (z p)) (aux p) = 0) :
    ∃ E : Param → C(Icc a d, ℝ), ContDiffAt ℝ 1 E (0,c) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] (0,c), ∀ r : Icc a d,
        let A := radialNewton χ p.2
        rimTraceFreeSpatialSource (fun x => ψ p ‖x‖)
          (fun x => rimStationaryLapseAt (aux p) ‖x‖) (radialPoint r) =
        (-6 * p.1) * (deriv (deriv A) r - deriv A r / (r : ℝ)) + p.1^2 * E p r := by
  classical
  have hR : 0 ≤ R := (ha.trans_le had).le.trans hd.le
  let N := rimNewtonOperator hR
  let I := rimCollarRestrict ha.le hd.le
  let D := rimNewtonRadialOperator (b := d) hR ha
  let K := rimNewtonHessianDiffOperator hR ha hd.le
  let F := rimNewtonSource χ R
  let Good (p : Param) := 0 ≤ p.1 ∧ Seed κ χ p (z p) ∧
    Energy.Stationary κ (energyData κ (z p)) 0 (aux p) ∧
    (∀ x : Space3, (aux p).1.1 x = ψ p ‖x‖ ^ 4 - 1) ∧
    (∀ x : Space3, 0 ≤ ψ p ‖x‖) ∧ spatialMomentum κ (energyData κ (z p)) (aux p) = 0
  have hProfiles (p : Param) : ∃ u Ψ L : Profile R, Good p →
      (∀ r, Ψ r = ψ p r) ∧ (∀ r, L r = rimStationaryLapseAt (aux p) r * ψ p r) ∧
      ‖u‖ ≤ 1 ∧ u * Ψ = 1 ∧ Ψ = 1 + p.1 • N (F p.2 * u^7) ∧
      L = 1 - (7*p.1) • N (F p.2 * u^8 * L) := by
    by_cases h : Good p
    · obtain ⟨hp,hz,hStat,hConformal,hNonnegative,hMomentum⟩ := h
      obtain ⟨u,Ψ,L,hPayload⟩ :=
        rimStationary_seed_compactBoth hχ hz hp hStat hConformal hNonnegative hMomentum hR hSupp
      exact ⟨u,Ψ,L,fun _ => hPayload⟩
    · exact ⟨1,1,1,fun h' => (h h').elim⟩
  choose u Ψ L hProfiles using hProfiles
  have hGood : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), Good p := by
    filter_upwards [hActual,self_mem_nhdsWithin] with p h hPos
    exact ⟨le_of_lt hPos,h⟩
  have hBoth := hGood.mono fun p hp => hProfiles p hp
  have hF := (rimNewtonSource_contDiff χ R).contDiffAt (x := c)
  have hLim := rimCompact_inverse_tendsto N hF.continuousAt
    (hBoth.mono fun _ h => ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩)
  obtain ⟨E,hE,hExp⟩ := rimShell_traceFree_expansion N I D K F hF u Ψ L hLim
    (hBoth.mono fun _ h => h.2.2.2) (by apply ContinuousMap.ext; intro r; rfl)
  refine ⟨E,hE,?_⟩
  filter_upwards [hGood,hBoth,hExp] with p hG hB hS r
  obtain ⟨hStrength,hSeed,hStat,hConf,hNonneg,hMom⟩ := hG
  obtain ⟨hΨ,hL,_,hInv,hP,hV⟩ := hB
  let n := rimStationaryLapseAt (aux p)
  let G := F p.2 * u p^7
  let J := F p.2 * u p^8 * L p
  let r₀ : Icc (0 : ℝ) R := ⟨r,ha.le.trans r.2.1,r.2.2.trans hd.le⟩
  have hAffΨ (s : Icc (0 : ℝ) R) : ψ p s = 1 + p.1 * N G s := by
    rw [← hΨ s,hP]; rfl
  have hAffL (s : Icc (0 : ℝ) R) : n s * ψ p s = 1 + (-(7*p.1)) * N J s := by
    rw [← hL s,hV]
    change 1 - (7*p.1) * N J s = _
    ring
  obtain ⟨hψR,hψH⟩ := rimAffineShell_readings hR ha hd hAffΨ r
  obtain ⟨hLR,hLH⟩ := rimAffineShell_readings hR ha hd (f := fun s => n s * ψ p s) (u := J) hAffL r
  obtain ⟨hLapse,_,_,_,_⟩ :=
    rimStationary_seed_shells hχ hSeed hStrength hStat hConf hNonneg hMom
  obtain ⟨_,hPos,hSmooth,_⟩ :=
    conformal_stationary_geometry hStat (rimSeed_energy_scalar hSeed) hConf hNonneg
  have hnSmooth : ContDiff ℝ 2 (fun x : Space3 => n ‖x‖) := by
    have he : (fun x : Space3 => n ‖x‖) = fun x => 1 + (aux p).2.1 x :=
      funext fun x => (hLapse x).symm
    rw [he]
    exact contDiff_const.add ((hStat.regular _ (auxiliarySlot_mem (aux p) (true,none))).1 2)
  have hψpos (s : ℝ) (hs : 0 ≤ s) : 0 < ψ p s := by
    have h := hPos (radialPoint s)
    rwa [norm_radialPoint_of_nonneg hs] at h
  have hIn : u p r₀ * ψ p r = 1 := by
    rw [← show Ψ p r₀ = ψ p r from hΨ r₀]
    exact congrArg (fun v : Profile R => v r₀) hInv
  have hRecip : I (u p) r = (ψ p r)⁻¹ := by
    change u p r₀ = _
    rw [← one_div,eq_div_iff (hψpos _ r₀.2.1).ne']
    exact hIn
  have hVal : I (L p) r = n r * ψ p r := hL r₀
  have hA : K (F p.2) r =
      deriv (deriv (radialNewton χ p.2)) r - deriv (radialNewton χ p.2) r / (r : ℝ) := by
    let S (t : ℝ) := ∫ s in Icc (0 : ℝ) R, rimShellKernel t s * F p.2 (projIcc 0 R hR s)
    have he : S =ᶠ[𝓝 (r : ℝ)] radialNewton χ p.2 := by
      filter_upwards [Ioo_mem_nhds (ha.trans_le r.2.1) (r.2.2.trans_lt hd)] with t ht
      let t₀ : Icc (0 : ℝ) R := ⟨t,ht.1.le,ht.2.le⟩
      exact (rimNewtonOperator_apply hR (F p.2) t₀).symm.trans
        (rimNewtonOperator_first hR hSupp p.2 t₀)
    have he' : deriv S =ᶠ[𝓝 (r : ℝ)] deriv (radialNewton χ p.2) :=
      (eventually_eventually_nhds.mpr he).mono fun t h =>
        (show S =ᶠ[𝓝 t] radialNewton χ p.2 from h).deriv_eq
    rw [← rimNewtonHessianDiffOperator_hessianDiff hR ha hd (F p.2) r, he'.deriv_eq,he.deriv_eq]
  have hEval := congrArg (fun f : Collar a d => f r) hS
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
    ContinuousMap.smul_apply,smul_eq_mul] at hEval
  rw [hRecip,hVal,hA] at hEval
  rw [rimTraceFreeSpatialSource_radial (hSmooth 2) hnSmooth hψpos (ha.trans_le r.2.1)]
  dsimp only
  rw [hψH,hLH,hψR,hLR]
  linear_combination hEval


open private completionProfile_compact from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingNewtonMargin

private theorem rimCompletion_support_above {χ : Test} (hχ : Completion χ) (d : ℝ) :
    ∃ R > d, ∀ s > R, completionProfile χ s = 0 := by
  obtain ⟨R,hR⟩ := (completionProfile_compact hχ).bddAbove
  refine ⟨max R (d+1), (lt_add_one d).trans_le (le_max_right _ _),fun s hs => ?_⟩
  by_contra hn
  exact (not_le_of_gt ((le_max_left _ _).trans_lt hs))
    (hR (subset_tsupport (f := completionProfile χ) hn))

/-- On any fixed positive compact collar of the original stationary
slice, the selected diamond's flat trace-free spatial source has a
quadratic remainder with a common sup-norm bound for the remainder
coefficient and its parameter derivative. Completion supplies the
compact integration radius. -/
theorem rimDiamond_seed_traceFreeExpansion {κ : Constants} {x : Realized κ}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ)
    {a d b c : ℝ} (ha : 0 < a) (had : a ≤ d)
    (z : Param → Label) (D : ∀ p, QG.Canonical.Null.Diamond e b (z p))
    (hSeed : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), Seed κ χ p (z p)) :
    let aux (p : Param) := e.lift (energyData κ (z p))
    let ψ (p : Param) := rimSeedConformalAt (aux p)
    let n (p : Param) := rimStationaryLapseAt (aux p)
    ∃ (E : Param → C(Icc a d, ℝ)) (C : ℝ), 0 ≤ C ∧ ContDiffAt ℝ 1 E (0,c) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] (0,c), ‖E p‖ ≤ C ∧ ‖fderiv ℝ E p‖ ≤ C ∧
        ∀ r : Icc a d, let A := radialNewton χ p.2
          rimTraceFreeSpatialSource (fun x => ψ p ‖x‖) (fun x => n p ‖x‖) (radialPoint r) =
            (-6 * p.1) * (deriv (deriv A) r - deriv A r / (r : ℝ)) + p.1^2 * E p r := by
  intro aux ψ n
  obtain ⟨R,hd,hSupp⟩ := rimCompletion_support_above hχ d
  have hActual : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      Seed κ χ p (z p) ∧ Energy.Stationary κ (energyData κ (z p)) 0 (aux p) ∧
        (∀ x : Space3, (aux p).1.1 x = ψ p ‖x‖ ^ 4 - 1) ∧
        (∀ x : Space3, 0 ≤ ψ p ‖x‖) ∧ spatialMomentum κ (energyData κ (z p)) (aux p) = 0 := by
    filter_upwards [hSeed] with p hp
    obtain ⟨hy,hStat,_⟩ := rimDiamond_stationary_at_zero (D p)
    obtain ⟨hConformal,hNonneg,hMom,_⟩ :=
      rimSeed_stationary_radial e.stationaryBranch hχ hp hy hStat
    exact ⟨hp,hStat,hConformal,hNonneg,hMom⟩
  obtain ⟨E,hE,hExp⟩ :=
    rimStationary_seed_traceFreeExpansion hχ ha had hd hSupp z aux ψ hActual
  let B (p : Param) := ‖E p‖ + ‖fderiv ℝ E p‖
  let C := B (0,c) + 1
  have he := hE.continuousAt
  have hde := (hE.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hB : ContinuousAt B (0,c) := he.norm.add hde.norm
  have hC : 0 ≤ C := by unfold C B; positivity
  have hBound : ∀ᶠ p in 𝓝 ((0,c) : Param), B p < C :=
    hB.tendsto.eventually_lt_const (by unfold C; linarith)
  refine ⟨E,C,hC,hE,?_⟩
  filter_upwards [hExp,hBound.filter_mono nhdsWithin_le_nhds] with p hp hb
  have hb' : ‖E p‖ + ‖fderiv ℝ E p‖ ≤ C := hb.le
  exact ⟨(le_add_of_nonneg_right (norm_nonneg (fderiv ℝ E p))).trans hb',
    (le_add_of_nonneg_left (norm_nonneg (E p))).trans hb',hp⟩

/-- The coefficient is on the whole positive radial slice in the
pointwise sense. For each radius the stationary expansion uses a
compact collar containing it. -/
theorem rimDiamond_seed_traceFreeCoefficient {κ : Constants} {x : Realized κ}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ) {b c : ℝ}
    (z : Param → Label) (D : ∀ p, QG.Canonical.Null.Diamond e b (z p))
    (hSeed : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), Seed κ χ p (z p))
    {r : ℝ} (hr : 0 < r) :
    let aux (p : Param) := e.lift (energyData κ (z p))
    let ψ (p : Param) := rimSeedConformalAt (aux p)
    let n (p : Param) := rimStationaryLapseAt (aux p)
    Tendsto (fun p : Param => rimTraceFreeSpatialSource (fun x => ψ p ‖x‖)
      (fun x => n p ‖x‖) (radialPoint r) / p.1)
      (𝓝[{p : Param | 0 < p.1}] (0,c))
      (𝓝 ((-6) * (deriv (deriv (radialNewton χ c)) r - deriv (radialNewton χ c) r / r))) := by
  intro aux ψ n
  have hlow := half_pos hr
  have hhi := lt_add_one r
  have hlohi : r/2 ≤ r+1 := (half_lt_self hr).le.trans hhi.le
  let r₀ : Icc (r/2) (r+1) := ⟨r,(half_lt_self hr).le,hhi.le⟩
  obtain ⟨E,C,_,hE,hExp⟩ := rimDiamond_seed_traceFreeExpansion hχ hlow hlohi z D hSeed
  obtain ⟨R,hd,hSupp⟩ := rimCompletion_support_above hχ (r+1)
  have hR : 0 ≤ R := (hr.trans (hhi.trans hd)).le
  let K := rimNewtonHessianDiffOperator hR hlow hd.le
  let F := rimNewtonSource χ R
  have hK (s : ℝ) : K (F s) r₀ =
      deriv (deriv (radialNewton χ s)) r - deriv (radialNewton χ s) r / r := by
    let S (t : ℝ) := ∫ v in Icc (0 : ℝ) R, rimShellKernel t v * F s (projIcc 0 R hR v)
    have he : S =ᶠ[𝓝 r] radialNewton χ s := by
      filter_upwards [Ioo_mem_nhds hr (hhi.trans hd)] with t ht
      let t₀ : Icc (0 : ℝ) R := ⟨t,ht.1.le,ht.2.le⟩
      exact (rimNewtonOperator_apply hR (F s) t₀).symm.trans
        (rimNewtonOperator_first hR hSupp s t₀)
    have he' : deriv S =ᶠ[𝓝 r] deriv (radialNewton χ s) :=
      (eventually_eventually_nhds.mpr he).mono fun t h =>
        (show S =ᶠ[𝓝 t] radialNewton χ s from h).deriv_eq
    rw [← rimNewtonHessianDiffOperator_hessianDiff hR hlow hd (F s) r₀]
    change deriv (deriv S) r - deriv S r / r = _
    rw [he'.deriv_eq,he.deriv_eq]
  let g (p : Param) := (-6 : ℝ) * K (F p.2) r₀ + p.1 * E p r₀
  have hFsmooth : ContDiff ℝ ∞ F := rimNewtonSource_contDiff χ R
  have hF : ContinuousAt (fun p : Param => F p.2) (0,c) :=
    hFsmooth.continuous.continuousAt.comp continuous_snd.continuousAt
  let ev : Collar (r/2) (r+1) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ r₀
  have hg : ContinuousAt g (0,c) := by
    change ContinuousAt (fun p : Param => (-6 : ℝ) * ev (K (F p.2)) + p.1 * ev (E p)) (0,c)
    have hKF := K.continuous.continuousAt.comp hF
    exact (continuousAt_const.mul (ev.continuous.continuousAt.comp hKF)).add
      (continuous_fst.continuousAt.mul (ev.continuous.continuousAt.comp hE.continuousAt))
  have heq : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      g p = rimTraceFreeSpatialSource (fun x => ψ p ‖x‖) (fun x => n p ‖x‖) (radialPoint r) / p.1 := by
    filter_upwards [hExp,self_mem_nhdsWithin] with p hp hpos
    change 0 < p.1 at hpos
    rw [eq_div_iff hpos.ne']
    have h := hp.2.2 r₀
    change _ = _ at h
    unfold g
    rw [hK]
    linear_combination -h
  have hLimit : g (0,c) = (-6 : ℝ) *
      (deriv (deriv (radialNewton χ c)) r - deriv (radialNewton χ c) r / r) := by
    unfold g
    rw [hK]
    simp
  rw [← hLimit]
  exact (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' heq


/-- The leading Newton Hessian reading is exact on the entire positive
slice and agrees with the enclosed-mass derivative. -/
theorem rimRadialNewton_hessianDiff {χ : Test} (hχ : Completion χ) (c : ℝ)
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (radialNewton χ c)) r - deriv (radialNewton χ c) r / r =
      -radialSource χ c r - 3 / r * deriv (radialNewton χ c) r := by
  let A := radialNewton χ c
  have hF : deriv A =ᶠ[𝓝 r] fun y => (y^2 * deriv A y) / y^2 := by
    filter_upwards [Ioi_mem_nhds hr] with y hy
    field_simp [show y ≠ 0 from (show 0 < y from hy).ne']
  have hd := (radialNewton_poisson hχ c hr).div ((hasDerivAt_id' r).pow 2) (pow_ne_zero _ hr.ne')
  have hDer := (hd.congr_of_eventuallyEq hF).deriv
  change deriv (deriv A) r - deriv A r / r = _
  rw [hDer]
  simp only [Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one]
  change (-(r^2 * radialSource χ c r) * r^2 - (r^2 * deriv A r) * (2*r)) / (r^2)^2 -
    deriv A r / r = -radialSource χ c r - 3 / r * deriv A r
  field_simp [hr.ne']
  ring

/-- The literal second Newton reading and its shape derivative in the
original unit core. -/
theorem rimRadialNewton_hessianDiff_core {χ : Test} (hχ : Completion χ)
    {R r : ℝ} (hr : r ∈ Ioo 0 R)
    (hCore : ∀ x ∈ Ioo (-R) R, completionProfile χ x = 1) (c : ℝ) :
    let H (s : ℝ) := deriv (deriv (radialNewton χ s)) r - deriv (radialNewton χ s) r / r
    H c = 4*c*r^2/5 - 4*c^2*r^4/7 ∧
      HasDerivAt H (4*r^2/5 - 8*c*r^4/7) c := by
  intro H
  have hRead (s : ℝ) : H s = 4*s*r^2/5 - 4*s^2*r^4/7 := by
    have hAt := (radialNewton_core_jet hχ hr hCore s).2.2.1.deriv
    have hc : completionProfile χ r = 1 :=
      hCore r ⟨(neg_lt_zero.mpr (hr.1.trans hr.2)).trans hr.1,hr.2⟩
    unfold H
    rw [rimRadialNewton_hessianDiff hχ s hr.1,hAt]
    unfold radialSource PilotGrazingSelectedRimJet.rimNewtonRadial
    rw [hc]
    field_simp [hr.1.ne']
    ring
  refine ⟨hRead c,?_⟩
  have h := ((hasDerivAt_id' c).mul_const (4*r^2/5)).sub
    (((hasDerivAt_id' c).pow 2).mul_const (4*r^4/7))
  have he : H =ᶠ[𝓝 c] fun s => s * (4*r^2/5) - s^2 * (4*r^4/7) :=
    Eventually.of_forall fun s => by rw [hRead]; ring
  convert h.congr_of_eventuallyEq he using 1
  ring


end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
