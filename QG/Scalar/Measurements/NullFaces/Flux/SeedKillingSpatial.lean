import QG.ScalarModel.Spacetime
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Exterior spatial rigidity of a decaying Killing field for a positive radial conformal metric. -/

noncomputable section

open Bornology Filter Set QG.ScalarModel
open scoped RealInnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The spatial conformal Killing equation for the metric with radial
coefficient `L ‖y‖`, written in the fixed Euclidean coordinates. -/
def SeedSpatialKilling (a : ℝ) (L : ℝ → ℝ) (Y : Space3 → Space3) : Prop :=
  ∀ y, a < ‖y‖ → ∀ v w : Space3,
    deriv L ‖y‖ * (⟪Y y,y⟫ / ‖y‖) * ⟪v,w⟫ +
      L ‖y‖ * (⟪fderiv ℝ Y y v,w⟫ + ⟪v,fderiv ℝ Y y w⟫) = 0

private theorem norm_ray {n : Space3} (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖r • n‖ = r := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr]

private theorem hasDerivAt_ray (n : Space3) (r : ℝ) :
    HasDerivAt (fun t : ℝ => t • n) n r := by
  simpa only [id_eq, one_smul] using (hasDerivAt_id r).smul_const n

private theorem tendsto_ray {n : Space3} (hn : ‖n‖ = 1) :
    Tendsto (fun t : ℝ => t • n) atTop (cobounded Space3) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  exact tendsto_id.congr' ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => (norm_ray hn ht).symm)

private theorem zero_of_ray_constant {E : Type*} [TopologicalSpace E] [T2Space E] [Zero E]
    {F : ℝ → E} {a : ℝ}
    (hConst : ∀ r ∈ Ioi a, ∀ t ∈ Ioi a, F r = F t)
    (hLim : Tendsto F atTop (𝓝 0)) {t : ℝ} (ht : t ∈ Ioi a) : F t = 0 := by
  have hLimConst : Tendsto (fun _ : ℝ => F t) atTop (𝓝 0) :=
    hLim.congr' ((eventually_gt_atTop a).mono fun r hr => hConst r hr t ht)
  exact tendsto_nhds_unique tendsto_const_nhds hLimConst

/-- The radial component vanishes before the mixed equation is used.
The function `sqrt (L r) * ⟪Y (r • n),n⟫` is constant along the exterior ray. -/
theorem seedKillingSpatial_radial_inner_zero {a M : ℝ} (ha : 0 < a)
    {L : ℝ → ℝ} {Y : Space3 → Space3}
    (hL : ∀ r, a < r → DifferentiableAt ℝ L r)
    (hPos : ∀ r, a < r → 0 < L r) (hBound : ∀ r, a < r → L r ≤ M)
    (hY : ∀ y, a < ‖y‖ → DifferentiableAt ℝ Y y)
    (hDecay : Tendsto Y (cobounded Space3) (𝓝 0)) (hEq : SeedSpatialKilling a L Y) :
    ∀ y, a < ‖y‖ → ⟪Y y,y⟫ = 0 := by
  have hRayZero (n : Space3) (hn : ‖n‖ = 1) (r : ℝ) (hr : a < r) :
      ⟪Y (r • n),n⟫ = 0 := by
    let p (t : ℝ) := ⟪Y (t • n),n⟫
    let F (t : ℝ) := Real.sqrt (L t) * p t
    have hDiff (t : ℝ) (ht : t ∈ Ioi a) : HasDerivAt F 0 t := by
      have ht' : a < t := ht
      have hNorm := norm_ray hn (ha.trans ht').le
      have hExt : a < ‖t • n‖ := hNorm.symm ▸ ht'
      have hYd := (hY _ hExt).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ray n t)
      have hp : HasDerivAt p ⟪fderiv ℝ Y (t • n) n,n⟫ t := by
        simpa only [p, Function.comp_apply, inner_zero_right, zero_add] using
          hYd.inner ℝ (hasDerivAt_const t n)
      have hn₂ : ⟪n,n⟫ = 1 := by rw [real_inner_self_eq_norm_mul_norm, hn, mul_one]
      have hNN := hEq (t • n) hExt n n
      rw [hNorm, hn₂, mul_one, real_inner_smul_right,
        real_inner_comm (fderiv ℝ Y (t • n) n) n] at hNN
      have hCancel : (t * p t) / t = p t := by field_simp [(ha.trans ht').ne']
      change deriv L t * ((t * p t) / t) +
        L t * (⟪fderiv ℝ Y (t • n) n,n⟫ + ⟪fderiv ℝ Y (t • n) n,n⟫) = 0 at hNN
      rw [hCancel] at hNN
      have hP := hPos t ht'
      have hRoot := Real.sqrt_pos.2 hP
      have hS := ((hL t ht').hasDerivAt.sqrt hP.ne').mul hp
      have hS' : HasDerivAt F
          (deriv L t / (2 * Real.sqrt (L t)) * p t +
            Real.sqrt (L t) * ⟪fderiv ℝ Y (t • n) n,n⟫) t := by
        simpa only [F, Pi.mul_def, add_comm] using hS
      have hZero : deriv L t / (2 * Real.sqrt (L t)) * p t +
          Real.sqrt (L t) * ⟪fderiv ℝ Y (t • n) n,n⟫ = 0 := by
        apply (mul_right_cancel₀ (mul_ne_zero two_ne_zero hRoot.ne'))
        rw [zero_mul]
        calc
          _ = deriv L t * p t + (Real.sqrt (L t))^2 *
              (⟪fderiv ℝ Y (t • n) n,n⟫ + ⟪fderiv ℝ Y (t • n) n,n⟫) := by
            field_simp [hRoot.ne']
            ring
          _ = _ := by rw [Real.sq_sqrt hP.le]
          _ = 0 := hNN
      exact hZero ▸ hS'
    have hConst (s : ℝ) (hs : s ∈ Ioi a) (t : ℝ) (ht : t ∈ Ioi a) : F s = F t :=
      isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi a).isPreconnected
        (fun t ht => (hDiff t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hDiff t ht).deriv) hs ht
    have hLine := hDecay.comp (tendsto_ray hn)
    have hpLim : Tendsto p atTop (𝓝 0) := by
      have hC := continuousAt_id.inner (𝕜 := ℝ)
        (continuousAt_const : ContinuousAt (fun _ : Space3 => n) 0)
      simpa only [p, Function.comp_def, id_eq, inner_zero_left] using hC.tendsto.comp hLine
    have hMajorant : Tendsto (fun t => Real.sqrt M * ‖p t‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hpLim.norm.const_mul (Real.sqrt M)
    have hLim : Tendsto F atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ hMajorant
      filter_upwards [eventually_gt_atTop a] with t ht
      rw [show F t = Real.sqrt (L t) * p t from rfl, norm_mul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hBound t ht)) (norm_nonneg _)
    have hf := zero_of_ray_constant hConst hLim hr
    exact (mul_eq_zero.mp hf).resolve_left (Real.sqrt_pos.2 (hPos _ hr)).ne'
  intro y hy
  have hny : 0 < ‖y‖ := ha.trans hy
  let n : Space3 := ‖y‖⁻¹ • y
  have hn : ‖n‖ = 1 := by
    rw [show n = ‖y‖⁻¹ • y from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hny.le),
      inv_mul_cancel₀ hny.ne']
  have hScale : ‖y‖ • n = y := by
    rw [show n = ‖y‖⁻¹ • y from rfl, smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
  have h := hRayZero n hn ‖y‖ hy
  rw [hScale] at h
  calc
    ⟪Y y,y⟫ = ‖y‖ * ⟪Y y,n⟫ := by rw [← real_inner_smul_right, hScale]
    _ = 0 := by rw [h, mul_zero]

/-- A differentiable spatial conformal Killing field for a bounded positive
radial coefficient which decays at spatial infinity vanishes outside the ball. -/
theorem seedKillingSpatial_zero {a M : ℝ} (ha : 0 < a)
    {L : ℝ → ℝ} {Y : Space3 → Space3}
    (hL : ∀ r, a < r → DifferentiableAt ℝ L r)
    (hPos : ∀ r, a < r → 0 < L r) (hBound : ∀ r, a < r → L r ≤ M)
    (hY : ∀ y, a < ‖y‖ → DifferentiableAt ℝ Y y)
    (hDecay : Tendsto Y (cobounded Space3) (𝓝 0)) (hEq : SeedSpatialKilling a L Y) :
    ∀ y, a < ‖y‖ → Y y = 0 := by
  have hRad := seedKillingSpatial_radial_inner_zero ha hL hPos hBound hY hDecay hEq
  have hOpen : IsOpen {y : Space3 | a < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hEuler (y : Space3) (hy : a < ‖y‖) : fderiv ℝ Y y y = Y y := by
    apply ext_inner_right ℝ
    intro w
    let path (t : ℝ) := y + t • w
    have hPath : HasDerivAt path w 0 := by
      simpa only [path] using (hasDerivAt_ray w 0).const_add y
    have hBase : path 0 = y := by simp [path]
    have hRaw := ((hY y hy).hasFDerivAt.comp_hasDerivAt_of_eq 0 hPath hBase.symm).inner ℝ hPath
    simp only [Function.comp_apply, hBase] at hRaw
    have hNear : (fun t => ⟪Y (path t),path t⟫) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
      have hp : path 0 ∈ {u : Space3 | a < ‖u‖} := hBase.symm ▸ hy
      have hPathNear : ∀ᶠ t in 𝓝 0, path t ∈ {u : Space3 | a < ‖u‖} :=
        hPath.continuousAt.tendsto (hOpen.mem_nhds hp)
      exact hPathNear.mono fun t ht => hRad (path t) ht
    have hFirst := hRaw.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq hNear)
    have hMix := hEq y hy y w
    rw [hRad y hy, zero_div, mul_zero, zero_mul, zero_add] at hMix
    have hSecond := (mul_eq_zero.mp hMix).resolve_left (hPos ‖y‖ hy).ne'
    rw [real_inner_comm (fderiv ℝ Y y w) y] at hSecond
    linarith only [hFirst, hSecond]
  have hRayZero (n : Space3) (hn : ‖n‖ = 1) (r : ℝ) (hr : a < r) :
      Y (r • n) = 0 := by
    let F (t : ℝ) := t⁻¹ • Y (t • n)
    have hDiff (t : ℝ) (ht : t ∈ Ioi a) : HasDerivAt F 0 t := by
      have ht' : a < t := ht
      have ht₀ := ha.trans ht'
      have hExt : a < ‖t • n‖ := (norm_ray hn ht₀.le).symm ▸ ht'
      have hC := (hY _ hExt).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ray n t)
      have hE := hEuler (t • n) hExt
      rw [map_smul] at hE
      have hE' : fderiv ℝ Y (t • n) n = t⁻¹ • Y (t • n) := by
        rw [← hE, smul_smul, inv_mul_cancel₀ ht₀.ne', one_smul]
      have h := ((hasDerivAt_id t).inv ht₀.ne').smul hC
      change HasDerivAt F
        (t⁻¹ • fderiv ℝ Y (t • n) n + (-1/t^2) • Y (t • n)) t at h
      rw [hE', smul_smul, show -1/t^2 = -(t⁻¹*t⁻¹) by ring, neg_smul, add_neg_cancel] at h
      exact h
    have hConst (s : ℝ) (hs : s ∈ Ioi a) (t : ℝ) (ht : t ∈ Ioi a) : F s = F t :=
      isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi a).isPreconnected
        (fun t ht => (hDiff t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hDiff t ht).deriv) hs ht
    have hLim : Tendsto F atTop (𝓝 0) := by
      simpa only [F, Function.comp_def, zero_smul] using tendsto_inv_atTop_zero.smul (hDecay.comp (tendsto_ray hn))
    have hf := zero_of_ray_constant hConst hLim hr
    exact (smul_eq_zero.mp hf).resolve_left (inv_ne_zero (ha.trans hr).ne')
  intro y hy
  have hny : 0 < ‖y‖ := ha.trans hy
  let n : Space3 := ‖y‖⁻¹ • y
  have hn : ‖n‖ = 1 := by
    rw [show n = ‖y‖⁻¹ • y from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hny.le),
      inv_mul_cancel₀ hny.ne']
  have hScale : ‖y‖ • n = y := by
    rw [show n = ‖y‖⁻¹ • y from rfl, smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
  simpa only [hScale] using hRayZero n hn ‖y‖ hy

end QG.Scalar.Measurements.Stations
