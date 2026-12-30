import QG.Scalar.Geometry.Optical.Transport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integration over signed characteristic segments with fixed parameter interval. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Optical

set_option autoImplicit false
set_option maxHeartbeats 550000

def mix (a b t : ℝ) : ℝ := a + (b-a) * t

theorem mix_mem {ε a b t : ℝ} (ha : a ∈ Ioo (-ε) ε) (hb : b ∈ Ioo (-ε) ε)
    (ht : t ∈ Icc (0:ℝ) 1) : mix a b t ∈ Ioo (-ε) ε := by
  have h := convex_Ioo (-ε) ε ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa only [smul_eq_mul,show (1-t)*a+t*b = mix a b t by unfold mix; ring] using h

theorem ray_integral {ε a b : ℝ} (ha : a ∈ Ioo (-ε) ε) (hb : b ∈ Ioo (-ε) ε)
    {f g : ℝ → ℝ} (hd : ∀ x ∈ Ioo (-ε) ε, HasDerivAt f (g x) x)
    (hc : ∀ x ∈ Ioo (-ε) ε, ContinuousAt g x) :
    f b - f a = (b-a) * ∫ t in (0:ℝ)..1, g (mix a b t) := by
  have hI := ordConnected_Ioo.uIcc_subset ha hb
  have hInt : IntervalIntegrable g volume a b :=
    ContinuousOn.intervalIntegrable (fun x hx => (hc x (hI hx)).continuousWithinAt)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x (hI hx)) hInt]
  simpa only [mix,mul_one,mul_zero,add_zero,add_sub_cancel,smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) g (b-a) a).symm

def axisRay (p : Plane) (t : ℝ) : Plane := (p.1,mix p.1 p.2 t)

def initialRay (p : Plane) (t : ℝ) : Plane := (mix (-p.2) p.1 t,p.2)

def radialMean (g : Plane → ℝ) (i : ℕ) (p : Plane) : ℝ :=
  ∫ t in (0:ℝ)..1, t^i * g (axisRay p t)

def initialMean (g : Plane → ℝ) (p : Plane) : ℝ :=
  ∫ t in (0:ℝ)..1, g (initialRay p t)

def space (p : Plane) : ℝ := (p.1 - p.2) / 2

variable {ε γ : ℝ} {p : Plane} {f : Fields}

theorem initial_mem (hp : p ∈ square ε) : -p.2 ∈ Ioo (-ε) ε :=
  ⟨neg_lt_neg hp.2.2,by simpa only [neg_neg] using neg_lt_neg hp.2.1⟩

theorem axisRay_mem (hp : p ∈ square ε) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    axisRay p t ∈ square ε :=
  ⟨hp.1,mix_mem hp.1 hp.2 ht⟩

theorem space_axisRay (p : Plane) (t : ℝ) : space (axisRay p t) = space p * t := by
  unfold space axisRay mix
  ring

theorem initial_integral {g G : Plane → ℝ} (hp : p ∈ square ε)
    (hg : ∀ q ∈ square ε, ContDiffAt ℝ ∞ g q)
    (hd : ∀ q ∈ square ε, du g q = G q) :
    g p = g (-p.2,p.2) + (p.1+p.2) * initialMean G p := by
  have he := ray_integral (initial_mem hp) hp.1 (f := fun u => g (u,p.2)) (g := fun u => du g (u,p.2))
    (fun u hu => du_hasDerivAt ((hg (u,p.2) ⟨hu,hp.2⟩).differentiableAt (by simp)))
    (fun u hu => (du_smooth (hg (u,p.2) ⟨hu,hp.2⟩)).continuousAt.comp
      (f := fun a : ℝ => (a,p.2)) (continuousAt_id.prodMk continuousAt_const))
  rw [sub_neg_eq_add] at he
  rw [add_comm,← sub_eq_iff_eq_add]
  refine he.trans (congrArg (fun w : ℝ => (p.1+p.2)*w) ?_)
  apply intervalIntegral.integral_congr
  intro t ht
  exact hd (initialRay p t) ⟨mix_mem (initial_mem hp) hp.1 (t := t) (by simpa using ht),hp.2⟩

namespace Fields

theorem Solution.area_mean (s : f.Solution γ ε) (hp : p ∈ square ε) :
    f.r p = space p * radialMean f.B 0 p := by
  have h := ray_integral hp.1 hp.2 (f := fun v => f.r (p.1,v)) (g := fun v => -f.B (p.1,v) / 2)
    (fun v hv => (dRadius f (p.1,v)) ▸
      dv_hasDerivAt ((s.regular (p.1,v) ⟨hp.1,hv⟩).radius.differentiableAt (by simp)))
    (fun v hv => (((s.regular (p.1,v) ⟨hp.1,hv⟩).B.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).neg.div_const _))
  rw [s.axis hp.1,sub_zero,intervalIntegral.integral_div,intervalIntegral.integral_neg] at h
  simp only [radialMean,pow_zero,one_mul,axisRay,space]
  rw [h]
  ring

theorem Solution.mean_pos (s : f.Solution γ ε) (hp : p ∈ square ε) :
    0 < radialMean f.B 0 p := by
  have hc : Continuous (axisRay p) := by unfold axisRay mix; fun_prop
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := s.regular _ (axisRay_mem hp ht)
  simp only [radialMean,pow_zero,one_mul]
  exact intervalIntegral.integral_pos zero_lt_one
    (fun t ht => ((ha t ht).B.continuousAt.comp hc.continuousAt).continuousWithinAt)
    (fun t ht => (ha t (Ioc_subset_Icc_self ht)).incoming.le)
    ⟨0,left_mem_Icc.mpr zero_le_one,(ha _ (left_mem_Icc.mpr zero_le_one)).incoming⟩

theorem Solution.r_ne (s : f.Solution γ ε) (hp : p ∈ square ε) (hne : p.1 ≠ p.2) :
    f.r p ≠ 0 := by
  rw [s.area_mean hp]
  exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hne) (by norm_num)) (s.mean_pos hp).ne'

theorem Solution.axis_L (s : f.Solution γ ε) {u : ℝ} (hu : u ∈ Ioo (-ε) ε) :
    f.L (u,u) = 0 := by
  have h := s.regular (u,u) ⟨hu,hu⟩
  have hd : dv f.A (u,u) = du f.B (u,u) := by
    apply (dv_hasDerivAt (h.A.differentiableAt (by simp))).unique
    apply (du_hasDerivAt (h.B.differentiableAt (by simp))).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact s.swap (p := (u,v)) ⟨hu,hv⟩
  rw [L,show du f.B (u,u) = 0 by linarith only [hd,h.dA],zero_div]

/-- The first radial integral replaces T by a bounded expression in
the incoming area derivative and h, including at the axis. -/
theorem Solution.scalar_mean (s : f.Solution γ ε) (hp : p ∈ square ε) :
    f.T p = -2 * radialMean (radialMean f.B 0 * f.h) 1 p / (radialMean f.B 0 p)^2 := by
  have hP := (s.mean_pos hp).ne'
  rw [eq_div_iff (pow_ne_zero 2 hP)]
  by_cases he : p.1 = p.2
  · obtain ⟨u,v⟩ := p
    change u = v at he
    subst v
    have hm : radialMean f.B 0 (u,u) = f.B (u,u) := by
      simp [radialMean,axisRay,mix]
    have ht : radialMean (radialMean f.B 0 * f.h) 1 (u,u) = 1/2 * (f.B (u,u) * f.h (u,u)) := by
      simp only [radialMean,axisRay,mix,sub_self,zero_mul,add_zero,pow_one,Pi.mul_apply]
      rw [intervalIntegral.integral_mul_const,integral_id]
      simp
    rw [hm,ht,(s.regular _ hp).jet_eq,s.axis hp.1]
    ring
  have hd := ray_integral hp.1 hp.2 (f := fun v => f.r (p.1,v)^2 * f.T (p.1,v))
    (g := fun v => f.r (p.1,v) * f.h (p.1,v))
    (fun v hv => (s.regular (p.1,v) ⟨hp.1,hv⟩).scalar_primitive)
    (fun v hv => by
      have h := s.regular (p.1,v) ⟨hp.1,hv⟩
      exact (h.radius.mul h.jet).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
  have hi : (∫ t in (0:ℝ)..1, f.r (axisRay p t) * f.h (axisRay p t)) =
      space p * radialMean (radialMean f.B 0 * f.h) 1 p := by
    rw [radialMean,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [s.area_mean (axisRay_mem hp (t := t) (by simpa using ht)),space_axisRay,Pi.mul_apply]
    ring
  change f.r p ^ 2 * f.T p - f.r (p.1,p.1)^2 * f.T (p.1,p.1) =
    (p.2-p.1) * ∫ t in (0:ℝ)..1, f.r (axisRay p t) * f.h (axisRay p t) at hd
  rw [s.axis hp.1,s.area_mean hp,hi,show p.2-p.1 = -2 * space p by unfold space; ring] at hd
  apply mul_left_cancel₀ (pow_ne_zero 2 (show space p ≠ 0 from
    div_ne_zero (sub_ne_zero.mpr he) (by norm_num)))
  linear_combination hd

/-- Integrated focusing in terms of the same two bounded means. -/
theorem Solution.constraint_mean (s : f.Solution γ ε) (hp : p ∈ square ε) :
    f.L p = γ/8 * space p * radialMean (f.E * (radialMean f.B 0 * f.T)^2) 2 p /
      (radialMean f.B 0 p)^2 := by
  rw [eq_div_iff (pow_ne_zero 2 (s.mean_pos hp).ne')]
  by_cases he : p.1 = p.2
  · obtain ⟨u,v⟩ := p
    change u = v at he
    subst v
    simp [s.axis_L hp.1,space]
  have hd := ray_integral hp.1 hp.2 (f := fun v => f.r (p.1,v)^2 * f.L (p.1,v))
    (g := fun v => -(γ/16) * f.E (p.1,v) * (f.r (p.1,v) * f.T (p.1,v))^2)
    (fun v hv => s.radial_primitive (p := (p.1,v)) ⟨hp.1,hv⟩)
    (fun v hv => by
      have h := s.regular (p.1,v) ⟨hp.1,hv⟩
      exact ((continuousAt_const.mul h.factor.continuousAt).mul
        ((h.radius.mul h.T).pow 2).continuousAt).comp (continuousAt_const.prodMk continuousAt_id))
  have hi : (∫ t in (0:ℝ)..1, -(γ/16) * f.E (axisRay p t) *
      (f.r (axisRay p t) * f.T (axisRay p t))^2) =
      (-(γ/16) * space p ^ 2) * radialMean (f.E * (radialMean f.B 0 * f.T)^2) 2 p := by
    rw [radialMean,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [s.area_mean (axisRay_mem hp (t := t) (by simpa using ht)),space_axisRay,Pi.mul_apply,
      Pi.pow_apply,Pi.mul_apply]
    ring
  change f.r p ^ 2 * f.L p - f.r (p.1,p.1)^2 * f.L (p.1,p.1) =
    (p.2-p.1) * ∫ t in (0:ℝ)..1, -(γ/16) * f.E (axisRay p t) *
      (f.r (axisRay p t) * f.T (axisRay p t))^2 at hd
  rw [s.axis hp.1,s.area_mean hp,hi,show p.2-p.1 = -2 * space p by unfold space; ring] at hd
  apply mul_left_cancel₀ (pow_ne_zero 2 (show space p ≠ 0 from
    div_ne_zero (sub_ne_zero.mpr he) (by norm_num)))
  linear_combination hd

def jetSource (f : Fields) (γ : ℝ) (p : Plane) : ℝ :=
  γ/16 * f.E p * f.r p * (f.T p)^3 - 3/2 * f.B p * f.L p * f.T p - f.L p * f.h p

theorem Solution.B_integral (s : f.Solution γ ε) (hp : p ∈ square ε) :
    f.B p = f.B (-p.2,p.2) + (p.1+p.2) * initialMean (f.B * f.L) p :=
  initial_integral hp (fun q hq => (s.regular q hq).B) (fun q hq => (s.regular q hq).dB)

theorem Solution.h_integral (s : f.Solution γ ε) (hp : p ∈ square ε) :
    f.h p = f.h (-p.2,p.2) + (p.1+p.2) * initialMean (f.jetSource γ) p :=
  initial_integral hp (fun q hq => (s.regular q hq).jet) (fun _ hq => s.jet_rate hq)

end Fields

end QG.Scalar.Geometry.Optical
