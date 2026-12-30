import QG.Scalar.Geometry.Optical.Null
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-! A regular characteristic system for the area derivative and scalar jet.
The Einstein constraint is used before integrating towards the axis. -/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Optical

set_option autoImplicit false
set_option maxHeartbeats 500000

def square (ε : ℝ) : Set Plane := Ioo (-ε) ε ×ˢ Ioo (-ε) ε

theorem open_square (ε : ℝ) : IsOpen (square ε) := isOpen_Ioo.prod isOpen_Ioo

theorem du_smooth {g : Plane → ℝ} {p : Plane} (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (du g) p :=
  (hg.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem dv_smooth {g : Plane → ℝ} {p : Plane} (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (dv g) p :=
  (hg.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem du_dv {g : Plane → ℝ} {p : Plane} (hg : ContDiffAt ℝ ∞ g p) :
    du (dv g) p = dv (du g) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  unfold du dv
  simpa [fderiv_clm_apply hd (differentiableAt_const _)] using
    hg.isSymmSndFDerivAt (by simp) (1,0) (0,1)

namespace Fields

variable {f : Fields} {γ ε : ℝ} {p : Plane}

/-- Smoothness and incoming orientation on the signed square. -/
structure Regular (f : Fields) (p : Plane) : Prop where
  radius : ContDiffAt ℝ ∞ f.r p
  factor : ContDiffAt ℝ ∞ f.E p
  scalar : ContDiffAt ℝ ∞ f.φ p
  incoming : 0 < f.B p

/-- Before imposing the equatorial data. -/
structure Solution (f : Fields) (γ ε : ℝ) : Prop where
  regular : ∀ p ∈ square ε, f.Regular p
  reflect : ∀ p ∈ square ε, f.r p.swap = -f.r p
  equations : ∀ p ∈ square ε, p.1 ≠ p.2 → f.Equations γ p

theorem Regular.A (h : f.Regular p) : ContDiffAt ℝ ∞ f.A p :=
  contDiffAt_const.mul (du_smooth h.radius)

theorem Regular.B (h : f.Regular p) : ContDiffAt ℝ ∞ f.B p :=
  contDiffAt_const.mul (dv_smooth h.radius)

theorem Regular.k (h : f.Regular p) : ContDiffAt ℝ ∞ f.k p :=
  h.factor.div h.B h.incoming.ne'

theorem Regular.T (h : f.Regular p) : ContDiffAt ℝ ∞ f.T p :=
  (contDiffAt_const.mul (dv_smooth h.scalar)).div h.B h.incoming.ne'

theorem Regular.H (h : f.Regular p) : ContDiffAt ℝ ∞ f.H p :=
  h.scalar.add (h.radius.mul h.T)

theorem Regular.jet (h : f.Regular p) : ContDiffAt ℝ ∞ f.h p := dv_smooth h.H

theorem Regular.L (h : f.Regular p) : ContDiffAt ℝ ∞ f.L p :=
  (du_smooth h.B).div h.B h.incoming.ne'

theorem Regular.dA (h : f.Regular p) : dv f.A p = -du f.B p := by
  have ha := dv_hasDerivAt ((du_smooth h.radius).differentiableAt (by simp))
  have hb := du_hasDerivAt ((dv_smooth h.radius).differentiableAt (by simp))
  rw [(dv_hasDerivAt (h.A.differentiableAt (by simp))).unique (ha.const_mul 2),
    (du_hasDerivAt (h.B.differentiableAt (by simp))).unique (hb.const_mul (-2)),du_dv h.radius]
  ring

theorem Regular.dB (h : f.Regular p) : du f.B p = f.B p * f.L p := by
  rw [Fields.L,mul_div_cancel₀ _ h.incoming.ne']

theorem Regular.dφ (h : f.Regular p) : dv f.φ p = -(f.B p * f.T p) / 2 := by
  rw [Fields.T,mul_div_cancel₀ _ h.incoming.ne']
  ring

theorem dRadius (f : Fields) (p : Plane) : dv f.r p = -f.B p / 2 := by
  unfold B
  ring

theorem Regular.transport (h : f.Regular p) (he : f.Equations γ p) :
    f.k p - f.A p = 2 * f.r p * f.L p := by
  have da := dv_hasDerivAt (h.A.differentiableAt (by simp))
  have dr := dv_hasDerivAt (h.radius.differentiableAt (by simp))
  have hm := (dv_hasDerivAt
    ((h.radius.mul h.A).differentiableAt (by simp))).unique (dr.mul da)
  change dv (f.r * f.A) p = _ at hm
  rw [he.angular,h.dA,h.dB,dRadius] at hm
  unfold Fields.k
  rw [sub_eq_iff_eq_add,div_eq_iff h.incoming.ne']
  linear_combination -2 * hm

private theorem through_axis {g j : Plane → ℝ} (hg : ContinuousAt g p) (hj : ContinuousAt j p)
    (h : ∀ᶠ q in 𝓝 p, q.1 ≠ q.2 → g q = j q) : g p = j p := by
  by_cases he : p.1 = p.2
  · have ht : Tendsto (fun u => (u,p.2)) (𝓝[≠] p.1) (𝓝 p) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique_of_eventuallyEq (hg.tendsto.comp ht) (hj.tendsto.comp ht)
    filter_upwards [ht.eventually h,self_mem_nhdsWithin] with u hu hne
    exact hu (fun he' => hne (he'.trans he.symm))
  exact h.self_of_nhds he

theorem Solution.full (s : f.Solution γ ε) (hp : p ∈ square ε) : f.Equations γ p := by
  have h := s.regular p hp
  have hEq := (open_square ε).eventually_mem hp
  refine ⟨?_,?_,?_⟩
  · exact through_axis (dv_smooth (h.radius.mul h.A)).continuousAt
      (h.factor.neg.div_const 2).continuousAt
      (hEq.mono fun q hq hne => (s.equations q hq hne).angular)
  · exact through_axis (dv_smooth h.k).continuousAt
      (((contDiffAt_const.mul h.factor).mul h.radius).mul (h.T.pow 2)).continuousAt
      (hEq.mono fun q hq hne => (s.equations q hq hne).radial)
  · exact through_axis (du_smooth h.H).continuousAt
      ((((h.k.sub h.A).neg.mul h.T).div_const 2).continuousAt)
      (hEq.mono fun q hq hne => (s.equations q hq hne).wave)

theorem Solution.axis (s : f.Solution γ ε) {u : ℝ} (hu : u ∈ Ioo (-ε) ε) :
    f.r (u,u) = 0 := by
  have h : f.r (u,u) = -f.r (u,u) := s.reflect (u,u) ⟨hu,hu⟩
  linarith

theorem Solution.swap (s : f.Solution γ ε) (hp : p ∈ square ε) :
    f.A p = f.B p.swap := by
  have hs : p.swap ∈ square ε := ⟨hp.2,hp.1⟩
  have hl := dv_hasDerivAt ((s.regular p.swap hs).radius.differentiableAt (by simp))
  have hr := (du_hasDerivAt ((s.regular p hp).radius.differentiableAt (by simp))).neg
  have h : dv f.r p.swap = -du f.r p := by
    apply hl.unique
    apply hr.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hp.1] with u hu
    exact s.reflect (u,p.2) ⟨hu,hp.2⟩
  rw [A,B,h]
  ring

theorem Solution.factor (s : f.Solution γ ε) (hp : p ∈ square ε) :
    f.E p = f.B p * (f.B p.swap + 2 * f.r p * f.L p) := by
  have h := s.regular p hp
  rw [← s.swap hp,← h.transport (s.full hp),add_sub_cancel,Fields.k,
    mul_div_cancel₀ _ h.incoming.ne']

/-- The radial derivative of H replaces the first divided difference
of the scalar. This identity costs no division by r. -/
theorem Regular.jet_eq (h : f.Regular p) : f.h p = -f.B p * f.T p + f.r p * dv f.T p := by
  have hd := (dv_hasDerivAt (h.scalar.differentiableAt (by simp))).add
    ((dv_hasDerivAt (h.radius.differentiableAt (by simp))).mul
      (dv_hasDerivAt (h.T.differentiableAt (by simp))))
  rw [Fields.h,(dv_hasDerivAt (h.H.differentiableAt (by simp))).unique hd,h.dφ,dRadius]
  ring

theorem Regular.scalar_primitive (h : f.Regular p) :
    HasDerivAt (fun v => f.r (p.1,v)^2 * f.T (p.1,v)) (f.r p * f.h p) p.2 := by
  have hd := ((dv_hasDerivAt (h.radius.differentiableAt (by simp))).pow 2).mul
    (dv_hasDerivAt (h.T.differentiableAt (by simp)))
  convert hd using 1
  rw [h.jet_eq,dRadius]
  norm_num
  ring

theorem Solution.radial_primitive (s : f.Solution γ ε) (hp : p ∈ square ε) :
    HasDerivAt (fun v => f.r (p.1,v)^2 * f.L (p.1,v))
      (-(γ/16) * f.E p * (f.r p * f.T p)^2) p.2 := by
  have h := s.regular p hp
  have hd := ((dv_hasDerivAt (h.radius.differentiableAt (by simp))).mul
    ((dv_hasDerivAt (h.k.differentiableAt (by simp))).sub
      (dv_hasDerivAt (h.A.differentiableAt (by simp))))).div_const 2
  have he : ∀ᶠ v in 𝓝 p.2,
      f.r (p.1,v)^2 * f.L (p.1,v) = f.r (p.1,v) * (f.k (p.1,v) - f.A (p.1,v)) / 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hp.2] with v hv
    have hm : (p.1,v) ∈ square ε := ⟨hp.1,hv⟩
    rw [(s.regular _ hm).transport (s.full hm)]
    ring
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  simp only [Pi.sub_apply, Prod.mk.eta]
  rw [(s.full hp).radial,h.dA,h.dB,dRadius,h.transport (s.full hp)]
  ring

/-- Transport along a fixed v ray, commuting the wave equation once.
The radial jet multiplying L is evaluated by the scalar identity. -/
theorem Solution.jet_rate (s : f.Solution γ ε) (hp : p ∈ square ε) :
    du f.h p = γ/16 * f.E p * f.r p * (f.T p)^3 -
      3/2 * f.B p * f.L p * f.T p - f.L p * f.h p := by
  have h := s.regular p hp
  have he : ∀ᶠ v in 𝓝 p.2, du f.H (p.1,v) =
      -(f.k (p.1,v) - f.A (p.1,v)) * f.T (p.1,v) / 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hp.2] with v hv
    exact (s.full (p := (p.1,v)) ⟨hp.1,hv⟩).wave
  have hd := ((((dv_hasDerivAt (h.k.differentiableAt (by simp))).sub
    (dv_hasDerivAt (h.A.differentiableAt (by simp)))).neg).mul
      (dv_hasDerivAt (h.T.differentiableAt (by simp)))).div_const 2
  have hu := (dv_hasDerivAt ((du_smooth h.H).differentiableAt (by simp))).unique
    (hd.congr_of_eventuallyEq he)
  simp only [Pi.neg_apply,Pi.sub_apply,Prod.mk.eta] at hu
  rw [h.jet_eq,Fields.h,du_dv h.H,hu,(s.full hp).radial,h.dA,h.dB,h.transport (s.full hp)]
  ring

end Fields

end QG.Scalar.Geometry.Optical
