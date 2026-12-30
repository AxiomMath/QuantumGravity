import QG.Scalar.Geometry.Optical.Sampling
import QG.Scalar.Measurements.Stations.Cells.StationCellSpatial

/-! Recover both equatorial traces by differentiating along the equator.
Here ψ is evaluated at isotropic position −v. -/

noncomputable section
open Set Filter
open scoped Topology

namespace QG.Scalar.Geometry.Optical

open QG.Scalar.Measurements.Stations (stationCellSpatial)

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Equator

variable (ψ : Plane × ℝ → ℝ)

def radius (w : Plane × ℝ) := ψ w ^ 2 * (-w.2)

def incoming (w : Plane × ℝ) := -deriv (fun s => radius ψ (w.1,s)) w.2

def slope (w : Plane × ℝ) :=
  -(w.1.1 * (1 - w.1.2 * w.2^2) / ψ w ^ 4) / incoming ψ w

def primitive (w : Plane × ℝ) := radius ψ w * slope ψ w

def jet (w : Plane × ℝ) :=
  deriv (fun s => primitive ψ (w.1,s)) w.2 -
    (ψ w ^ 4 / incoming ψ w - incoming ψ w) * slope ψ w / 2

variable {ψ}

theorem traces (hψ : AnalyticAt ℝ ψ 0) (h0 : ψ 0 = 1) :
    ∃ d : Initial, d.B = incoming ψ ∧ d.h = jet ψ := by
  have hr : AnalyticAt ℝ (radius ψ) 0 := (hψ.fun_pow 2).fun_mul analyticAt_snd.neg
  have hB : AnalyticAt ℝ (incoming ψ) 0 := by
    have h := stationCellSpatial hr 1
    simp only [iteratedDeriv_one] at h
    exact h.neg
  have hb : incoming ψ 0 = 1 := by
    have hp : DifferentiableAt ℝ (fun s => ψ (0,s)) 0 :=
      (hψ.fun_comp_of_eq (f := fun s : ℝ => ((0 : Plane),s))
        (analyticAt_const.prod analyticAt_id) (x := 0) rfl).differentiableAt
    have hd := ((hp.hasDerivAt.pow 2).fun_mul (hasDerivAt_id' (0:ℝ)).neg).deriv
    have hp₀ : ψ (0,0) = 1 := h0
    change -deriv (fun s => ψ (0,s) ^ 2 * (-s)) 0 = 1
    simp only [Pi.pow_apply,Pi.neg_apply] at hd
    rw [hd]
    simp [hp₀]
  have hψ' : ψ 0 ^ 4 ≠ 0 := by rw [h0]; norm_num
  have hb' : incoming ψ 0 ≠ 0 := by rw [hb]; norm_num
  have hT : AnalyticAt ℝ (slope ψ) 0 := by
    have hN : AnalyticAt ℝ (fun w : Plane × ℝ => w.1.1 * (1 - w.1.2 * w.2^2)) 0 :=
      (analyticAt_fst.comp analyticAt_fst).fun_mul (analyticAt_const.fun_sub
        ((analyticAt_snd.comp analyticAt_fst).fun_mul (analyticAt_snd.pow 2)))
    exact (hN.div (hψ.pow 4) hψ').neg.div hB hb'
  have hH : AnalyticAt ℝ (primitive ψ) 0 := hr.fun_mul hT
  have hH' := stationCellSpatial hH 1
  simp only [iteratedDeriv_one] at hH'
  have hj : AnalyticAt ℝ (jet ψ) 0 :=
    hH'.fun_sub (((((hψ.pow 4).div hB hb').fun_sub hB).fun_mul hT).div analyticAt_const
      (by norm_num))
  exact ⟨⟨incoming ψ,jet ψ,hB,hj,hb⟩,rfl,rfl⟩

private theorem diagonal {g : Plane → ℝ} {v : ℝ} (hg : DifferentiableAt ℝ g (-v,v)) :
    deriv (fun s => g (-s,s)) v = dv g (-v,v) - du g (-v,v) := by
  have hd : HasDerivAt (fun s : ℝ => (-s,s)) (-1,1) v :=
    (hasDerivAt_id' v).neg.prodMk (hasDerivAt_id' v)
  have he : deriv (fun s => g (-s,s)) v = fderiv ℝ g (-v,v) (-1,1) :=
    (hg.hasFDerivAt.comp_hasDerivAt (f := fun s => (-s,s)) v hd).deriv
  rw [he,
    show ((-1,1) : Plane) = (0,1) - (1,0) by simp,map_sub]
  rfl

theorem agrees {γ ε : ℝ} {f : Fields} {a : Plane} {d : Initial}
    (hB : d.B = incoming ψ) (hj : d.h = jet ψ) (hf : f.Solution γ ε)
    (he : ∀ v ∈ Ioo (-ε) ε, let p : Plane := (-v,v)
      f.A p = f.B p ∧ f.r p = radius ψ (a,v) ∧ f.E p = ψ (a,v)^4 ∧ f.φ p = 0 ∧
        2 * dv f.φ p = a.1 * (1 - a.2 * v^2) / ψ (a,v)^4) : d.agrees a f ε := by
  have hm (v : ℝ) (hv : v ∈ Ioo (-ε) ε) : ((-v,v) : Plane) ∈ square ε :=
    ⟨⟨by linarith [hv.2],by linarith [hv.1]⟩,hv⟩
  have hb (v : ℝ) (hv : v ∈ Ioo (-ε) ε) : f.B (-v,v) = incoming ψ (a,v) := by
    have hr : (fun s => f.r (-s,s)) =ᶠ[𝓝 v] fun s => radius ψ (a,s) := by
      filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
      exact (he s hs).2.1
    rw [incoming,← hr.deriv_eq,diagonal ((hf.regular _ (hm v hv)).radius.differentiableAt
      (by simp))]
    have h := (he v hv).1
    unfold Fields.A Fields.B at *
    linarith
  have ht (v : ℝ) (hv : v ∈ Ioo (-ε) ε) : f.T (-v,v) = slope ψ (a,v) := by
    rw [Fields.T,neg_mul,(he v hv).2.2.2.2,hb v hv]
    rfl
  intro v hv
  have hH : (fun s => f.H (-s,s)) =ᶠ[𝓝 v] fun s => primitive ψ (a,s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
    obtain ⟨_,hr,_,hφ,_⟩ := he s hs
    rw [Fields.H,hr,hφ,zero_add,ht s hs]
    rfl
  obtain ⟨hA,_,hE,_⟩ := he v hv
  rw [hB,hj]
  refine ⟨hb v hv,?_⟩
  rw [jet,← hH.deriv_eq,diagonal ((hf.regular _ (hm v hv)).H.differentiableAt (by simp)),
    (hf.full (hm v hv)).wave,Fields.k,hA,hE,ht v hv,hb v hv,Fields.h]
  ring

end Equator

end QG.Scalar.Geometry.Optical
