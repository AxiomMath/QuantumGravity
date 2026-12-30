import QG.Cutoffs.UniformPrices
import Mathlib.Analysis.Complex.Schwarz

/-! Derivatives of the full integer Taylor jets on complex balls. A
unit enlargement at each order pays for the Cauchy estimate. -/

noncomputable section
open Filter Metric
namespace QG.Cutoffs
open ScalarModel

variable {Ω : Type*} {n : ℕ}

theorem polynomialAnalytic (p : SymbolPoly n) :
    AnalyticOnNhd ℂ (polynomialValue p) Set.univ := by
  have mon (l : List (Variable n)) :
      AnalyticOnNhd ℂ (fun z : ComplexPoint n => (l.map z).prod) Set.univ := by
    induction l with
    | nil => exact analyticOnNhd_const
    | cons a l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact ((ContinuousLinearMap.proj a : ComplexPoint n →L[ℂ] ℂ).analyticOnNhd _).mul ih
  induction p with
  | nil => exact analyticOnNhd_const
  | cons a p ih =>
    change AnalyticOnNhd ℂ
      (fun z => (a.1 : ℂ) * (a.2.map z).prod + polynomialValue p z) Set.univ
    exact (analyticOnNhd_const.mul (mon a.2)).add ih

theorem analyticErrors {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (f : ℕ → Ω → E → F)
    (ha : ∀ d θ, AnalyticOnNhd ℂ (f d θ) Set.univ)
    (h : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ d in atTop, ∀ θ z, z ∈ closedBall 0 R → ‖f d θ z‖ < ε)
    (k : ℕ) (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ θ z, z ∈ closedBall 0 R → ‖iteratedFDeriv ℂ k (f d θ) z‖ < ε := by
  induction k generalizing R ε with
  | zero => simpa only [norm_iteratedFDeriv_zero] using h R hR ε hε
  | succ k ih =>
    filter_upwards [ih (R+1) (by positivity) (ε/3) (by positivity)] with d hd θ z hz
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,LinearIsometryEquiv.norm_map]
    let g := iteratedFDeriv ℂ k (f d θ)
    have hg : DifferentiableOn ℂ g (ball z 1) :=
      ((ha d θ).iteratedFDeriv k).differentiableOn.mono (Set.subset_univ _)
    have hm : Set.MapsTo g (ball z 1) (closedBall (g z) (2*(ε/3))) := by
      intro x hx
      have he : ∀ y ∈ ball z 1, ‖g y‖ < ε/3 := by
        intro y hy
        apply hd θ y
        rw [mem_ball] at hy
        rw [mem_closedBall] at hz ⊢
        linarith [dist_triangle y z 0]
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [he x hx,he z (mem_ball_self zero_lt_one)])
    exact (Complex.norm_fderiv_le_div_of_mapsTo_ball hg hm zero_lt_one).trans_lt (by linarith)

theorem UniformPrices.derivatives {q : Approximation.Degrees} {P : Ω → Expansion n}
    (h : UniformPrices q P) (k : ℕ) (R : ℝ) (hR : 0 < R) :
    TendstoUniformly (fun d (z : Ω × ↥(closedBall (0 : ComplexPoint n) R)) =>
      iteratedFDeriv ℂ k (polynomialValue ((P z.1).jet d)) z.2)
      (fun z => iteratedFDeriv ℂ k (P z.1).series.sum z.2) atTop := by
  let f := fun d θ => (P θ).series.sum - polynomialValue ((P θ).jet d)
  have ha : ∀ d θ, AnalyticOnNhd ℂ (f d θ) Set.univ :=
    fun d θ => (P θ).analytic.sub (polynomialAnalytic _)
  refine tendstoUniformly_iff.mpr fun ε hε => ?_
  have he := analyticErrors f ha (fun r hr δ hδ => ?_) k R hR ε hε
  · filter_upwards [he] with d hd z
    have hv := hd z.1 z.2 z.2.property
    rw [dist_eq_norm]
    dsimp only [f] at hv
    rw [iteratedFDeriv_sub (P z.1).analytic.contDiff (polynomialAnalytic _).contDiff,
      Pi.sub_apply] at hv
    exact hv
  · filter_upwards [tendstoUniformly_iff.mp (h.symbols r hr) δ hδ] with d hd θ z hz
    have hv := hd (θ,⟨z,hz⟩)
    rwa [dist_eq_norm] at hv

end QG.Cutoffs
