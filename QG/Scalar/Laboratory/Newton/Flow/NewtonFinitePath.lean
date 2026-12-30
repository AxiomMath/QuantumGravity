import QG.Scalar.Laboratory.Newton.Flow.NewtonBandSolution
import QG.Scalar.Laboratory.Newton.Flow.NewtonOrbitContinuation

/-! A single physical solution for the full finite Hamiltonian, with
a strict time margin for the weighted derivatives at both ends. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open QG.Scalar.Geometry (lower_X xNorm_eq_of_ae)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

private theorem signed_margin {τ r : ℝ} {p : ℝ → ℝ} (hτ : 0 ≤ τ)
    (cont : ContinuousOn p (Icc (-(τ+1)) (τ+1))) (inside : ∀ t, |t| ≤ τ → p t < r) :
    ∃ T ∈ Ioc τ (τ+1), ∀ t, |t| ≤ T → p t < r := by
  have ends (s : ℝ) (hs : |s| ≤ τ) : ContinuousAt p s := by
    have h := abs_lt.mp (hs.trans_lt (lt_add_one τ))
    exact cont.continuousAt (Icc_mem_nhds h.1 h.2)
  have hpos := (abs_of_nonneg hτ).le
  have hneg := (abs_neg τ).le.trans hpos
  have near : ∀ᶠ s in 𝓝 τ, p s < r ∧ p (-s) < r :=
    ((ends τ hpos).eventually_lt_const (inside τ hpos)).and
      (((ends (-τ) hneg).comp (continuousAt_id.neg)).eventually_lt_const (inside (-τ) hneg))
  obtain ⟨δ,hδ,good⟩ := Metric.eventually_nhds_iff.mp near
  let T := τ + min 1 (δ/2)
  have hT : T ≤ τ+1 := add_le_add le_rfl (min_le_left _ _)
  refine ⟨T,⟨lt_add_of_pos_right _ (lt_min zero_lt_one (half_pos hδ)),hT⟩,?_⟩
  intro t ht
  by_cases hi : |t| ≤ τ
  · exact inside t hi
  have hd : dist |t| τ < δ := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr (lt_of_not_ge hi))]
    exact (sub_le_iff_le_add'.mpr ht).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
  have h := good hd
  rcases le_total 0 t with ht'|ht'
  · simpa only [abs_of_nonneg ht'] using h.1
  · simpa only [abs_of_nonpos ht',neg_neg] using h.2

/-- The same gradient represents the physical first variation through
the extended time interval. -/
structure NewtonFinitePath (F : E → ℝ) (r τ : ℝ) (z : Amp)
    (y : ℝ → Amp) (grad : Amp → Amp) : Prop where
  extend : ∃ T > τ, solves (r+1) grad z y T ∧ ∀ s, |s| ≤ T → xNorm 2 (y s) < r
  gradient : ∀ t, X 2 (grad (y t)) ∧
    newtonPoint (grad (y t)) = newtonGradient F (newtonPoint (y t))

/-- Stop the clipped evolution only after the prescribed interval.
A common initial L² tolerance yields order-two accuracy and a
uniform high bound even as the finite list and band vary. -/
theorem newton_finite_path {c : Constants} {r τ D U : ℝ} {q : ℝ → Amp}
    (h : NewtonOrbit c r τ q) (hr : 0 < r) {m : ℕ} (hm : 6 ≤ m)
    (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∃ B > (0:ℝ), ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ {f : E → ℝ},
      NewtonInteraction f r D m → NewtonGradientAccuracy c q τ f η →
      ∀ (N : ℕ) {Φ : ℝ → E → ℝ},
        (∀ z, strongFree z + f z = Φ (strongFree z) (newtonCut N z)) →
        (∀ x, Differentiable ℝ (fun e => Φ e x)) →
        Continuous (fun z : E => deriv (fun e => Φ e (newtonCut N z)) (strongFree z)) →
      ∀ {z : Amp}, SmoothEnergy z → xNorm m z ≤ U → normAmp (z - q 0) ≤ η →
      ∃ y grad, NewtonFinitePath (fun x => strongFree x + f x) r τ z y grad ∧
        ∀ t, |t| ≤ τ → xNorm m (y t) ≤ B ∧ xNorm 2 (y t - q t) ≤ ε := by
  obtain ⟨A,hA,ref⟩ := h.high
  obtain ⟨B,hB,continuePath⟩ := newton_orbit_continuation h hr hm hD hU
  refine ⟨B,hB,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,upgrade⟩ := newton_split_accuracy 2 (add_nonneg hB.le hA) hε
  obtain ⟨η,hη,solve⟩ := continuePath δ hδ
  refine ⟨η,hη,?_⟩
  intro f hf acc N Φ split hΦ hc z hz high near
  have ht := h.time
  obtain ⟨y,grad,hy,smooth,cont,rep,run⟩ :=
    newton_band_solution (hf.lower (by omega)) hr (show 0 ≤ τ+1 by positivity)
      N split hΦ hc hz
  have upper := (lt_add_one τ).le
  have subset : Icc (-τ) τ ⊆ Icc (-(τ+1)) (τ+1) := Icc_subset_Icc (neg_le_neg upper) upper
  have init : normAmp (y 0 - q 0) ≤ η := by
    rw [← xNorm_zero_eq_normAmp,xNorm_eq_of_ae _ (hy.sub EventuallyEq.rfl),xNorm_zero_eq_normAmp]
    exact near
  obtain ⟨_,bound⟩ := solve hf acc smooth (fun j => (cont j).mono subset) rep
    (fun T hT hTτ => run T hT (hTτ.trans upper)) ((xNorm_eq_of_ae m hy).trans_le high) init
  obtain ⟨T,⟨hT,hT'⟩,inside⟩ := signed_margin ht (cont 2) (fun s hs => (bound s hs).1)
  have sol := run T (ht.trans hT.le) hT' (fun s hs => (inside s hs).le)
  refine ⟨y,grad,⟨⟨T,hT,sol,inside⟩,fun t => ⟨(rep t).1,
    (rep t).2.trans (newton_gradient_eq (hf.gradient _)).symm⟩⟩,?_⟩
  intro t ht
  obtain ⟨_,hHigh,hClose⟩ := bound t ht
  have h₃ := lower_X (by omega : 3 ≤ m) (smooth t m)
  have hq := lower_X (by decide : 3 ≤ 6) (h.smooth t ht 6)
  exact ⟨hHigh,upgrade (x_sub h₃.1 hq.1)
    ((xNorm_sub_le_add h₃.1 hq.1).trans
      (add_le_add (h₃.2.trans hHigh) (hq.2.trans (ref t ht)))) hClose⟩

end QG.Scalar.Laboratory
