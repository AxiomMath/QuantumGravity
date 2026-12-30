import QG.Scalar.Measurements.Stations.Rays.StationCapCurrent

/-! The energy current on a closed rectangle. Only the extensions of the
density and flux are used on the axis. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {l d C : ℝ} {E F E₀ F₀ : ℝ × ℝ → ℝ}

/-- A current with a controlled divergence and causal radial flux. -/
structure StationWardCurrent (l d C : ℝ) (E F E₀ F₀ : ℝ × ℝ → ℝ) : Prop where
  energy : ContinuousOn E₀ (Icc 0 l ×ˢ Icc 0 d)
  flux : ContinuousOn F₀ (Icc 0 l ×ˢ Icc 0 d)
  axis : ∀ t ∈ Icc 0 l, F₀ (t,0) = 0
  rep : ∀ p ∈ Icc 0 l ×ˢ Icc 0 d, 0 < p.2 → E₀ p = E p ∧ F₀ p = F p
  reg : ∀ p ∈ Icc 0 l ×ˢ Icc 0 d, 0 < p.2 → ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p
  causal : ∀ p ∈ Icc 0 l ×ˢ Icc 0 d, 0 < p.2 → |F p| ≤ E p
  bound : ∀ p ∈ Icc 0 l ×ˢ Icc 0 d, 0 < p.2 →
    |angularSliceDeriv E p + radialSliceDeriv F p| ≤ C * E p

theorem StationWardCurrent.density (J : StationWardCurrent l d C E F E₀ F₀)
    {p : ℝ × ℝ} (hp : p ∈ Icc 0 l ×ˢ Icc 0 d) (hx : 0 < p.2) : 0 ≤ E₀ p := by
  rw [(J.rep p hp hx).1]
  exact (abs_nonneg _).trans (J.causal p hp hx)

theorem StationWardCurrent.slice (J : StationWardCurrent l d C E F E₀ F₀)
    {t r : ℝ} (ht : t ∈ Icc 0 l) (hr : r ≤ d) :
    ContinuousOn (fun x => E₀ (t,x)) (Icc 0 r) :=
  J.energy.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨ht,Icc_subset_Icc_right hr hx⟩)

private theorem wardMultiplierOrder {e f r m n σ C : ℝ} (hs : |σ| = 1)
    (hm : 0 ≤ m) (he : |f| ≤ e) (hr : |r| ≤ C*e) (hn : ℝ) (hd : |n| ≤ σ * hn) :
    0 ≤ (C*m+σ*hn)*e + σ*n*f + σ*m*r := by
  have flux : -(σ*hn*e) ≤ σ*n*f := by
    apply (abs_le.mp (show |σ*n*f| ≤ σ*hn*e from ?_)).1
    rw [abs_mul,abs_mul,hs,one_mul]
    exact mul_le_mul hd he (abs_nonneg _) ((abs_nonneg _).trans hd)
  have div : -(m*(C*e)) ≤ σ*m*r := by
    apply (abs_le.mp (show |σ*m*r| ≤ m*(C*e) from ?_)).1
    rw [abs_mul,abs_mul,hs,one_mul,abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left hr hm
  linarith only [flux,div]

/-- The same multiplier argument works for expanding and contracting cutoffs. -/
theorem StationWardCurrent.multiplier (J : StationWardCurrent l d C E F E₀ F₀)
    {σ : ℝ} (hs : |σ| = 1) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (pos : ∀ p, 0 ≤ u p) (speed : ∀ p, |radialSliceDeriv u p| ≤ σ * angularSliceDeriv u p)
    (p : ℝ × ℝ) (hp : p ∈ Icc 0 l ×ˢ Icc 0 d) (hx : 0 < p.2) :
    let w := fun q : ℝ × ℝ => Real.exp (σ*C*q.1) * (σ * u q)
    0 ≤ angularSliceDeriv (fun q => w q * E q) p + radialSliceDeriv (fun q => w q * F q) p := by
  intro w
  obtain ⟨hE,hF⟩ := J.reg p hp hx
  have ht : HasDerivAt (fun t => w (t,p.2))
      (Real.exp (σ*C*p.1) * (C*u p + σ*angularSliceDeriv u p)) p.1 := by
    have sq : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
    refine ((((hasDerivAt_id' p.1).const_mul (σ*C)).exp).fun_mul
      ((seedUpper_sliceU (hu.contDiffAt.differentiableAt_one (x := p))).const_mul σ)).congr_deriv ?_
    ring_nf
    simp only [sq,one_mul]
  have hr : HasDerivAt (fun x => w (p.1,x))
      (Real.exp (σ*C*p.1) * (σ*radialSliceDeriv u p)) p.2 :=
    ((seedUpper_sliceR (hu.differentiable_one p)).const_mul σ).const_mul (Real.exp (σ*C*p.1))
  unfold angularSliceDeriv radialSliceDeriv
  rw [(ht.fun_mul (seedUpper_sliceU hE.differentiableAt_one)).deriv,
      (hr.fun_mul (seedUpper_sliceR hF.differentiableAt_one)).deriv]
  have order := wardMultiplierOrder hs (pos p) (J.causal p hp hx) (J.bound p hp hx) _ (speed p)
  apply (mul_nonneg (Real.exp_pos (σ*C*p.1)).le order).trans_eq
  dsimp only [w,angularSliceDeriv,radialSliceDeriv]
  ring

end QG.Scalar.Measurements.Stations
