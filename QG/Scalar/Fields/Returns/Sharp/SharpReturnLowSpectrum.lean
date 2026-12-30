import QG.Scalar.Fields.Returns.Sharp.SharpReturnLowPart
import QG.Scalar.Fields.Returns.Sharp.SharpReturnPrincipalPrice

/-! Low true spectrum of the first-kick remainder, from uniform Hilbert
approximation by the unchanged appended enclosure. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Recognition QG.Spectral QG.Canonical.BindingRanges

variable {c : Constants} {x : Realized c} {f : Factors x}
  {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {T : QG.Canonical.BH.IdleLaw.Table B}
  {D : QG.Canonical.BH.IdleLaw.Placement M T} {L : QG.Canonical.BH.IdleLaw.Chart D}

/-- If the truncated remainder has ordinary energy at least (d a^{5/3}),
the low true spectrum disappears whenever the principal comparison retains
(r>3q/5) at any positive graph order (q). The uniform Hilbert truncation
error is taken first. -/
theorem sharpReturn_true_lowSpectrum_of_enclosure (hAssigned : Assigned x f) (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) {δ : ℝ} (hδ : 0 < δ)
    {ι : Type*} {l : Filter ι} {a : ι → ℝ} (ha : Tendsto a l atTop) (ξ : ι → x.H.E)
    (hB : x.D.energy.nonnegative) {q r C d : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hslack : q < 5*r/3) (hC : 0 ≤ C) (hd : 0 < d)
    (hCompare : ∀ u z, Graph (x.F.energy.power q) u z →
      x.F.energy.graphBound r (f.placement.symm (f.regular.symm (f.radial.symm u))) (C*‖z‖))
    (hApprox : ∀ ε > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ᶠ i in l, ∃ v : x.H.E,
      ‖v‖ ≤ K ∧ ‖ξ i-x.J v‖ ≤ ε ∧ (∀ j, D.Q j v = 0) ∧
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
        sharpSpectator c δ k σ ∧ (∀ j, frequency c (k j) ≤ 1) ∧
        d*(a i)^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1)) :
    Tendsto (fun i => ‖x.D.energy.P (Iic (2*(c.mass*a i))) (ξ i)‖) l (𝓝 0) := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hScale := (tendsto_const_mul_atTop_of_pos hm).mpr ha
  apply sharpReturn_lowPart_tendsto_zero_of_approx x.D.energy hB hScale hq hslack ξ
  intro ε hε
  obtain ⟨K,hK,happ⟩ := hApprox ε hε
  refine ⟨C*d^(-r)*K*c.mass^(5*r/3), by positivity, ?_⟩
  filter_upwards [happ,ha.eventually (eventually_gt_atTop (0 : ℝ))] with i hi hai
  obtain ⟨v,hvN,hclose,hLate,hSupp⟩ := hi
  obtain ⟨z,hz,hzn⟩ := sharpSpectator_true_inversePower_of_principal hAssigned A E hδ
    (fun n => (hSupp n).mono fun _ hk σ hne => (hk σ hne).1)
    (fun n => (hSupp n).mono fun _ hk σ hne => (hk σ hne).2.1)
    hLate hai hd hq hr hC
    (fun n => (hSupp n).mono fun _ hk σ hne => (hk σ hne).2.2) hCompare
  have hcancel : c.mass^(5*r/3) * c.mass^(-(5*r/3)) = 1 := by
    rw [← Real.rpow_add hm, add_neg_cancel, Real.rpow_zero]
  refine ⟨x.J v,z,hclose,hz,hzn.trans ?_⟩
  calc
    _ ≤ C*d^(-r)*(a i)^(-(5*r/3))*K := mul_le_mul_of_nonneg_left hvN (by positivity)
    _ = C*d^(-r)*K*c.mass^(5*r/3)*(c.mass*a i)^(-(5*r/3)) := by
      rw [Real.mul_rpow hm.le hai.le]
      calc
        _ = C*d^(-r)*K*(c.mass^(5*r/3)*c.mass^(-(5*r/3)))*(a i)^(-(5*r/3)) := by
          rw [hcancel]; ring
        _ = _ := by ring

end QG.Scalar.Fields
