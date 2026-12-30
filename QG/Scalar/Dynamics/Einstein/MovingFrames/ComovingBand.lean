import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingMarks
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingAnnuli
import QG.Scalar.Dynamics.Einstein.MovingFrames.InteriorPrice

/-! The whole interior contribution and the slope down to vacuum, from the same physical
entrance and waits. `sp:II:small-columns`. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c}

theorem response_constant_cost {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (C : ℝ) :
    subpower atTop L (fun _ => C) 0 := by
  intro ε hε
  simpa only [zero_add, Function.comp_def] using
    ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop |C|

/-- The same Taylor comparison gives the first price through the
entire low band and the vanishing interior price at both signs. -/
theorem response_comoving_band (w : Field x) (e : Canonical.Background x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hJ : ComovingPrice x x.J.symm) (hw : ComovingWaits x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E)
    (hD : ∀ L, 1 ≤ L → SlopeAt w s L (D L))
    {L b : ℕ → ℝ} (hSmall : SmallSignal L b) :
    (∃ C : ℕ → ℝ, subpower atTop L C 0 ∧
      ∀ᶠ n in atTop, ∀ v y : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ (L n)^(9/10 : ℝ)) →
        Graph (x.F.energy.power 1) v y → ‖D (L n) v‖ ≤ C n * ‖y‖) ∧
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ δ n ∧
      ∀ v z : x.H.E,
        (∀ᵐ r ∂x.F.energy.law v, r ∈ Ioc ((L n)^(2/3 : ℝ)) ((L n)^(9/10 : ℝ))) →
        Graph (x.F.energy.power (46/15)) v z →
        ‖Canonical.residual w e s D (L n) (b n) v‖ ≤ δ n * ‖z‖ := by
  obtain ⟨K,hK,hFit⟩ := response_comoving_marked w a S B hx hF hw hJ s
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  let C (n : ℕ) := annularLoss ((L n)^(9/10 : ℝ))*K
  let M (n : ℕ) := annularLoss ((L n)^(9/10 : ℝ))*(K+‖k‖)
  have hC : subpower atTop L C 0 :=
    response_annular_loss hSmall.1 (response_constant_cost hSmall.1 K)
  have hM : subpower atTop L M 0 :=
    response_annular_loss hSmall.1 (response_constant_cost hSmall.1 (K+‖k‖))
  have hPrice : ∀ᶠ n in atTop, 0 ≤ C n ∧ 0 ≤ M n ∧
      ∀ v : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ (L n)^(9/10 : ℝ)) →
      (∀ y, Graph (x.F.energy.power 1) v y → ‖D (L n) v‖ ≤ C n * ‖y‖) ∧
      (∀ b : ℝ, b ≠ 0 → |b| * L n ≤ 1 → ∀ y, Graph (x.F.energy.power (3/2)) v y →
        ‖Canonical.residual w e s D (L n) b v‖ ≤ M n * L n * ‖y‖) := by
    filter_upwards [hSmall.1.eventually_ge_atTop 1, hSmall.1.eventually hFit] with n hn h
    have hA := annularLoss_nonneg (Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 9/10))
    exact ⟨mul_nonneg hA hK, mul_nonneg hA (add_nonneg hK (norm_nonneg _)),
      response_comoving_annuli w e s D hn hK (hD _ hn)
        (fun R hR hRL v hv => (h R hR hRL v hv).2)⟩
  refine ⟨⟨C,hC,?_⟩,response_interior_price w e s D hSmall hM hC
    (hPrice.mono fun _ h => h.2.1) (hPrice.mono fun _ h => h.1) ?_⟩
  · filter_upwards [hPrice] with n h v y hv hy
    exact (h.2.2 v hv).1 y hy
  · filter_upwards [hPrice] with n h v hv
    obtain ⟨hs,hr⟩ := h.2.2 v (hv.mono fun _ hu => hu.2)
    exact ⟨hs, hr (b n)⟩

end QG.Scalar.Fields
