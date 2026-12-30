import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCentreValues
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleFlight
import QG.Scalar.Fields.Returns.Laws.CountLimit
import QG.Spectral.Atoms

/-! The fitted short-path response on the vacuum. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral

set_option autoImplicit false

/-- At radius one the scale path gives the fitted phase of the ordered
response on the vacuum with error bounded by `L^(1/2) / L`. -/
theorem response_short_value {c : Constants} {x : Realized c} {w : Field x}
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis} {W : ℝ → Unitary x.H x.H}
    {L b : ℕ → ℝ} {y : ℕ → History → ℝ → Amp} {s : TestsAtMarks}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hJ : ComovingPrice x x.J.symm) (hb : SmallSignal L b)
    (hOne : ∀ᶠ n in atTop, 1 ≤ (1 : ℝ) ∧ 1 ≤ (L n)^(2/3 : ℝ))
    (h : ∀ mark ∈ s, ScalePath w W ⟨L, fun _ => 1, hb.1, hOne⟩ b y mark.1) :
    ∀ᶠ n in atTop, ‖quantumResponse w s (L n) (b n) x.o -
      cis (responseCentrePhase s y c n (b n)) • x.o‖ ≤ (L n)^(1/2 : ℝ) / L n := by
  obtain ⟨M, hM, hValue⟩ := response_values_of_flight
    (fun mark hm => (h mark hm).flight (fun _ => rfl)) hx hF hJ hb
    (response_constant_cost hb.1 1) (Eventually.of_forall fun _ => le_rfl)
  have hVac : ∀ᵐ q ∂x.F.energy.law x.o, q ≤ (1 : ℝ) := by
    rw [show x.o = x.F.o from x.Q.vacuum]
    have hZero := (eigenLaw x.F.energy 0 x.F.o).mp
      (by simpa only [zero_smul] using vacuum_energy x.F)
    exact hZero.mono fun _ hq => hq.trans_le zero_le_one
  filter_upwards [hb.1.eventually_ge_atTop 1, hM (1/2) (by norm_num), hValue]
    with n hL hPrice hValue
  have hBound := hValue.2 x.o hVac
  rw [vacuum_norm x, mul_one] at hBound
  exact hBound.trans (div_le_div_of_nonneg_right
    ((le_abs_self _).trans (by simpa only [zero_add] using hPrice)) (zero_le_one.trans hL))

end QG.Scalar.Fields
