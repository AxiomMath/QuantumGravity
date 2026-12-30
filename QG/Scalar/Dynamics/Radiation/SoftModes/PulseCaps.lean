import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRestoredGraphs
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingCentre

/-! The two local inputs for a closing pulse, with the same phase and fitted label. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private outgoing_uniform_ball_rate from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingLowDyad
open private response_projection_supported from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

variable {c : Constants} {x : Realized c} {L b γ : ℕ → ℝ}

/-- Only two estimates on ordinary incident dyads are needed for the
growing-ball transfer. No estimate on a second unrestricted tail enters. -/
theorem cappedOrders_of_dyads (U : ℕ → Op x.H) (hL : Tendsto L atTop atTop)
    (hLow : ∀ m > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ j : ℕ,
      (2:ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10 : ℝ)) →
      x.F.energy.graphBound m (U n v) (C*((2:ℝ)^j)^m*‖v‖))
    (hBand : ∀ m > (0:ℝ), ∃ G : ℕ → ℝ, subpower atTop L G 0 ∧
      ∀ᶠ n in atTop, ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10 : ℝ)) →
      x.F.energy.graphBound m (U n v) (|G n| * ((2:ℝ)^j)^m*‖v‖)) :
    CappedOrders x L U := by
  intro m p hm hp ρ hρ hρ'
  obtain ⟨a,hma,hap⟩ := exists_between hp
  obtain ⟨C,hC,hc⟩ := hLow m hm
  obtain ⟨G,hG,hg⟩ := hBand m hm
  have hRatio : (2:ℝ)^(a-p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hap)
  refine ⟨(1+C)*(1+(1-(2:ℝ)^(a-p))⁻¹), by positivity [sub_pos.mpr hRatio], ?_⟩
  have hGap := sub_pos.mpr hma
  filter_upwards [hc,hg,hL.eventually (eventually_ge_atTop 1),
    hG ((1/100)*(a-m)) (by positivity)] with n hn hgn hLn hGn
  intro v z hz
  have hLp := zero_lt_one.trans_le hLn
  have hMax := Real.rpow_le_rpow_of_exponent_le hLn hρ'.le
  refine rareReturn_outgoing_dyadic_cap _ (freeOrbit x.F c.quantum).positive (U n)
    (hm.trans hp).le hap (Real.one_le_rpow hLn hρ.le) (by positivity) ?_ hz
  intro j hj y hy
  let R := (2:ℝ)^j
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRp := zero_lt_one.trans_le hR
  have hBand' : rareReturnOutgoingBand x.F.energy y R ((L n)^(9/10 : ℝ)) :=
    hy.mono fun _ h => ⟨h.1,h.2.1,h.2.2.trans hMax⟩
  by_cases hl : R ≤ (L n)^(1/100 : ℝ)
  · obtain ⟨u,hu,hun⟩ := hn j hl y hBand'
    exact ⟨u,hu,hun.trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (le_add_of_nonneg_left zero_le_one) (Real.rpow_le_rpow_of_exponent_le hR hma.le)
      (by positivity) (by positivity)) (norm_nonneg _))⟩
  · obtain ⟨u,hu,hun⟩ := hgn j (hj.trans hMax) y hBand'
    have hSub : |G n| ≤ R^(a-m) := by
      rw [zero_add, Real.rpow_mul hLp.le] at hGn
      exact hGn.trans (Real.rpow_le_rpow (by positivity) (le_of_not_ge hl) hGap.le)
    refine ⟨u,hu,hun.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    calc
      |G n| * R^m ≤ R^(a-m)*R^m := mul_le_mul_of_nonneg_right hSub (by positivity)
      _ = R^a := by rw [← Real.rpow_add hRp, sub_add_cancel]
      _ ≤ (1+C)*R^a := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hC)

/-- A uniform norm error on the moving low dyads tends to zero on
each fixed cap, including its top partial dyad. -/
private theorem pulse_norm_on_caps (U : ℕ → Op x.H) (hL : Tendsto L atTop atTop)
    {K : ℝ} (hK : 0 ≤ K)
    (hU : ∀ᶠ n in atTop, ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10 : ℝ)) →
      ‖U n v‖ ≤ K * (L n)^(-(1/4) : ℝ) * ‖v‖)
    (D : ℝ) (v : x.H.E) (hv : x.F.energy.P (Iic D) v = v) :
    Tendsto (fun n => U n v) atTop (𝓝 0) := by
  let E := x.F.energy
  let M := max D 0
  have hM : 0 ≤ M := le_max_right _ _
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  have hAE : ∀ᵐ e ∂E.law v, e ≤ M := by
    have h := response_projection_supported E (measurableSet_Iic (a := D)) v
    rw [show E.P (Iic D) v = v from hv] at h
    exact h.mono fun _ he => (mem_Iic.mp he).trans (le_max_left _ _)
  obtain ⟨z,hz,_⟩ := positivePower_of_upper_support E hE zero_le_one hM hAE
  let A := 1 + (1-(2:ℝ)^((0:ℝ)-1))⁻¹
  have hRate : Tendsto (fun n => K*(L n)^(-(1/4) : ℝ)*A*‖z‖) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4:ℝ))).comp hL
    simpa only [Function.comp_apply, mul_zero, zero_mul] using
      ((h.const_mul K).mul_const A).mul_const ‖z‖
  have hCut : Tendsto (fun n => (L n)^(1/100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/100:ℝ))).comp hL
  apply squeeze_zero_norm' _ hRate
  filter_upwards [hU,hL.eventually (eventually_ge_atTop 1),
    hCut.eventually (eventually_ge_atTop (1+M))] with n hn hLn hMn
  have hLp := zero_lt_one.trans_le hLn
  have hBound : E.graphBound 0 (U n (E.P (Iic ((1+M)-1)) v))
      (K*(L n)^(-(1/4) : ℝ)*A*‖z‖) := by
    apply rareReturn_outgoing_dyadic_cap E hE (U n) zero_le_one
      (show (0:ℝ) < 1 from zero_lt_one) (le_add_of_nonneg_right hM) (by positivity) _ hz
    intro j hj y hy
    have hMax : 1+M ≤ (L n)^(9/10 : ℝ) :=
      hMn.trans (Real.rpow_le_rpow_of_exponent_le hLn (by norm_num))
    have h := hn j (hj.trans hMn) y
      (hy.mono fun _ a => ⟨a.1,a.2.1,a.2.2.trans hMax⟩)
    exact ⟨_, (powerZero _ _ _).mpr rfl, by simpa only [Real.rpow_zero, mul_one]⟩
  have hId : E.P (Iic (1+M-1)) v = v := by
    have hi : Iic D ⊆ Iic (1+M-1) := Iic_subset_Iic.mpr (by linarith [le_max_left D 0])
    change E.P (Iic D) v = v at hv
    conv_lhs => rw [← hv]
    change (E.P (Iic (1+M-1)) * E.P (Iic D)) v = v
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_eq_right.mpr hi, hv]
  rw [hId] at hBound
  obtain ⟨a,ha,han⟩ := hBound
  rwa [(powerZero _ _ _).mp ha]

/-- The normalized signed comparison, the fitted label and the output
band bounds suffice for both pulse inputs of the full-list proof. -/
theorem pulse_comparisons_of_normalized (w : Field x) (d : History) {r : Amp}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hr : Amplitude r)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (g : ℕ → Amp) (hg : ∀ n, Amplitude (g n))
    (hCentre : Tendsto (fun n => normAmp (g n - countScale L b n • r)) atTop (𝓝 0))
    (hWeights : ∀ k : ℕ, ∃ B ≥ (0:ℝ), ∀ᶠ n in atTop,
      X k (toEnergy c (g n)) ∧ xNorm k (toEnergy c (g n)) ≤ B ∧ normAmp (g n) ≤ B)
    {G : ℕ → ℝ} (hG : subpower atTop L G 0)
    (hBall : ∀ᶠ n in atTop, ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10 : ℝ)) →
      ‖(S.displacement (g n)).symm (rareReturnOutgoingActual w d L b γ n v) -
        x.F.free (duration d) v‖ ≤
        |G n| * (|b n| * (2:ℝ)^j + (L n)^(-(2:ℝ))*((2:ℝ)^j)^3)*‖v‖)
    (hBand : ∀ m > (0:ℝ), ∃ B : ℕ → ℝ, subpower atTop L B 0 ∧
      ∀ᶠ n in atTop, ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10 : ℝ)) →
      x.F.energy.graphBound m (rareReturnOutgoingActual w d L b γ n v)
        (|B n| * ((2:ℝ)^j)^m * ‖v‖)) :
    ClosingListNormOnCaps w d r L b γ ∧ CappedOrders x L (rareReturnOutgoingActual w d L b γ) := by
  constructor
  · apply rareReturn_outgoing_finite_norm_of_centre w d r L b γ S hF hL hb hr g hg hCentre
    obtain ⟨K,hK,hRate⟩ := outgoing_uniform_ball_rate hL hb hG
    let U (n : ℕ) := unitaryOp (S.displacement (g n)).symm * rareReturnOutgoingActual w d L b γ n -
      x.F.free (duration d)
    apply pulse_norm_on_caps U hL hK
    filter_upwards [hRate,hBall] with n hn hn' j hj v hv
    exact (hn' j hj v hv).trans
      (mul_le_mul_of_nonneg_right (hn _ (one_le_pow₀ (by norm_num)) hj) (norm_nonneg _))
  · refine cappedOrders_of_dyads _ hL ?_ hBand
    intro m hm
    obtain ⟨B,hB,hPrice⟩ := hBand (2*m) (by positivity)
    exact rareReturn_outgoing_low_of_normalized w d L b γ S g hL hb hm.le
      (rareReturn_outgoing_restored_graphs d S hF g hg hWeights) hG hB hBall hPrice

end QG.Scalar.Dynamics.Radiation
