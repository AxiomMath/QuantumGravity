import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredTail
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator

/-! The continuous ordinary energy defect of the reached pre-radial column. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical QG.Spectral

open private closing_clock_free_graph_orbit closing_clock_free_continuous
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants} {x : Realized c} {factors : Factors x}

set_option maxHeartbeats 650000 in
/-- Every fixed ordinary energy graph on the reached pre-radial column
is uniformly bounded in the bounded-count window, for all signed dates. -/
theorem rareReturn_outgoing_pre_radial_moments (hFactors : FactorBounds factors)
    (A : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {f : Amp} (hf : Annular f)
    {B η d p : ℝ} (hB : 0 ≤ B) (hη : η < 1/2) (hp : 0 ≤ p) :
    ∃ K ≥ (0 : ℝ), ∀ {L R b : ℝ}, 1 ≤ L → 1 ≤ R → R ≤ L^(1/100 : ℝ) → L*b^2 ≤ B →
      ∀ (s : ℝ) {w : x.H.E}, x.F.energy.P (Iic (R*L^η)) w = w →
      let E := x.F.energy
      let V := (((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
        factors.binding).trans factors.placement).trans factors.regular)
      let u := rareReturnOutgoingFirstKickFrame A S f L b w
      E.graphBound p (V (E.P (Ioi d) (x.F.free s u))) (K * ‖w‖) := by
  let E := x.F.energy
  have hE : E.nonnegative := (QG.Boson.freeOrbit x.F c.quantum).positive
  obtain ⟨q, C, _, hC, hApply⟩ := rareReturn_outgoing_pre_radial_graphControl hFactors p hp
  obtain ⟨m, hm⟩ := exists_nat_ge q
  obtain ⟨D, hD, hMom⟩ := rareReturn_outgoing_capped_frame_moments A S hF hf hB hη m
  refine ⟨C*D, mul_nonneg hC.le hD, ?_⟩
  intro L R b hL hR hRup hb s w hw _ V u
  obtain ⟨z, hz, hzN⟩ := hMom hL hR hRup hb hw
  obtain ⟨zq, hzq, hzqN⟩ := powerMono hE hm hz
  have hFree := response_free_energyGraph q s hzq
  have hpQ := projectionGraph (s := Ioi d) measurableSet_Ioi (powerMeas q) hFree.1
  obtain ⟨r, hr, hrN⟩ := closing_apply_graphControl hApply hpQ
  refine ⟨r, hr, hrN.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((response_projection_contract E measurableSet_Ioi _).trans
    (hFree.2.le.trans (hzqN.trans hzN))) hC.le

set_option maxHeartbeats 850000 in
/-- The actual pre-radial word has a continuous ordinary energy defect
along the signed first-kick orbit in a bounded-count window. The
Hilbert estimate is uniform over the signed date and incident window. -/
theorem rareReturn_outgoing_pre_radial_signed_graph (hFactors : FactorBounds factors)
    (A : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {f : Amp} (hf : Annular f)
    {B η d : ℝ} (hB : 0 ≤ B) (hη : η < 1/2) :
    ∃ K ≥ (0 : ℝ), ∀ {L R b : ℝ}, 1 ≤ L → 1 ≤ R → R ≤ L^(1/100 : ℝ) → L*b^2 ≤ B →
      ∀ {w : x.H.E}, x.F.energy.P (Iic (R*L^η)) w = w →
      let E := x.F.energy
      let Q := E.P (Ioi d)
      let V := (((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
        factors.binding).trans factors.placement).trans factors.regular)
      let u := rareReturnOutgoingFirstKickFrame A S f L b w
      ∃ y, Graph E.operator u y ∧ ∃ e : ℝ → x.H.E, Continuous e ∧
        ∀ s : ℝ, Graph E.operator (V (Q (x.F.free s u))) (V (Q (x.F.free s y)) + e s) ∧
          ‖e s‖ ≤ K * ‖w‖ := by
  let E := x.F.energy
  let Q := E.P (Ioi d)
  let V := (((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
    factors.binding).trans factors.placement).trans factors.regular)
  have hE : E.nonnegative := (QG.Boson.freeOrbit x.F c.quantum).positive
  have hV : GraphControl E V := rareReturn_outgoing_pre_radial_graphControl hFactors
  obtain ⟨k, hOrbit⟩ := closing_clock_free_graph_orbit V hV
  obtain ⟨q, C, _, hC, hApply⟩ := hV 1 zero_le_one
  obtain ⟨i, hi⟩ := exists_nat_ge q
  let m := max 1 (max k i)
  have hOne : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_left 1 (max k i))
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast ((le_max_left k i).trans (le_max_right 1 (max k i)))
  have hqm : q ≤ m := hi.trans (by exact_mod_cast ((le_max_right k i).trans (le_max_right 1 (max k i))))
  obtain ⟨D, hD, hMom⟩ := rareReturn_outgoing_capped_frame_moments A S hF hf hB hη m
  refine ⟨(C+3)*D, by positivity, ?_⟩
  intro L R b hL hR hRup hb w hw _ _ _ u
  obtain ⟨z, hz, hzN⟩ := hMom hL hR hRup hb hw
  obtain ⟨y₁, hy₁, hy₁N⟩ := powerMono hE hOne hz
  let y := y₁ - u
  have hy : Graph E.operator u y := (powerOne E _ _).mp (by
    simpa only [y, sub_add_cancel] using hy₁)
  obtain ⟨y₀, hy₀, hy₀N⟩ := powerMono hE (hOne.trans' zero_le_one) hz
  rw [powerZero] at hy₀
  have huBound : ‖u‖ ≤ D*‖w‖ := by
    dsimp only [u]
    rw [hy₀]
    exact hy₀N.trans hzN
  have hyBound : ‖y‖ ≤ 2*(D*‖w‖) := by
    calc
      _ ≤ ‖y₁‖ + ‖u‖ := norm_sub_le _ _
      _ ≤ _ := by linarith only [hy₁N.trans hzN, huBound]
  obtain ⟨zk, hzk, _⟩ := powerMono hE hkm hz
  obtain ⟨Y, hY, hYG⟩ := hOrbit 1 (projectionGraph measurableSet_Ioi (powerMeas k) hzk)
  have hCommute (s : ℝ) : Q (x.F.free s u) = x.F.free s (Q u) := by
    change E.P (Ioi d) (E.bounded (forward c.hbar s) u) =
      E.bounded (forward c.hbar s) (E.P (Ioi d) u)
    rw [← boundedInd E measurableSet_Ioi, boundedMul E (indBB measurableSet_Ioi) (forwardBB c.hbar s),
      mul_comm (ind (Ioi d)), boundedMul E (forwardBB c.hbar s) (indBB measurableSet_Ioi)]
  have hYG' (s : ℝ) : Graph E.operator (V (Q (x.F.free s u))) (Y s) := by
    rw [hCommute]
    simpa only [one_mul] using hYG s
  let e (s : ℝ) := Y s - V (Q (x.F.free s y))
  have he : Continuous e := hY.sub (V.continuous.comp (Q.continuous.comp (closing_clock_free_continuous y)))
  refine ⟨y, hy, e, he, fun s => ⟨?_, ?_⟩⟩
  · rw [show V (Q (x.F.free s y)) + e s = Y s by dsimp only [e]; abel]
    exact hYG' s
  · obtain ⟨zq, hzq, hzqN⟩ := powerMono hE hqm hz
    have hFree := response_free_energyGraph q s hzq
    have hpQ := projectionGraph (s := Ioi d) measurableSet_Ioi (powerMeas q) hFree.1
    obtain ⟨r, hr, hrN⟩ := closing_apply_graphControl hApply hpQ
    have hYEq : r = Y s + V (Q (x.F.free s u)) :=
      graphUnique hr ((powerOne E _ _).mpr (hYG' s))
    have hrBound : ‖r‖ ≤ C*(D*‖w‖) := by
      apply hrN.trans (mul_le_mul_of_nonneg_left _ hC.le)
      exact (response_projection_contract E measurableSet_Ioi _).trans
        (hFree.2.le.trans (hzqN.trans hzN))
    have hU (v : x.H.E) : ‖V (Q (x.F.free s v))‖ ≤ ‖v‖ := by
      rw [V.norm_map]
      exact (response_projection_contract E measurableSet_Ioi _).trans_eq
        (QG.Scalar.Scattering.free_norm s v)
    have hYBound : ‖Y s‖ ≤ C*(D*‖w‖) + D*‖w‖ := by
      rw [show Y s = r - V (Q (x.F.free s u)) by rw [hYEq, add_sub_cancel_right]]
      exact (norm_sub_le _ _).trans (add_le_add hrBound ((hU u).trans huBound))
    calc
      _ ≤ ‖Y s‖ + ‖V (Q (x.F.free s y))‖ := norm_sub_le _ _
      _ ≤ (C*(D*‖w‖) + D*‖w‖) + 2*(D*‖w‖) :=
        add_le_add hYBound ((hU y).trans hyBound)
      _ = (C+3)*D*‖w‖ := by ring


end QG.Scalar.Fields
