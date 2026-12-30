import QG.Scalar.Fields.Newton.Readings.NewtonJetLine
import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence

/-! The first-order Stone insertion on the original broad incident column. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Boson.Removal QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "CoreJ[" c "]" => movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1)
set_option quotPrecheck false in
local notation "Free[" c "]" => (completedSectors.fock (Constants.hbar c)).energy

/-- The ordinary generator on the uncut incident column has a free-energy
graph bound and agrees in norm to arbitrary inverse powers with the
first coefficient on the supplied joint-core cut. -/
theorem high_time_line {c : Constants} {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (hv : BroadInputs (base c) L R D v)
    {u : ℕ → CoreJ[c]}
    (hCut : ∀ k m : ℕ, ∀ᶠ n in atTop,
      (Free[c]).graphBound m (v n - (u n).val) ((L n^k)⁻¹ * D n))
    {f g : ℕ → Amp} {a : ℕ → Amp → ℝ} {B : ℕ → Module.End ℂ CoreJ[c]} {K : ℕ → ℝ}
    (hLine : ∀ᶠ n in atTop, NewtonJetLine completedSectors (f n) (a n) (g n) (B n) (K n))
    (hBound : ∀ i, ∀ᶠ n in atTop, normAmp (weightAmp (labelWeight i) (g n)) ≤ L n)
    (k m : ℕ) :
    ∀ᶠ n in atTop, ∃ p : completedHilbert.E,
      (∀ X : Spectrum completedHilbert,
        Stone X (fun r => completedSectors.displacement (r • g n)) →
        Graph X.operator (v n) p) ∧
      ‖p - (B n (u n)).val‖ ≤ (L n^k)⁻¹ * D n ∧
      (Free[c]).graphBound m p ((L n)^(m+4) * D n) := by
  let S := completedSectors
  let E := Free[c]
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  obtain ⟨C, hC, hOrder⟩ := ordinary_linear_energy_graph S c.quantum m
  obtain ⟨A, hA, hFirst⟩ := marked_ordinary_stone_graph_price S c.quantum
  filter_upwards [hLine, hBound 1, hBound (m+1), hv.1, hv.2 (m+1), hCut (k+2) 1,
    hL.eventually_ge_atTop 1, hL.eventually_ge_atTop A, hL.eventually_ge_atTop (2*C)]
    with n hn hLineOne hLineTop hRange hTop hSmall hLone hAL hCL
  have hLpos : 0 < L n := zero_lt_one.trans_le hLone
  have hD : 0 ≤ D n := (norm_nonneg _).trans hRange.2.2
  have hR : 0 ≤ R n := zero_le_one.trans hRange.1
  have hRL : R n ≤ L n := calc
    _ ≤ (L n)^(41/100 : ℝ) := hRange.2.1
    _ ≤ (L n)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLone (by norm_num)
    _ = _ := Real.rpow_one _
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hn.valid
  obtain ⟨T, U, _, _, hU, _, hT, hTU, _⟩ := hOrder hn.valid (hn.weighted (m+1)) hX
  change E.graphBound (m+1 : ℕ) (v n) (2 * D n * (R n)^(m+1)) at hTop
  obtain ⟨y, hy, hyN⟩ := hTop
  have hInput := (graphInverse_iff hE (m+1) _ _).mp hy
  rw [Nat.add_comm m 1, graphInverse_add hE] at hInput
  let p := T (graphInverse E m y)
  have hp : Graph X.operator (v n) p := by
    rw [hInput]
    exact hT _
  have hGraph : Graph (E.power m) p (U y) :=
    (graphInverse_iff hE m _ _).mpr (hTU y)
  obtain ⟨b, hb, hbN⟩ := hSmall
  have hbFirst : Graph (E.power 1) (v n - (u n).val) b := by
    simpa only [Nat.cast_one] using hb
  obtain ⟨q, hq, hqN⟩ := hFirst hn.valid (hn.weighted 1) hX hbFirst
  have hEq : p - (B n (u n)).val = q :=
    graphUnique (graphSub hp (hn.stone X hX (u n))) hq
  refine ⟨p, fun X' hX' => (hX'.2 _ _).mp ((hX.2 _ _).mpr hp), ?_, U y, hGraph, ?_⟩
  · rw [hEq]
    have hScale : A * normAmp (weightAmp (labelWeight 1) (g n)) ≤ (L n)^2 := by
      rw [pow_two]
      exact mul_le_mul hAL hLineOne (Real.sqrt_nonneg _) hLpos.le
    calc
      ‖q‖ ≤ (A * normAmp (weightAmp (labelWeight 1) (g n))) * ‖b‖ := hqN
      _ ≤ (L n)^2 * (((L n)^(k+2))⁻¹ * D n) :=
        mul_le_mul hScale hbN (norm_nonneg _) (sq_nonneg _)
      _ = ((L n)^k)⁻¹ * D n := by
        rw [pow_add]
        field_simp
  · have hUprice : ‖U‖ ≤ C * L n :=
      hU.trans (mul_le_mul_of_nonneg_left hLineTop hC.le)
    have hCprice : 2 * C ≤ (L n)^2 := hCL.trans (le_self_pow₀ hLone (by decide))
    calc
      ‖U y‖ ≤ ‖U‖ * ‖y‖ := U.le_opNorm y
      _ ≤ (C * L n) * (2 * D n * (R n)^(m+1)) :=
        mul_le_mul hUprice hyN (norm_nonneg _) (mul_nonneg hC.le hLpos.le)
      _ = (2*C) * L n * (R n)^(m+1) * D n := by ring
      _ ≤ (L n)^2 * L n * (L n)^(m+1) * D n := by gcongr
      _ = (L n)^(m+4) * D n := by
        rw [show m+4 = (2+1)+(m+1) by omega]
        simp only [pow_add, pow_one]

end QG.Scalar.Fields
