import QG.Scalar.Dynamics.Einstein.Transport.VanishingGraph
import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeDyadic

/-! Oscillator and charge readings at vanishing physical endpoints. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Recognition QG.Spectral Fields Radiation

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ} {u : ℕ → H.E}

/-- A uniform first-order power estimate preserves the vanishing graph. -/
theorem VanishingGraph.map {U : Unitary H H} (h : VanishingGraph E L u)
    (hL : Tendsto L atTop atTop) (hU : QG.Scalar.Integration.PowerOrderOn E U Set.univ 1 1) :
    VanishingGraph E L (fun n => U (u n)) := by
  obtain ⟨C, hC, hOrder⟩ := hU
  have hC' : 0 < C + 1 := by positivity
  intro ε hε
  filter_upwards [h (ε / (C + 1)) (div_pos hε hC'), hL.eventually_ge_atTop (0 : ℝ)]
    with n hn hLn
  obtain ⟨w, hw, hwN⟩ := hn
  obtain ⟨z, hz, hzN⟩ := hOrder (u n) (Set.mem_univ _) w hw
  refine ⟨z, hz, ?_⟩
  calc
    ‖z‖ ≤ C * (L n * (ε / (C + 1))) :=
      hzN.trans (mul_le_mul_of_nonneg_left hwN hC)
    _ ≤ (C + 1) * (L n * (ε / (C + 1))) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = L n * ε := by
      rw [mul_left_comm, ← mul_div_assoc (C + 1) ε (C + 1), mul_div_cancel_left₀ _ hC'.ne']

private theorem VanishingGraph.energy (h : VanishingGraph E L u)
    (hu : ∀ n, ‖u n‖ = 1) (hL : Tendsto L atTop atTop) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ w, Graph E.operator (u n) w ∧ ‖w‖ ≤ L n * ε := by
  intro ε hε
  have hHalf := half_pos hε
  filter_upwards [h (ε / 2) hHalf, hL.eventually_ge_atTop (1 / (ε / 2))]
    with n hn hScale
  obtain ⟨w, hw, hwN⟩ := hn
  refine ⟨w - u n, (powerOne E _ _).mp (by rwa [sub_add_cancel]), ?_⟩
  have hOne : 1 ≤ L n * (ε / 2) := (div_le_iff₀ hHalf).mp hScale
  calc
    ‖w - u n‖ ≤ ‖w‖ + 1 := by simpa only [hu n] using norm_sub_le w (u n)
    _ ≤ L n * (ε / 2) + L n * (ε / 2) := add_le_add hwN hOne
    _ = L n * ε := by ring

/-- A vanishing first energy graph controls oscillator RMS at a vanishing centre. -/
theorem VanishingGraph.oscillator (h : VanishingGraph E L u) (hu : ∀ n, ‖u n‖ = 1)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hL : Tendsto L atTop atTop) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, rms E (u n) (L n * a n) (L n * ε) := by
  intro ε hε
  have hHalf := half_pos hε
  filter_upwards [h.energy hu hL (ε / 2) hHalf, hL.eventually_gt_atTop (0 : ℝ),
    ha.norm.eventually_lt_const (by simpa only [norm_zero] using hHalf)]
    with n hn hPos hSmall
  obtain ⟨w, hw, hwN⟩ := hn
  refine ⟨w, hw, ?_⟩
  calc
    ‖w - (L n * a n) • u n‖ ≤ ‖w‖ + ‖(L n * a n) • u n‖ := norm_sub_le _ _
    _ = ‖w‖ + L n * ‖a n‖ := by rw [norm_smul, norm_mul, Real.norm_of_nonneg hPos.le, hu n, mul_one]
    _ < L n * (ε / 2) + L n * (ε / 2) :=
      add_lt_add_of_le_of_lt hwN (mul_lt_mul_of_pos_left hSmall hPos)
    _ = L n * ε := by ring

/-- The same vanishing bound transfers through the energy map to all four physical charges. -/
theorem VanishingGraph.charges {c : Constants} {x : Realized c} {u : ℕ → x.H.E}
    (h : VanishingGraph x.F.energy L (fun n => x.energyMap (u n))) (hu : ∀ n, ‖u n‖ = 1)
    {a : ℕ → Four} (ha : Tendsto a atTop (𝓝 0)) (hL : Tendsto L atTop atTop) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, chargeRms x (u n) (L n • a n) (L n * ε) := by
  have hPhysical : VanishingGraph x.D.energy L u := by
    intro ε hε
    exact (h ε hε).mono fun n hn =>
      (transportBound (sharpReturn_energy_transport x) 1 (u n) (L n * ε)).mpr hn
  intro ε hε
  have hHalf := half_pos hε
  filter_upwards [hPhysical.energy hu hL (ε / 2) hHalf, hL.eventually_gt_atTop (0 : ℝ),
    ha.norm.eventually_lt_const (by simpa only [norm_zero] using hHalf)]
    with n hn hPos hSmall
  obtain ⟨w, hw, hwN⟩ := hn
  apply (CenteredChargeBound.of_energy hw).rms
  calc
    ‖w‖ + ‖L n • a n‖ * ‖u n‖ = ‖w‖ + L n * ‖a n‖ := by
      rw [norm_smul, Real.norm_of_nonneg hPos.le, hu n, mul_one]
    _ < L n * (ε / 2) + L n * (ε / 2) :=
      add_lt_add_of_le_of_lt hwN (mul_lt_mul_of_pos_left hSmall hPos)
    _ = L n * ε := by ring

end QG.Scalar.Dynamics.Einstein
