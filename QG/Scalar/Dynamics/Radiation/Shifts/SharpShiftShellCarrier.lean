import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellCarrierTests
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftExclusionGuard

/-! Pointwise exclusions for the two propagated shells. -/

noncomputable section

open Filter Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement QG.Canonical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1500000

open private fitted_energy_eq_body fitted_legEnergy_eq_frequency from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFitted
open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding

/-- The filling band with its widened edges and full-energy interval. -/
def ShiftFillingShell (c : Constants) (C d ρ θ : ℝ) {n : ℕ} (k : Shell n) : Prop :=
  Body.energy c k ∈ Icc (d^(1-ρ)/C) (C*d^(1+ρ)) ∧
    (responseBandSums c (Icc (d^(-(247/1000 : ℝ))/C) (C*d^(-(143/1000 : ℝ)))) k).1 ≤ d^(1-θ)

private theorem shell_filling_not_reserve (c : Constants) {n : ℕ} (k : Shell n)
    (hE : 0 < Body.energy c k) (hLeg : ∀ i, frequency c (k i) ≤ Body.energy c k/16)
    (u : ℝ) : ¬CellRegion.reserve c u k := by
  let E := Body.energy c k
  let tiny := Finset.univ.filter (fun i : Fin n => frequency c (k i) < u^(-4 : ℤ))
  intro h
  simp only [CellRegion.reserve, fitted_energy_eq_body, fitted_legEnergy_eq_frequency] at h
  change n = 4 ∨ ∃ m : ℕ, n = m+4 ∧ u^8 < (m : ℝ) ∧ tiny.card = m ∧
    (∑ i ∈ tiny, frequency c (k i)) < E/100 ∧
    ∀ i ∉ tiny, frequency c (k i) ∈ Ioo (E/8) (3*E/8) at h
  rcases h with hFour | ⟨_, _, _, _, hTiny, hOther⟩
  · have hSum : E ≤ ∑ _i : Fin n, E/16 := Finset.sum_le_sum fun i _ => hLeg i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hFour, nsmul_eq_mul,
      Nat.cast_ofNat] at hSum
    linarith
  · have ht : tiny = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      by_contra hi
      linarith only [(hOther i hi).1, hLeg i, hE]
    rw [ht] at hTiny
    change E < E/100 at hTiny
    linarith

private theorem shell_hard_not_reserve (c : Constants) {n : ℕ} (k : Shell n)
    (hE : 0 < Body.energy c k) (I : Finset (Fin n)) (hCount : 5 ≤ I.card)
    (hLeg : ∀ i ∈ I, Body.energy c k/20 < frequency c (k i))
    (u : ℝ) : ¬CellRegion.reserve c u k := by
  let E := Body.energy c k
  let tiny := Finset.univ.filter (fun i : Fin n => frequency c (k i) < u^(-4 : ℤ))
  intro h
  simp only [CellRegion.reserve, fitted_energy_eq_body, fitted_legEnergy_eq_frequency] at h
  change n = 4 ∨ ∃ m : ℕ, n = m+4 ∧ u^8 < (m : ℝ) ∧ tiny.card = m ∧
    (∑ i ∈ tiny, frequency c (k i)) < E/100 ∧
    ∀ i ∉ tiny, frequency c (k i) ∈ Ioo (E/8) (3*E/8) at h
  rcases h with hFour | ⟨m, hn, _, hm, hTiny, _⟩
  · have hi := Finset.card_le_univ I
    rw [Fintype.card_fin] at hi
    omega
  · have hSub : I ⊆ tinyᶜ := by
      intro i hi
      rw [Finset.mem_compl]
      intro ht
      have hOne := Finset.single_le_sum (s := tiny) (f := fun j => frequency c (k j))
        (fun j _ => frequency_nonneg c (k j)) ht
      linarith only [hTiny, hLeg i hi, hOne, hE]
    have hi := Finset.card_le_card hSub
    rw [Finset.card_compl, Fintype.card_fin] at hi
    omega

/-- Both propagated shells exclude the occupied carrier, the radial window,
the fitted active set, and every reserve. The cutoff is independent of the
sector, momenta, spins and reserve parameter. -/
theorem shifted_shell_carrier_exclusions (c : Constants) (W : RadialDelay.Windows)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r) (F : CellRegion.Profiles) {a : ℝ} (ha : 0 < a)
    (start : ℝ) (m : ℕ) {C C₀ ρ θ : ℝ} (hC : 1 ≤ C) (hC₀ : 1 ≤ C₀) (hρ : 0 ≤ ρ)
    (hρθ : ρ < θ/10) (hθ : 0 < θ) (hθ' : θ < 1/10000) :
    ∀ᶠ d : ℝ in atTop, ∀ {n : ℕ} (k : Shell n) (σ : Spins n),
      ShiftFillingShell c C d ρ θ k ∨ ShiftHardShell c C C₀ d θ k σ →
      ¬CellRegion.carrier c W start k ∧ k ∉ RadialDelay.windowSet c W n ∧
        k ∉ CellRegion.activeSet c W F a start m n ∧ ∀ u : ℝ, ¬CellRegion.reserve c u k := by
  have hCpos := zero_lt_one.trans_le hC
  have hC₀pos := zero_lt_one.trans_le hC₀
  have hρ₁ : ρ < 1 := by linarith
  have hSubpower : subpower atTop id (fun _ : ℝ => (0 : ℝ)) 0 := by
    intro ε hε
    simpa only [id_eq, zero_add, abs_zero] using (tendsto_rpow_atTop hε).eventually_ge_atTop (0 : ℝ)
  obtain ⟨E₀, hTests⟩ := eventually_atTop.mp (shell_carrier_tests c W hStage F ha start m)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (40*C₀),
    (tendsto_rpow_atTop (sub_pos.mpr hρ₁)).eventually_ge_atTop (C*max 1 E₀),
    shell_impulse_eventual_rpow_le (A := 1) (B := 1/(100*C))
      (show 1-θ < 1-ρ by linarith) (by positivity),
    shell_impulse_eventual_rpow_le (A := (C^(-(1/2) : ℝ))⁻¹) (B := 1/(2*C))
      (show (1-ρ)*(-(1/2) : ℝ) < -(247/1000 : ℝ) by linarith) (by positivity),
    (tendsto_rpow_atTop (half_pos hθ)).eventually_ge_atTop 4,
    shifted_filling_guard_exclusions c hC hρ hρθ hθ hθ' zero_lt_one hSubpower,
    shifted_hard_guard_exclusions c hC hC₀pos hρθ hθ hθ'] with
    d hd hThreshold hFloor hGap hBand hGrow hFilling hHard
  intro n k σ hShell
  let E := Body.energy c k
  have hdpos := zero_lt_one.trans_le hd
  have hMin : max 1 E₀ ≤ d^(1-ρ)/C := (le_div_iff₀ hCpos).mpr (by simpa only [mul_comm] using hFloor)
  have hMax : d^(1-ρ)/C ≤ d/C := by
    apply div_le_div_of_nonneg_right _ hCpos.le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd (show 1-ρ ≤ 1 by linarith)
  have hElower : d^(1-ρ)/C ≤ E := hShell.elim (fun h => h.1.1) (fun h => hMax.trans (shell_hard_total hd hθ.le h).1)
  have hEone := (le_max_left 1 E₀).trans (hMin.trans hElower)
  have hEpos := zero_lt_one.trans_le hEone
  have hRate : d^(1-θ) ≤ E/100 := calc
    _ ≤ d^(1-ρ)/(100*C) := by simpa only [one_mul, one_div, div_eq_mul_inv, mul_comm] using hGap
    _ = (d^(1-ρ)/C)/100 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hElower (by norm_num)
  have hCcap : d^(1-θ) ≤ C*d^(1-θ) := le_mul_of_one_le_left (by positivity) hC
  have hBounds : shellCarrierLow c (E^(-(1/2) : ℝ)) k ≤ d^(1-θ) ∧
      ∀ u : ℝ, ¬CellRegion.reserve c u k := by
    rcases hShell with hf | hh
    · have hBelow : E^(-(1/2) : ℝ) < d^(-(247/1000 : ℝ))/C := calc
        _ ≤ (d^(1-ρ)/C)^(-(1/2) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hElower (by norm_num)
        _ = (C^(-(1/2) : ℝ))⁻¹*d^((1-ρ)*(-(1/2) : ℝ)) := by
          rw [Real.div_rpow (by positivity) hCpos.le, ← Real.rpow_mul hdpos.le, div_eq_mul_inv, mul_comm]
        _ ≤ (1/(2*C))*d^(-(247/1000 : ℝ)) := hBand
        _ < (1/C)*d^(-(247/1000 : ℝ)) := by
          have hPow : 0 < d^(-(247/1000 : ℝ)) := by positivity
          have hc : (1 : ℝ)/(2*C) < 1/C :=
            (div_lt_div_iff₀ (by positivity) hCpos).mpr (by linarith)
          exact mul_lt_mul_of_pos_right hc hPow
        _ = _ := by ring
      have hLeg := (hFilling k Subset.rfl hf.1.1 hf.1.2 (hf.2.trans hCcap)).2.2.2
      refine ⟨(shell_carrier_low_le_outside c k (fun _ he => hBelow.trans_le he.1)).trans hf.2, ?_⟩
      apply shell_filling_not_reserve c k hEpos
      intro i
      have hMul := mul_le_mul_of_nonneg_right hGrow (frequency_nonneg c (k i))
      linarith only [hMul, hLeg i]
    · have hT : 1 ≤ impulseHardThreshold C₀ d :=
        (le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hThreshold)
      have hBelow : E^(-(1/2) : ℝ) ≤ impulseHardThreshold C₀ d :=
        (Real.rpow_le_one_of_one_le_of_nonpos hEone (by norm_num)).trans hT
      have hg := hHard k σ hElower (hh.2.2.trans hCcap) hh.1
      have hCount : 5 ≤ (impulseHardLegs c (impulseHardThreshold C₀ d) k).card := by
        rcases hg.2.2.2.2.1 with h | h <;> omega
      exact ⟨(shell_carrier_low_le_outside c k (fun _ he => hBelow.trans_lt he)).trans hh.2.2,
        shell_hard_not_reserve c k hEpos _ hCount (fun i hi => (hg.2.2.2.2.2.1 i).mp hi)⟩
  obtain ⟨hc, hw, hActive⟩ := hTests E ((le_max_right 1 E₀).trans (hMin.trans hElower)) k rfl
    (hBounds.1.trans hRate)
  exact ⟨hc, hw, hActive, hBounds.2⟩

end QG.Scalar.Dynamics.Radiation
