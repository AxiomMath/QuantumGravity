import QG.Scalar.Integration.Emission.RegisteredInsertedHighGuard
import QG.Scalar.Integration.Emission.RegisteredInsertedLarge
import QG.Scalar.Integration.Placement.RegisteredPrincipalVacancies

/-! `sp:V:placement`, the two residual branches. On the low branch the carrier alone
exceeds the rounded moment allowed by the sharp cut. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical Canonical.PolygonView
open QG.Scalar.Binding.HardLarge (insert_energy chart_energy_le frequency_nonneg)
open private count_lower_bound from QG.Scalar.Integration.Placement.RegisteredPrincipalVacancies
open private eventually_reserve_dominates from QG.Scalar.Integration.Emission.RegisteredInsertedLarge

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {c : Constants} {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
    {A : Chart s μ shape} {odd : Bool} {a : Row} {n : ℕ}

private theorem carrier_cost (ha : a ∈ A.domain odd) (c : Constants) (k : Shell n) :
    (64/65 : ℝ)^16 * a.energy ≤ Guard.B c (insertMomenta c odd (A.momenta a) k) + 17 := by
  let y : Shell (16 + scalarCount odd) := Fin.addCases
    (fun i => c.length⁻¹ • (A.momenta a).1 i) (fun _ => c.length⁻¹ • (A.momenta a).2)
  have he := insert_energy ha c k
  change (∑ i, frequency c (Fin.addCases y k i)) = a.energy + Body.energy c k at he
  rw [Fin.sum_univ_add] at he
  simp only [Fin.addCases_left, Fin.addCases_right] at he
  have hy : Body.energy c y = a.energy := add_right_cancel he
  have hB : Guard.B c (insertMomenta c odd (A.momenta a) k) = Guard.B c y + Guard.B c k := by
    change Guard.B c (Fin.addCases y k) = _
    unfold Guard.B sumEnergy
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
  have hn : ((16 + scalarCount odd : ℕ) : ℝ) ≤ 17 := by
    exact_mod_cast (show 16 + scalarCount odd ≤ 17 by cases odd <;> decide)
  have hnonneg : 0 ≤ Guard.B c k := by
    unfold Guard.B sumEnergy
    exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _)
      (add_nonneg zero_le_one (Fields.rounded_nonneg (frequency_nonneg c (k i))))
  rw [← hy, hB]
  exact (Fields.guardA_bounds c y).1.trans (by linarith only [count_lower_bound (c := c) y, hn, hnonneg])

/-- Rejection is uniform over the schedule, both cut parameters, all
permitted initial masses and the entire residual, including its spins. -/
theorem eventually_inserted_guard {b : Radius} (p : Body.Calibration b) :
    ∀ᶠ j : ℕ in atTop,
      ∀ {c : Constants} {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
        {A : Chart s μ shape} {odd : Bool} {a : Row} {n : ℕ} {k : Shell n} {σ : Spins n}
        {initial : ℕ} {e τ C : ℝ}, s.1 = j → s.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) →
        a ∈ A.domain odd → C ≤ r j ^ (1/10 : ℝ) → τ ≤ 1/2048 →
        EmissionRest.Allowed c p s initial e τ C k σ →
        ∀ (z : Schedule) (base J : ℝ),
          ¬ Guard.sharp c z base J (insertMomenta c odd (A.momenta a) k) := by
  let ρ := (64/65 : ℝ)^16
  let α := (11 : ℝ)^(3/4 : ℝ)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hα : 0 < α := by unfold α; positivity
  have margin := eventually_reserve_dominates (C := (α + 17)/ρ) (by positivity)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M, high⟩ := eventually_atTop.mp (eventually_inserted_high_guard p)
  filter_upwards [margin, hr.eventually_ge_atTop 9,
    hr.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).eventually_ge_atTop M)]
    with j hmargin hR hm
  intro c s μ shape A odd a n k σ initial e τ C hs hmass ha hC hτ h
  subst j
  have hcarrier := chart_energy_le ha hR hmass
  let w := insertMomenta c odd (A.momenta a) k
  have henergy : Body.energy c w ≤ Body.energy c k + 5 * r s.1 := by
    unfold w
    rw [insert_energy ha]
    linarith only [hcarrier]
  rcases h with low | ⟨i, _, hi, hhigh⟩
  · intro z base J guard
    have hA : Guard.A c w ≤ 11 * r s.1 :=
      (Fields.guardA_bounds c w).2.1.trans (by
        change Body.energy c w ≤ _
        linarith only [henergy, low.2.1.2])
    have hA₀ : 0 ≤ Guard.A c w :=
      (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => frequency_nonneg c (w i))).trans (Fields.guardA_bounds c w).1
    have hr₁ : 1 ≤ r s.1 := by linarith only [hR]
    have hB : 1 + Guard.B c w ≤ α * r s.1^(11/12 : ℝ) := calc
      _ ≤ Guard.A c w^(3/4 : ℝ) := guard.2.1
      _ ≤ (11 * r s.1)^(3/4 : ℝ) := Real.rpow_le_rpow hA₀ hA (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 11) (zero_le_one.trans hr₁)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)) hα.le
    have hl := (hmargin s rfl hmass).trans_le (A.regular odd a ha).2.1.1
    rw [div_mul_eq_mul_div, div_lt_iff₀' hρ, add_mul] at hl
    have hsize : 1 ≤ r s.1^(11/12 : ℝ) := Real.one_le_rpow hr₁ (by norm_num)
    have hprice : ρ * a.energy ≤ Guard.B c w + 17 := carrier_cost ha c k
    apply (hl.trans_le hprice).not_ge
    exact add_le_add ((le_add_of_nonneg_left zero_le_one).trans hB)
      (le_mul_of_one_le_right (by norm_num) hsize)
  · exact high _ (hm.trans hi.le) odd (A.momenta a) hi hC hτ hhigh henergy

end QG.Scalar.Integration.RegisteredEmission
