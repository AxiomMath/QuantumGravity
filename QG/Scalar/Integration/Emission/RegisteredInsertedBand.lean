import QG.Scalar.Integration.Emission.RegisteredInsertedLegs

/-! The ordinary energy of each placed polygon generator, including its
entire unused residual, lies in one common dyadic band. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical Canonical.PolygonView
open QG.Scalar.Binding.HardLarge (insert_energy chart_energy_le high_energy eventually_energy_envelope)
open QG.Scalar.Binding.PressureFillingPriceChart (price_kappa_pos)

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {b : Radius}

/-- One constant for every permitted mass of the same opening.
The level bound enters only through the initial mesh mass. -/
theorem eventually_residual_band (p : Body.Calibration b) :
    ∃ K ≥ (12 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ {c : Constants} {s : IdleLaw.Setting} {initial : ℕ} {e τ C : ℝ}
        {n : ℕ} {k : Shell n} {σ : Spins n},
        s.1 = j → 0 ≤ spacing s → mass s initial ≤ 5 * r j →
        C ≤ r j ^ (1/10:ℝ) → τ ≤ 1/2048 → EmissionRest.Allowed c p s initial e τ C k σ →
        Body.energy c k ∈ Icc (r j / 10) (K * r j ^ (5/3:ℝ)) := by
  let U := (1 + (1 : ℝ)) * (Body.kappa p true)^(-8/3:ℝ)
  let K := max 12 (U * (5 : ℝ)^(5/3:ℝ))
  have hK : 12 ≤ K := le_max_left _ _
  have hU : 0 < U := mul_pos (by norm_num) (Real.rpow_pos_of_pos (price_kappa_pos p true) _)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((eventually_high_legs p (show (0:ℝ) < 1 by norm_num)).and
      (eventually_energy_envelope p (show (0:ℝ) < 1 by norm_num) 14 14))
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hr.eventually_ge_atTop 1,
    hr.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).eventually_ge_atTop M)]
    with j hR hm
  intro c s initial e τ C n k σ hs hspace hmass hC hτ h
  subst j
  have hr₀ := zero_le_one.trans hR
  rcases h with hlow | ⟨i, hi, hfloor, hhigh⟩
  · have hpow : r s.1 ≤ r s.1 ^ (5/3:ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hR (show (1:ℝ) ≤ 5/3 by norm_num)
    refine ⟨by linarith only [hlow.2.1.1], hlow.2.1.2.trans ?_⟩
    exact mul_le_mul (by linarith) hpow hr₀ (by linarith)
  · obtain ⟨hleg, henv⟩ := hM _ (hm.trans hfloor.le)
    have hlow := (hleg hfloor hC hτ hhigh).1
    have hbound : Body.energy c k ≤ U * mass s i ^ (5/3:ℝ) := by
      have hu := high_energy hfloor (K := 1) zero_le_one (by simpa using hC) hτ hhigh
      norm_num at hu
      exact hu.trans henv
    have hm₀ : 0 ≤ mass s i := mul_nonneg (Nat.cast_nonneg _) hspace
    have hm₁ : mass s i ≤ mass s initial :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hspace
    refine ⟨by linarith only [hlow, hR], ?_⟩
    calc
      _ ≤ U * (5 * r s.1) ^ (5/3:ℝ) :=
        hbound.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hm₀ (hm₁.trans hmass) (by norm_num)) hU.le)
      _ ≤ K * r s.1 ^ (5/3:ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) hr₀, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr₀ _)

/-- Both chart branches, all spin choices and the full low/high
residual alternatives are tested on the actual inserted tuple. -/
theorem eventually_inserted_band (p : Body.Calibration b) :
    ∃ K ≥ (17 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ {c : Constants} {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
        {A : Chart s μ shape} {odd : Bool} {a : Row} {n : ℕ} {k : Shell n} {σ : Spins n}
        {initial : ℕ} {e τ C : ℝ}, s.1 = j → s.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) →
        mass s initial ≤ 2 * s.2.1 → a ∈ A.domain odd → C ≤ r j ^ (1/10:ℝ) →
        τ ≤ 1/2048 → EmissionRest.Allowed c p s initial e τ C k σ →
        Body.energy c (insertMomenta c odd (A.momenta a) k) ∈
          Icc (r j / 10) (K * r j ^ (5/3:ℝ)) := by
  obtain ⟨K, hK, hband⟩ := eventually_residual_band p
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨5 + K, by linarith, ?_⟩
  filter_upwards [hband, hr.eventually_ge_atTop 9] with j hj hR
  intro c s μ shape A odd a n k σ initial e τ C hs hmass hentry ha hC hτ h
  subst j
  have hpos : 0 < s.2.1 := by linarith only [hR, hmass.1]
  have hspace : 0 ≤ spacing s := by unfold spacing length₂; positivity
  have hb := hj rfl hspace (by linarith only [hmass.2, hentry, hR]) hC hτ h
  have hres : 0 ≤ reserve s := div_nonneg hpos.le (Real.sqrt_nonneg _)
  have he : 0 ≤ a.energy := (div_nonneg hres (by norm_num : (0:ℝ) ≤ 2)).trans (A.regular odd a ha).2.1.1
  have he' := chart_energy_le ha hR hmass
  have hpow : r s.1 ≤ r s.1 ^ (5/3:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ r s.1 by linarith) (show (1:ℝ) ≤ 5/3 by norm_num)
  rw [insert_energy ha]
  exact ⟨hb.1.trans (le_add_of_nonneg_left he),
    by linarith only [he', hpow, hb.2]⟩

end QG.Scalar.Integration.RegisteredEmission
