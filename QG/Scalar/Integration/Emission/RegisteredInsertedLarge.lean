import QG.Scalar.Integration.Emission.RegisteredInsertedBand
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonDyadColours

/-! A single inserted carrier leg exceeds the high-frequency threshold, uniformly over the
actual ordered chart and the full residual. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical Canonical.PolygonView
open QG.Scalar.Binding.HardLarge (insert_energy)
open QG.Scalar.Microscopic.PhysicalPolygonDyadColours (dyadScale)
open private reserve_comparison from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonDyadColours

set_option autoImplicit false
set_option maxHeartbeats 750000

private theorem eventually_reserve_dominates {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      s.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) →
      C * r j ^ (11/12 : ℝ) < reserve s / 2 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog := hr.eventually ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1/12 : ℝ))).bound
    (show 0 < (1 : ℝ) by norm_num))
  have hpow : Tendsto (fun j : ℕ => r j ^ (1/24 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/24 : ℝ))).comp hr
  have hcut := hpow.eventually (eventually_gt_atTop (12 * C))
  filter_upwards [hr.eventually_ge_atTop 9, hlog, hcut]
    with j hj hlog hpow s hs hmass
  subst j
  let R := r s.1
  have hR : 0 < R := by linarith
  have hrootpos : 0 < Real.sqrt (Real.log R) := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  have hroot : Real.sqrt (Real.log R) ≤ R ^ (1/24 : ℝ) := by
    have hlog' := (le_abs_self _).trans hlog
    change Real.log R ≤ 1 * ‖R ^ (1/12 : ℝ)‖ at hlog'
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hR.le _)] at hlog'
    rw [Real.sqrt_le_iff]
    refine ⟨Real.rpow_nonneg hR.le _, ?_⟩
    rw [pow_two, ← Real.rpow_add hR, show (1/24 : ℝ) + 1/24 = 1/12 by norm_num]
    exact hlog'
  change 12 * C < R ^ (1/24 : ℝ) at hpow
  have hscale : 12 * (C * R ^ (11/12 : ℝ)) * Real.sqrt (Real.log R) < R := by
    calc
      _ ≤ 12 * (C * R ^ (11/12 : ℝ)) * R ^ (1/24 : ℝ) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = 12 * C * (R ^ (11/12 : ℝ) * R ^ (1/24 : ℝ)) := by ring
      _ < R ^ (1/24 : ℝ) * (R ^ (11/12 : ℝ) * R ^ (1/24 : ℝ)) :=
        mul_lt_mul_of_pos_right hpow (by positivity)
      _ = R := by rw [← Real.rpow_add hR, ← Real.rpow_add hR]; norm_num
  have hreserve := (reserve_comparison s hj hmass).1
  change R / Real.sqrt (Real.log R) / 6 ≤ reserve s at hreserve
  have hs := (lt_div_iff₀ hrootpos).mpr hscale
  linarith only [hs, hreserve]

/-- The strictly larger leg can be found among the at most seventeen
inserted legs. The cutoff is common to both parities and all residues. -/
theorem eventually_inserted_large {b : Radius} (p : Body.Calibration b) :
    ∀ᶠ j : ℕ in atTop,
      ∀ {c : Constants} {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
        {A : Chart s μ shape} {odd : Bool} {a : Row} {n : ℕ} {k : Shell n} {σ : Spins n}
        {initial : ℕ} {e τ C : ℝ}, s.1 = j → s.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) →
        mass s initial ≤ 2 * s.2.1 → a ∈ A.domain odd → C ≤ r j ^ (1/10:ℝ) →
        τ ≤ 1/2048 → EmissionRest.Allowed c p s initial e τ C k σ →
        let w := insertMomenta c odd (A.momenta a) k
        ∃ i, Body.energy c w ^ (11/20 : ℝ) ≤ frequency c (w i) := by
  obtain ⟨K, hK, hband⟩ := eventually_inserted_band p
  have hK₀ : 0 ≤ K := by linarith
  have hdom := eventually_reserve_dominates (C := 17 * K ^ (11/20 : ℝ)) (by positivity)
  filter_upwards [hband, hdom] with j hband hdom
  intro c s μ shape A odd a n k σ initial e τ C hs hmass hentry ha hC hτ h
  let w := insertMomenta c odd (A.momenta a) k
  have hb := hband hs hmass hentry ha hC hτ h
  have hR : 0 < r j := by unfold r; positivity
  have hE : 0 ≤ Body.energy c w := (by positivity : 0 ≤ r j / 10).trans hb.1
  have hpower : Body.energy c w ^ (11/20 : ℝ) ≤ K ^ (11/20 : ℝ) * r j ^ (11/12 : ℝ) := by
    calc
      _ ≤ (K * r j ^ (5/3 : ℝ)) ^ (11/20 : ℝ) :=
        Real.rpow_le_rpow hE hb.2 (by norm_num)
      _ = _ := by rw [Real.mul_rpow hK₀ (Real.rpow_nonneg hR.le _),
        ← Real.rpow_mul hR.le, show (5/3 : ℝ) * (11/20) = 11/12 by norm_num]
  have hrow : 17 * Body.energy c w ^ (11/20 : ℝ) < a.energy := by
    calc
      _ ≤ 17 * (K ^ (11/20 : ℝ) * r j ^ (11/12 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpower (by norm_num)
      _ = (17 * K ^ (11/20 : ℝ)) * r j ^ (11/12 : ℝ) := by ring
      _ < reserve s / 2 := hdom s hs hmass
      _ ≤ a.energy := (A.regular odd a ha).2.1.1
  let y : Shell (16 + scalarCount odd) := Fin.addCases
    (fun i => c.length⁻¹ • (A.momenta a).1 i) (fun _ => c.length⁻¹ • (A.momenta a).2)
  have he := insert_energy ha c k
  change (∑ i, frequency c (Fin.addCases y k i)) = a.energy + Body.energy c k at he
  rw [Fin.sum_univ_add] at he
  simp only [Fin.addCases_left, Fin.addCases_right] at he
  have hsum : (∑ i, frequency c (y i)) = a.energy := add_right_cancel he
  change ∃ i, Body.energy c w ^ (11/20 : ℝ) ≤ frequency c (w i)
  by_contra! hn
  have hleg (i : Fin (16 + scalarCount odd)) : frequency c (y i) ≤ Body.energy c w ^ (11/20 : ℝ) := by
    have hi := hn (Fin.castAdd n i)
    change frequency c (Fin.addCases y k (Fin.castAdd n i)) < Body.energy c w ^ (11/20 : ℝ) at hi
    rw [Fin.addCases_left] at hi
    exact hi.le
  have hcard : (16 + scalarCount odd : ℕ) ≤ 17 := by cases odd <;> decide
  apply (not_le_of_gt hrow)
  calc
    a.energy = ∑ i, frequency c (y i) := hsum.symm
    _ ≤ ∑ _i : Fin (16 + scalarCount odd), Body.energy c w ^ (11/20 : ℝ) :=
      Finset.sum_le_sum (fun i _ => hleg i)
    _ = ((16 + scalarCount odd : ℕ) : ℝ) * Body.energy c w ^ (11/20 : ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.rpow_nonneg hE _)

end QG.Scalar.Integration.RegisteredEmission
