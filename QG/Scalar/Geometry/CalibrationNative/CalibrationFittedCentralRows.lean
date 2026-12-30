import QG.Scalar.Geometry.CalibrationNative.CalibrationFittedFarRows

/-! Uniform cardinality of the complementary rows in the fitted expansion. -/

noncomputable section

open Set
open scoped Topology

namespace QG.Scalar.Geometry

open ScalarModel
open ScalarModel.BH hiding Windows
open Recognition QG.Spectral
open Canonical.BH (Windows)
open private mass_pos from QG.Scalar.Fields.Energy.Traces.CorrectedSeries

set_option autoImplicit false

private abbrev fittedFarRow (c : Constants) (u v R : ℝ) (j : ℕ) : Prop :=
  (r j ≤ R ∧ (4*c.mass)*r j ≤ u*R/2) ∨ (R ≤ r j ∧ v*R ≤ (c.mass/4)*r j/2)

private def fittedCentralUpper (c : Constants) (v : ℝ) : ℝ :=
  max 1 (2*v/(c.mass/4))

private theorem fittedCentralUpper_exists (c : Constants) (v R : ℝ) :
    ∃ n : ℕ, fittedCentralUpper c v * R < r n :=
  pow_unbounded_of_one_lt _ (by norm_num : (1 : ℝ) < 2)

private theorem fittedCentralRow_cap (c : Constants) {u v R : ℝ} {j : ℕ}
    (hR : 0 < R) (hj : ¬ fittedFarRow c u v R j) :
    min 1 (u/(8*c.mass))*R ≤ r j ∧ r j ≤ fittedCentralUpper c v*R := by
  have hm : 0 < c.mass := mass_pos c
  constructor
  · by_cases h : r j ≤ R
    · have hgap : u*R/2 < (4*c.mass)*r j := lt_of_not_ge (fun le => hj (Or.inl ⟨h, le⟩))
      have bound : (u/(8*c.mass))*R < r j := by
        rw [div_mul_eq_mul_div]
        apply (div_lt_iff₀ (by positivity : 0 < 8*c.mass)).2
        linarith only [hgap]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le).trans bound.le
    · exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le).trans_eq (one_mul R)).trans
        (le_of_lt (lt_of_not_ge h))
  · by_cases h : R ≤ r j
    · have hgap : (c.mass/4)*r j/2 < v*R := lt_of_not_ge (fun le => hj (Or.inr ⟨h, le⟩))
      have bound : r j < (2*v/(c.mass/4))*R := by
        rw [div_mul_eq_mul_div]
        apply (lt_div_iff₀ (by positivity : 0 < c.mass / 4)).2
        linarith only [hgap]
      exact bound.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le)
    · exact (le_of_lt (lt_of_not_ge h)).trans
        (((one_mul R).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le)))

/-- The active rows omitted by the far-row estimate. -/
def fittedCentralRows (c : Constants) (s : Schedule) (u v R : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (Nat.find (fittedCentralUpper_exists c v R))).filter
    (fun j => s.floor ≤ j ∧ ¬ fittedFarRow c u v R j)

theorem mem_fittedCentralRows {c : Constants} {s : Schedule} {u v R : ℝ} {j : ℕ}
    (hR : 0 < R) :
    j ∈ fittedCentralRows c s u v R ↔ s.floor ≤ j ∧
      ¬ ((r j ≤ R ∧ (4*c.mass)*r j ≤ u*R/2) ∨
        (R ≤ r j ∧ v*R ≤ (c.mass/4)*r j/2)) := by
  classical
  change j ∈ fittedCentralRows c s u v R ↔ s.floor ≤ j ∧ ¬ fittedFarRow c u v R j
  rw [fittedCentralRows, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun hj => ⟨?_, hj⟩⟩
  by_contra! h
  have hr := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
  exact (Nat.find_spec (fittedCentralUpper_exists c v R)).not_ge
    (hr.trans (fittedCentralRow_cap c hR hj.2).2)

/-- For the fixed physical mass and compact center interval, one number
bounds how many fitted rows must be expanded at every radius. -/
theorem fittedCentralRows_card_le (c : Constants) (s : Schedule) {u v : ℝ}
    (hu : 0 < u) :
    ∃ N : ℕ, ∀ R > 0, (fittedCentralRows c s u v R).card ≤ N := by
  let a := min 1 (u/(8*c.mass))
  let b := fittedCentralUpper c v
  have ha : 0 < a := lt_min zero_lt_one (div_pos hu (by positivity [mass_pos c]))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b/a) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k+1, fun R hR => ?_⟩
  let A := fittedCentralRows c s u v R
  change A.card ≤ k+1
  by_cases hA : A.Nonempty
  · let j₀ := A.min' hA
    have hj₀ : j₀ ∈ A := Finset.min'_mem _ _
    have hlo : a*R ≤ r j₀ :=
      (fittedCentralRow_cap c hR ((mem_fittedCentralRows hR).mp hj₀).2).1
    have hsub : A ⊆ Finset.Icc j₀ (j₀+k) := by
      intro j hj
      refine Finset.mem_Icc.mpr ⟨Finset.min'_le A j hj, ?_⟩
      have hhi : r j ≤ b*R :=
        (fittedCentralRow_cap c hR ((mem_fittedCentralRows hR).mp hj).2).2
      have htop : r j ≤ r (j₀+k) := by
        calc
          _ ≤ b*R := hhi
          _ ≤ (a*r k)*R := mul_le_mul_of_nonneg_right
            (by simpa only [r, mul_comm a] using ((div_lt_iff₀ ha).mp hk).le) hR.le
          _ = (a*R)*r k := by ring
          _ ≤ r j₀*r k := mul_le_mul_of_nonneg_right hlo (by change 0 ≤ (2 : ℝ)^k; positivity)
          _ = r (j₀+k) := (pow_add (2 : ℝ) j₀ k).symm
      by_contra! hn
      exact htop.not_gt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hn)
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]
    exact Nat.zero_le _

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {cut : Guard.Cut x s J}

/-- Replacing the full corrected series by the uniformly finite central
sum leaves an ordinary graph error controlled by a centered free power. -/
theorem fittedCentralRows_graph (h : Windows cut) {u v : ℝ} (hu : 0 < u) (q n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {R b : ℝ}, 0 < R → b ∈ Icc (u*R) (v*R) →
      ∀ {y w z : x.H.E}, Graph (x.F.energy.power 2) y w →
      Graph (x.F.energy.mult fun e => ((e-b : ℝ) : ℂ)^(n+q+2)) y z →
      x.F.energy.graphBound q
        ((∑' j, correctedOperatorRow h j y) -
          ∑ j ∈ fittedCentralRows c s u v R, correctedOperatorRow h j y)
        (K * (R^n)⁻¹ * ‖z‖) := by
  classical
  obtain ⟨K, hK, hFar⟩ := fittedFreeFarRows_graph h (v := v) hu q n
  refine ⟨K, hK, ?_⟩
  intro R b hR hb y w z hw hz
  let A := fittedCentralRows c s u v R
  let F (j : ℕ) :=
    if (r j ≤ R ∧ (4*c.mass)*r j ≤ u*R/2) ∨ (R ≤ r j ∧ v*R ≤ (c.mass/4)*r j/2)
    then correctedOperatorRow h j y else 0
  let C (j : ℕ) := if j ∈ A then correctedOperatorRow h j y else 0
  have hF : Summable F :=
    (Summable.of_nonneg_of_le (fun j => norm_nonneg (F j)) (fun j => by
      by_cases hj : fittedFarRow c u v R j <;> simp [F, hj, norm_nonneg])
      (correctedOperatorRow_summable h hw).1).of_norm
  have hC : HasSum C (∑ j ∈ A, correctedOperatorRow h j y) := by
    have hCS : HasSum C (∑ j ∈ A, C j) :=
      hasSum_sum_of_ne_finset_zero (fun j hj => by simp [C, hj])
    have hEq : (∑ j ∈ A, C j) = ∑ j ∈ A, correctedOperatorRow h j y :=
      Finset.sum_congr rfl (fun j hj => by simp [C, hj])
    rwa [hEq] at hCS
  have hRow (j : ℕ) : correctedOperatorRow h j y = F j + C j := by
    by_cases hj : fittedFarRow c u v R j
    · have hjA : j ∉ A := fun hjA => ((mem_fittedCentralRows hR).mp hjA).2 hj
      simp [F, C, hj, hjA]
    · by_cases hf : s.floor ≤ j
      · have hjA : j ∈ A := (mem_fittedCentralRows hR).mpr ⟨hf, hj⟩
        simp [F, C, hj, hjA]
      · have hjA : j ∉ A := fun hjA => hf ((mem_fittedCentralRows hR).mp hjA).1
        simp [F, C, hj, hjA, correctedOperatorRow, correctedFittedOperator, correctedScalarOperator, hf]
  have hEq : (∑' j, correctedOperatorRow h j y) -
      (∑ j ∈ A, correctedOperatorRow h j y) = ∑' j, F j := by
    rw [tsum_congr hRow, hF.tsum_add hC.summable, hC.tsum_eq]
    abel
  rw [hEq]
  simpa only [F, fittedFarRow] using hFar hR hb hz

end QG.Scalar.Geometry
