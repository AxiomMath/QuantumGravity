import QG.Scalar.Scattering.Transport.FieldCutSequence
import QG.Scalar.Fields.Occupation.TripleSum
import QG.Scalar.Fields.Occupation.TripleSeries

/-! Only finitely many switches contribute at any shell momentum.
No summability price is needed for the lift of the spectral gate. -/

noncomputable section

open Filter MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel ScalarModel.BH Fields

open private tripleWeight tripleWeight_nonneg tripleWeight_le roundedEnergy_nonneg
  from QG.Scalar.Fields.Occupation.TripleSum
open private schedule_chi_tail from QG.Scalar.Fields.Occupation.TripleSeries

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
  {g n : ℕ} (b : Guard.Cut x s J)

/-- Use a countable measurable exhaustion by the last possible dyad.
The moving gate output is bounded in physical norm. -/
theorem FieldCutTest.of_guard_series (l : Spins n) (v : ℕ → x.H.E)
    (hv : ∃ C : ℝ, ∀ i, ‖v i‖ ≤ C) (a : ℕ → ℕ → Shell n → ℂ)
    (ha : ∀ j, FieldCutTest c g (a j))
    (hs : ∀ i, ∀ᵐ k ∂volume, HasSum (fun j =>
      ((b.w (Guard.A c k) * s.χ j (Guard.A c k)^2 : ℝ) : ℂ) * a j i k)
      (x.F.wave n (v i) k l)) :
    FieldCutTest c g (fun i k => x.F.wave n (v i) k l) := by
  let D (N : ℕ) := {k : Shell n | ∀ j ≥ N, s.χ j (Guard.A c k) = 0}
  have hD (N : ℕ) : MeasurableSet (D N) := by
    simp only [D, Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact (((s.support j).1 0).continuous.measurable.comp (measurable_guardA c n))
      (measurableSet_singleton 0)
  let w (j : ℕ) (k : Shell n) : ℂ := tripleWeight s b.w j (Guard.A c k)
  have hw (j : ℕ) : Measurable (w j) := by
    have hχ := ((s.support j).1 0).continuous.measurable
    exact Complex.continuous_ofReal.measurable.comp
      ((b.slow.1.measurable.mul (hχ.pow_const 2)).comp (measurable_guardA c n))
  have hb (j : ℕ) (k : Shell n) : ‖w j k‖ ≤ b.w (2 * r j) := by
    rw [show w j k = (tripleWeight s b.w j (Guard.A c k) : ℂ) from rfl,
      Complex.norm_real, Real.norm_of_nonneg (tripleWeight_nonneg s b.w b.slow.2.1 j _)]
    exact tripleWeight_le s b.w b.slow.1 b.slow.2.1 j (roundedEnergy_nonneg c k)
  refine FieldCutTest.of_cover D hD (fun i => (x.F.valid n (v i)).1 l)
    (fieldCut_bound hv l) (fun _ => ae_of_all _ fun k _ => schedule_chi_tail s (Guard.A c k)) ?_
  intro N
  have h := FieldCutTest.sum (Finset.range N) (fun j _ => (ha j).mul (hw j) (hb j))
  refine (h.indicator (hD N)).congr fun i => ?_
  filter_upwards [hs i] with k hk
  by_cases hkD : k ∈ D N
  · rw [indicator_of_mem hkD, indicator_of_mem hkD]
    simp only [Finset.sum_apply]
    refine HasSum.unique (hasSum_sum_of_ne_finset_zero ?_) hk
    intro j hj
    have hz := hkD j (Nat.le_of_not_gt fun h => hj (Finset.mem_range.mpr h))
    simp [w, tripleWeight, hz]
  · rw [indicator_of_notMem hkD, indicator_of_notMem hkD]

end QG.Scalar.Scattering
