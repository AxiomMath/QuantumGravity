import QG.Scalar.Measurements.Stations.Cells.StationCellMix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact

/-! Uniform derivative mass bounds for normalized station cell mixtures. -/

open MeasureTheory
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem cell_hasCompactSupport {g : ℝ → ℝ}
    (h : tsupport g ⊆ Set.Ioo (-(1/3:ℝ)) (1/3)) : HasCompactSupport g :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (h.trans Set.Ioo_subset_Icc_self)

private theorem continuous_cell_derivative_mass {n : ℕ} (f : Fin n × Bool → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ tsupport (f i) ⊆ Set.Ioo (-(1/3:ℝ)) (1/3)) :
    Continuous (fun a : Fin n × Bool → ℝ => ∫ t : ℝ, (deriv (stationCellMix f a) t)^2) := by
  let D (i : Fin n × Bool) := deriv (f i)
  let K (i j : Fin n × Bool) := ∫ t : ℝ, D i t * D j t
  have hderiv (a : Fin n × Bool → ℝ) (t : ℝ) :
      deriv (stationCellMix f a) t = ∑ i, a i * D i t := by
    unfold stationCellMix
    rw [deriv_fun_sum (fun i _ => (((hf i).1.differentiable (by simp)).differentiableAt).const_mul _)]
    simp only [deriv_const_mul_field, D]
  have hterm (i j : Fin n × Bool) : Integrable (fun t : ℝ => D i t * D j t) := by
    have hi := (hf i).1.continuous_deriv (by simp)
    have hj := (hf j).1.continuous_deriv (by simp)
    exact (hi.mul hj).integrable_of_hasCompactSupport
      ((cell_hasCompactSupport (hf i).2).deriv.mul_right)
  have hquad : (fun a : Fin n × Bool → ℝ => ∫ t : ℝ, (deriv (stationCellMix f a) t)^2) =
      fun a => ∑ i, ∑ j, (a i * a j) * K i j := by
    funext a
    calc
      _ = ∫ t : ℝ, ∑ i, ∑ j, (a i * a j) * (D i t * D j t) := by
        congr with t
        simp only [hderiv, pow_two, Finset.sum_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
          (fun j _ => (hterm i j).const_mul (a i * a j)))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ (fun j _ => (hterm i j).const_mul (a i * a j))]
        simp only [integral_const_mul, K]
  rw [hquad]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply i).mul (continuous_apply j)).mul continuous_const

/-- Derivative mass has positive uniform lower and upper bounds on normalized coefficients. -/
theorem stationCellMass {n : ℕ} (f : Fin n × Bool → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ tsupport (f i) ⊆ Set.Ioo (-(1/3:ℝ)) (1/3))
    (hPair : ∀ i j, (∫ t : ℝ, deriv (f i) t * f j t - f i t * deriv (f j) t) =
      if i.1 = j.1 then (if i.2 = j.2 then 0 else if i.2 then -1 else 1) else 0) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ a : Fin n × Bool → ℝ, (∑ i, (a i)^2) = 1 →
      c ≤ (∫ t : ℝ, (deriv (stationCellMix f a) t)^2) ∧
      (∫ t : ℝ, (deriv (stationCellMix f a) t)^2) ≤ C := by
  let S := {a : Fin n × Bool → ℝ | (∑ i, (a i)^2) = 1}
  let E (a : Fin n × Bool → ℝ) := ∫ t : ℝ, (deriv (stationCellMix f a) t)^2
  have hS : IsCompact S := by
    have hclosed : IsClosed S :=
      isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
        continuous_const
    have hbox : IsCompact (Set.Icc (fun _ : Fin n × Bool => (-1:ℝ)) (fun _ => 1)) :=
      isCompact_Icc
    refine hbox.of_isClosed_subset hclosed ?_
    intro a ha
    change (∑ i, (a i)^2) = 1 at ha
    have hcoord (i : Fin n × Bool) : |a i| ≤ 1 := by
      have hi : (a i)^2 ≤ ∑ j, (a j)^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
      rw [ha] at hi
      exact (sq_le_one_iff_abs_le_one (a i)).mp hi
    exact ⟨fun i => (abs_le.mp (hcoord i)).1, fun i => (abs_le.mp (hcoord i)).2⟩
  have hpos (a : Fin n × Bool → ℝ) (ha : a ∈ S) : 0 < E a := by
    obtain ⟨hdiff, hsupp⟩ := stationCellMix_smooth f hf a
    have hnonzero : ∃ t, deriv (stationCellMix f a) t ≠ 0 := by
      by_contra! hzero
      have hout : stationCellMix f a 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => by
          have hh := (hsupp h).2
          norm_num at hh)
      have hu : stationCellMix f a = 0 := by
        funext t
        exact (is_const_of_deriv_eq_zero (hdiff.differentiable (by simp)) hzero t 1).trans hout
      have hskew := stationCellMix_skew f hf hPair a ha
      simp [hu] at hskew
    obtain ⟨t, ht⟩ := hnonzero
    have hcompact : HasCompactSupport (fun t : ℝ => (deriv (stationCellMix f a) t)^2) := by
      simp only [pow_two]
      exact (cell_hasCompactSupport hsupp).deriv.mul_right
    exact ((hdiff.continuous_deriv (by simp)).pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hcompact (fun t => sq_nonneg (deriv (stationCellMix f a) t)) (pow_ne_zero 2 ht)
  have hE : Continuous E := continuous_cell_derivative_mass f hf
  obtain ⟨c, hc, hlo⟩ := hS.exists_forall_le' hE.continuousOn hpos
  obtain ⟨C, hhi⟩ := hS.bddAbove_image hE.continuousOn
  refine ⟨c, hc, max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun a ha => ?_⟩
  exact ⟨hlo a ha, (hhi (Set.mem_image_of_mem E ha)).trans (le_max_left C 1)⟩

/-- A rotation in the plane of the coefficient vector and its quarter turn preserves unit norm. -/
theorem stationCellQuarter_norm {n : ℕ} (a : Fin n × Bool → ℝ)
    (ha : (∑ i, (a i)^2) = 1) {s t : ℝ} (hst : s^2+t^2=1) :
    ∑ i, (s*a i + t*stationCellQuarter a i)^2 = 1 := by
  calc
    _ = ∑ k : Fin n, (s^2 + t^2) * ((a (k, true))^2 + (a (k, false))^2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [stationCellQuarter]
      ring
    _ = 1 := by
      rw [hst]
      simpa only [Fintype.sum_prod_type, Fintype.sum_bool, one_mul] using ha

end QG.Scalar.Measurements.Stations
