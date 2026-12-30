import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Smooth pairs on disjoint subintervals of a cell, with the face pairing normalized to one. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private def cellPairing (u v : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ, deriv u t * v t - u t * deriv v t

private theorem cellPairing_self (u : ℝ → ℝ) : cellPairing u u = 0 := by
  have hPoint (t : ℝ) : deriv u t * u t - u t * deriv u t = 0 := sub_eq_zero.mpr (mul_comm _ _)
  simp only [cellPairing, hPoint, integral_zero]

private theorem cellPairing_swap (u v : ℝ → ℝ) : cellPairing v u = -cellPairing u v := by
  unfold cellPairing
  rw [← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun t => by ring)

private theorem cellPairing_disjoint {u v : ℝ → ℝ} (h : Disjoint (tsupport u) (tsupport v)) :
    cellPairing u v = 0 := by
  have hPoint (t : ℝ) : deriv u t * v t - u t * deriv v t = 0 := by
    by_cases ht : t ∈ tsupport u
    · have hv : t ∉ tsupport v := fun htv => Set.disjoint_left.mp h ht htv
      rw [image_eq_zero_of_notMem_tsupport hv, deriv_of_notMem_tsupport hv, mul_zero, mul_zero,
        sub_self]
    · rw [image_eq_zero_of_notMem_tsupport ht, deriv_of_notMem_tsupport ht, zero_mul, zero_mul,
        sub_self]
  simp [cellPairing, hPoint]

private theorem cellPairing_normalized {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hm : (∫ t : ℝ, u t * u t) ≠ 0) :
    cellPairing u (fun t => (-t / (∫ s : ℝ, u s * u s)) * u t) = 1 := by
  let m := ∫ s : ℝ, u s * u s
  let v (t : ℝ) := (-t / m) * u t
  have hPoint (t : ℝ) : deriv u t * v t - u t * deriv v t = u t * u t / m := by
    have hd : HasDerivAt v ((-1 / m) * u t + (-t / m) * deriv u t) t :=
      (((hasDerivAt_id' t).neg).div_const m).mul ((hu.differentiable (by simp) t).hasDerivAt)
    rw [hd.deriv]
    dsimp only [v]
    ring
  change cellPairing u v = 1
  simp_rw [cellPairing, hPoint]
  rw [integral_div, div_self hm]

/-- A finite family of smooth real pairs supported inside the cell. Distinct pairs are
orthogonal for the skew form, and the pairing of the false and true members is one. -/
theorem stationCellPairs (n : ℕ) :
    ∃ f : Fin n × Bool → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ tsupport (f i) ⊆ Set.Ioo (-(1 / 3 : ℝ)) (1 / 3)) ∧
      ∀ i j, (∫ t : ℝ, deriv (f i) t * f j t - f i t * deriv (f j) t) =
        if i.1 = j.1 then (if i.2 = j.2 then 0 else if i.2 then -1 else 1) else 0 := by
  let d : ℝ := (1 / 6) / ((n : ℝ) + 1)
  let center (i : Fin n) : ℝ := ((i.val : ℝ) + 1) * d
  have hd : 0 < d := by dsimp [d]; positivity
  have hCenter (i : Fin n) : d ≤ center i ∧ center i ≤ 1 / 6 := by
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    constructor
    · calc
        d = 1 * d := (one_mul _).symm
        _ ≤ center i :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg i.val)) hd.le
    · calc
        center i ≤ ((n : ℝ) + 1) * d := mul_le_mul_of_nonneg_right (by linarith only [hi]) hd.le
        _ = 1 / 6 := by
          rw [mul_comm]
          exact div_mul_cancel₀ _ (by positivity)
  have hWithin (i : Fin n) : Metric.closedBall (center i) (d / 3) ⊆
      Ioo (-(1 / 3 : ℝ)) (1 / 3) := by
    intro t ht
    have hDist : |t - center i| ≤ d / 3 := by simpa only [Metric.mem_closedBall, Real.dist_eq] using ht
    have hLeft := (abs_le.mp hDist).1
    have hRight := (abs_le.mp hDist).2
    obtain ⟨hiLower, hiUpper⟩ := hCenter i
    exact ⟨by linarith, by linarith⟩
  have hDisjoint (i j : Fin n) (hij : i ≠ j) :
      Disjoint (Metric.closedBall (center i) (d / 3)) (Metric.closedBall (center j) (d / 3)) := by
    have hOrdered (i j : Fin n) (hij : i.val < j.val) :
        Disjoint (Metric.closedBall (center i) (d / 3)) (Metric.closedBall (center j) (d / 3)) := by
      have hCast : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
      have hSpace : center i + d ≤ center j := calc
        _ = ((i.val : ℝ) + 1 + 1) * d := by dsimp [center]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hCast]) hd.le
      apply Set.disjoint_left.mpr
      intro t hti htj
      have hDi : |t - center i| ≤ d / 3 := by simpa only [Metric.mem_closedBall, Real.dist_eq] using hti
      have hDj : |t - center j| ≤ d / 3 := by simpa only [Metric.mem_closedBall, Real.dist_eq] using htj
      linarith [(abs_le.mp hDi).2, (abs_le.mp hDj).1]
    rcases lt_or_gt_of_ne (fun heq => hij (Fin.ext heq)) with hlt | hgt
    · exact hOrdered i j hlt
    · exact (hOrdered j i hgt).symm
  let bump (i : Fin n) : ContDiffBump (center i) :=
    ⟨d / 6, d / 3, by positivity, by linarith⟩
  let u (i : Fin n) : ℝ → ℝ := bump i
  let mass (i : Fin n) := ∫ s : ℝ, u i s * u i s
  let v (i : Fin n) (t : ℝ) := (-t / mass i) * u i t
  have huSmooth (i : Fin n) : ContDiff ℝ ∞ (u i) := (bump i).contDiff
  have hvSmooth (i : Fin n) : ContDiff ℝ ∞ (v i) :=
    (contDiff_id.neg.div_const (mass i)).mul (huSmooth i)
  have huSupport (i : Fin n) : tsupport (u i) ⊆ Metric.closedBall (center i) (d / 3) :=
    (bump i).tsupport_eq.le
  have hMass (i : Fin n) : 0 < mass i := by
    have hOne : u i (center i) = 1 := (bump i).one_of_mem_closedBall
      (Metric.mem_closedBall_self (bump i).rIn_pos.le)
    exact ((huSmooth i).continuous.mul (huSmooth i).continuous)
      |>.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := center i)
        (bump i).hasCompactSupport.mul_right (fun t => mul_self_nonneg (u i t)) (by simp [hOne])
  have hMixed (i : Fin n) : cellPairing (u i) (v i) = 1 :=
    cellPairing_normalized (huSmooth i) (hMass i).ne'
  let f (i : Fin n × Bool) := if i.2 then v i.1 else u i.1
  have hSupport (i : Fin n × Bool) : tsupport (f i) ⊆ Metric.closedBall (center i.1) (d / 3) := by
    rcases i with ⟨j, b⟩
    cases b
    · exact huSupport j
    · exact tsupport_mul_subset_right.trans (huSupport j)
  refine ⟨f, ?_, ?_⟩
  · intro i
    refine ⟨?_, (hSupport i).trans (hWithin i.1)⟩
    rcases i with ⟨j, b⟩
    cases b
    · exact huSmooth j
    · exact hvSmooth j
  · rintro ⟨i, a⟩ ⟨j, b⟩
    change cellPairing (f (i, a)) (f (j, b)) =
      if i = j then (if a = b then 0 else if a then -1 else 1) else 0
    by_cases hij : i = j
    · subst j
      cases a <;> cases b
      · simp [f, cellPairing_self]
      · simpa [f] using hMixed i
      · simp [f, cellPairing_swap (u i) (v i), hMixed i]
      · simp [f, cellPairing_self]
    · rw [ite_eq_right hij]
      exact cellPairing_disjoint ((hDisjoint i j hij).mono (hSupport (i, a)) (hSupport (j, b)))

end QG.Scalar.Measurements.Stations
