import QG.Scalar.Measurements.Stations.AngularModes.StationAngularTile
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth cutoffs on the angular tiles with a common positive integer scale. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null
open scoped BigOperators ContDiff

set_option autoImplicit false

/-- A chart cutoff with a plateau of half-width `π/p` in each coordinate. -/
structure StationAngularCutoff (O : Disk) (p : ℕ) where
  d : ℝ
  z : ℝ
  φ : ℝ
  χ : Function3
  sign : d^2 = 1
  pos : 0 < p
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  inside : tsupport χ ⊆ stationAngularDomain
  region : ∀ q ∈ tsupport χ, stationAngularRay d q ∈ O.region
  width : ∀ q ∈ tsupport χ, |q 1 - z| < 2*Real.pi/p ∧ |q 2 - φ| < 2*Real.pi/p
  plateau : ∀ q : Space3, |q 0 - 1| < Real.pi/p → |q 1 - z| < Real.pi/p →
    |q 2 - φ| < Real.pi/p → χ q = 1

/-- A single scale supplies cutoffs supported in the chart tiles of all five disks. -/
theorem stationAngularCutoff (O : Fin 5 → Disk) :
    ∃ p : ℕ, Nonempty (∀ i, StationAngularCutoff (O i) p) := by
  choose d z φ hSign δ hδ hTile using fun i => stationAngularTile (O i)
  let bound (i : Fin 5) : ℝ := (3/2 : ℝ) * Real.pi / δ i
  have hBound (i : Fin 5) : 0 < bound i :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) (hδ i).1
  obtain ⟨p, hp⟩ := exists_nat_gt (∑ i, bound i)
  have hLarge (i : Fin 5) : bound i < (p : ℝ) :=
    (Finset.single_le_sum (f := bound) (fun j _ => (hBound j).le)
      (Finset.mem_univ i)).trans_lt hp
  have hpReal : 0 < (p : ℝ) := (hBound 0).trans (hLarge 0)
  have hpNat : 0 < p := by exact_mod_cast hpReal
  let inner : ℝ := Real.pi/p
  let outer : ℝ := (3/2 : ℝ) * inner
  have hInner : 0 < inner := div_pos Real.pi_pos hpReal
  have hRadii : inner < outer := by
    change inner < (3/2 : ℝ) * inner
    linarith only [hInner]
  have hWidth : outer < 2 * Real.pi / p := by
    rw [mul_div_assoc]
    change (3/2 : ℝ) * inner < 2 * inner
    linarith only [hInner]
  have hFits (i : Fin 5) : outer < δ i := by
    change (3/2 : ℝ) * (Real.pi/p) < δ i
    rw [← mul_div_assoc, div_lt_iff₀ hpReal, mul_comm (δ i)]
    exact (div_lt_iff₀ (hδ i).1).mp (hLarge i)
  refine ⟨p, ⟨fun i => ?_⟩⟩
  let center : Fin 3 → ℝ := ![1, z i, φ i]
  let bump (j : Fin 3) : ContDiffBump (center j) := ⟨inner, outer, hInner, hRadii⟩
  let proj (j : Fin 3) : Space3 →L[ℝ] ℝ := EuclideanSpace.proj j
  let factor (j : Fin 3) : Function3 := bump j ∘ proj j
  let χ : Function3 := factor 0 * factor 1 * factor 2
  have hSmooth (j : Fin 3) : ContDiff ℝ ∞ (factor j) :=
    (bump j).contDiff.comp (proj j).contDiff
  have hCoord (j : Fin 3) {q : Space3} (hq : q ∈ tsupport (factor j)) :
      q j ∈ Metric.closedBall (center j) outer := by
    have hq' : proj j q ∈ tsupport (bump j) :=
      tsupport_comp_subset_preimage (bump j) (proj j).continuous hq
    rwa [(bump j).tsupport_eq] at hq'
  have hBox {q : Space3} (hq : q ∈ tsupport χ) (j : Fin 3) :
      q j ∈ Metric.closedBall (center j) outer := by
    have h01 : q ∈ tsupport (factor 0 * factor 1) := tsupport_mul_subset_left hq
    fin_cases j
    · exact hCoord 0 (tsupport_mul_subset_left h01)
    · exact hCoord 1 (tsupport_mul_subset_right h01)
    · exact hCoord 2 (tsupport_mul_subset_right hq)
  let box : Set (Fin 3 → ℝ) := Set.pi Set.univ fun j => Metric.closedBall (center j) outer
  have hBoxCompact : IsCompact box := isCompact_univ_pi fun j => isCompact_closedBall _ _
  have hCompact : HasCompactSupport χ := by
    apply (hBoxCompact.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))).of_isClosed_subset
      (isClosed_tsupport _)
    intro q hq
    exact ⟨WithLp.ofLp q, Set.mem_pi.mpr fun j _ => hBox hq j, rfl⟩
  have hBounds {q : Space3} (hq : q ∈ tsupport χ) :
      |q 0 - 1| ≤ outer ∧ |q 1 - z i| ≤ outer ∧ |q 2 - φ i| ≤ outer := by
    have h := And.intro (hBox hq 0) (And.intro (hBox hq 1) (hBox hq 2))
    simp only [Metric.mem_closedBall, Real.dist_eq] at h
    exact h
  have hWithin {q : Space3} (hq : q ∈ tsupport χ) :=
    hTile i (q 0) (q 1) (q 2) ((hBounds hq).1.trans (hFits i).le)
      ((hBounds hq).2.1.trans (hFits i).le) ((hBounds hq).2.2.trans (hFits i).le)
  have hOne (j : Fin 3) {q : Space3} (hq : |q j - center j| < inner) : factor j q = 1 :=
    (bump j).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hq.le)
  refine
    { d := d i
      z := z i
      φ := φ i
      χ := χ
      sign := hSign i
      pos := hpNat
      smooth := ((hSmooth 0).mul (hSmooth 1)).mul (hSmooth 2)
      compact := hCompact
      inside := ?_
      region := fun q hq => (hWithin hq).2.2
      width := fun q hq => ⟨(hBounds hq).2.1.trans_lt hWidth, (hBounds hq).2.2.trans_lt hWidth⟩
      plateau := ?_ }
  · intro q hq
    have hRad := (abs_le.mp (hBounds hq).1).1
    have hδlt := (hδ i).2
    have hOuter := hFits i
    exact ⟨by linarith only [hRad, hOuter, hδlt], (hWithin hq).1, (hWithin hq).2.1⟩
  · intro q hr hz hφ
    change factor 0 q * factor 1 q * factor 2 q = 1
    rw [hOne 0 hr, hOne 1 hz, hOne 2 hφ, one_mul, one_mul]


end QG.Scalar.Measurements.Stations
