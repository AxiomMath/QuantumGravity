import QG.Scalar.Measurements.Stations.Cells.StationCellConformalJets
import QG.Scalar.Measurements.Stations.Cells.StationCellJetSum
import QG.Scalar.Measurements.Stations.Cells.StationCellJetIntegral

/-! Joined transverse jets in physical conformal coordinates. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel.Null QG.Canonical.StationPlacement
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {C : StationCellCore} {U : Set StationCellPoint} {G b y r : ℝ}
  {u : ℝ × ℝ} {n d : ℕ} {B : StationCellBasis n} {I : Band}
  (T : StationCellChoice (stationCellMatrix d C.wave B) U G b u y r)

/-- The conformal support length contributes one inverse power of N.
The bound is uniform over marks, row lists and angular degrees. -/
theorem StationCellChoice.radial_jets (h : C.Analytic U)
    (hI : StationCellPatch b y r I) {w : ℝ} (hw : 0 < w) :
    ∃ H > (0:ℝ), ∃ A : Fin (d+1) → ℕ → ℝ, (∀ j l, 0 < A j l) ∧
    ∀ {N : ℕ}, 0 < N → ∀ θ ∈ Metric.closedBall u r, ∀ {rows : ℕ} (cell : Fin rows → Cell),
      (∀ i, (cell i).range ⊆ I.range) →
      (∀ i, (cell i).lower + (cell i).upper = 2*(cell i).center) →
      (∀ i j, i < j → (cell j).upper < (cell i).lower) →
      (∀ i, (cell i).upper - (cell i).lower = w * (b/N)) →
    ∀ v : Fin rows → Bool → ℝ, ∀ m ≥ (0:ℝ),
      let X := C.conformal G b θ
      let p := stationCellParam G b (θ,0,0)
      ∃ F : ℕ → ℝ → ℝ, (∀ j ≤ d, ContDiff ℝ ∞ (F j) ∧
        tsupport (F j) ⊆ Ioo (X I.A) (X I.B)) ∧
        (∀ s ∈ Icc I.A I.B, F 0 (X s) = T.radial B θ cell v s) ∧
        (∀ j < d, ∀ x : ℝ, 2 * deriv (F (j+1)) x + deriv (deriv (F j)) x =
          stationCellForce (C.potential p (m*(m+1))) F j x) ∧
        ∀ j : Fin (d+1), ∀ l,
          Integrable (fun x => (iteratedDeriv l (F j.val) x)^2) ∧
          (∫ x, (iteratedDeriv l (F j.val) x)^2) ≤
            H/N * (A j l * (N:ℝ)^(j.val+l) * (1+m/N)^(2*j.val))^2 *
              ∑ i, ((v i false)^2 + (v i true)^2) := by
  obtain ⟨K,hK,hSecant⟩ := h.conformal_bound T.inside hI
  obtain ⟨A,hA,hRow⟩ := T.conformal_jets h hI hw
  refine ⟨K*w*b,mul_pos (mul_pos hK hw) hI.positive,A,hA,?_⟩
  intro N hN θ hθ rows cell hIn hMid hOrder hWidth v m hm X p
  choose F hF hS hRead hEq hBound using fun i =>
    hRow hN θ hθ (cell i) (hIn i) (hMid i) (hWidth i) (v i) m hm
  have hInc : StrictMonoOn X (Icc I.A I.B) :=
    fun x hx z hz hxz => sub_pos.mp (hSecant θ hθ x hx z hz hxz).1
  have hCell (i) := (cell i).ordered.1.trans (cell i).ordered.2
  have hLo (i) : (cell i).lower ∈ Icc I.A I.B :=
    Ioo_subset_Icc_self (hIn i (left_mem_Icc.mpr (hCell i).le))
  have hHi (i) : (cell i).upper ∈ Icc I.A I.B :=
    Ioo_subset_Icc_self (hIn i (right_mem_Icc.mpr (hCell i).le))
  let U₀ := fun i => Ioo (X (cell i).lower) (X (cell i).upper)
  have hDisj (i j) (hij : i < j) : Disjoint (U₀ i) (U₀ j) := by
    have he := hInc (hHi j) (hLo i) (hOrder i j hij)
    exact Set.disjoint_left.mpr fun _ hi hj => he.not_ge (hi.1.trans hj.2).le
  have hPair (i j) (hij : i ≠ j) : Disjoint (U₀ i) (U₀ j) := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hDisj i j hlt
    · exact (hDisj j i hgt).symm
  have hLength (i) : X (cell i).lower < X (cell i).upper ∧
      X (cell i).upper - X (cell i).lower ≤ K*w*b/N := by
    obtain ⟨hl,hu⟩ := hSecant θ hθ _ (hLo i) _ (hHi i) (hCell i)
    refine ⟨sub_pos.mp hl,hu.trans_eq ?_⟩
    rw [hWidth i]
    ring
  obtain ⟨hSmooth,hWave⟩ := stationCellJetSum (C.potential p (m*(m+1))) F hF hEq
  refine ⟨fun j x => ∑ i, F i j x,?_,?_,hWave,?_⟩
  · intro j hj
    refine ⟨(hSmooth j hj).1,(hSmooth j hj).2.trans (iUnion_subset fun i => ?_)⟩
    have hAB := (hLo i).1.trans (hLo i).2
    exact (hS i j hj).trans (Ioo_subset_Ioo
      (hInc.monotoneOn (left_mem_Icc.mpr hAB) (hLo i) (hLo i).1)
      (hInc.monotoneOn (hHi i) (right_mem_Icc.mpr hAB) (hHi i).2))
  · intro s hs
    exact Finset.sum_congr rfl fun i _ => hRead i s hs
  · intro j l
    have hj := Nat.le_of_lt_succ j.isLt
    exact stationCellJetIntegral (fun i => F i j.val) (fun i => hF i _ hj)
      (fun i => hS i _ hj) hPair hLength l (q := fun i => (v i false)^2 + (v i true)^2)
      (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (fun i => hBound i j l)

end QG.Scalar.Measurements.Stations
