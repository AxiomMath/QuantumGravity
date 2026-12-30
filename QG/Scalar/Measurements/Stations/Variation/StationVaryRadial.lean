import QG.Scalar.Measurements.Stations.Variation.StationVaryPiece
import QG.Scalar.Measurements.Stations.Variation.StationVaryJoined

/-! Parameter variation of a whole radial synthesis in conformal coordinates. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel.Null QG.Canonical.StationPlacement
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {I : Band} {rows : ℕ} {X : ℝ → ℝ} {cell : Fin rows → Cell}

private theorem varyCells (hX : StrictMonoOn X (Icc I.A I.B))
    (hIn : ∀ i, (cell i).range ⊆ I.range)
    (hOrder : ∀ i j, i < j → (cell j).upper < (cell i).lower) :
    (∀ i, Ioo (X (cell i).lower) (X (cell i).upper) ⊆ Ioo (X I.A) (X I.B)) ∧
    Pairwise fun i j => Disjoint (Ioo (X (cell i).lower) (X (cell i).upper))
      (Ioo (X (cell j).lower) (X (cell j).upper)) := by
  have hCell (i) := (cell i).ordered.1.trans (cell i).ordered.2
  have hLo (i) : (cell i).lower ∈ Icc I.A I.B :=
    Ioo_subset_Icc_self (hIn i (left_mem_Icc.mpr (hCell i).le))
  have hHi (i) : (cell i).upper ∈ Icc I.A I.B :=
    Ioo_subset_Icc_self (hIn i (right_mem_Icc.mpr (hCell i).le))
  constructor
  · intro i
    have hAB := (hLo i).1.trans (hLo i).2
    exact Ioo_subset_Ioo
      (hX.monotoneOn (left_mem_Icc.mpr hAB) (hLo i) (hLo i).1)
      (hX.monotoneOn (hHi i) (right_mem_Icc.mpr hAB) (hHi i).2)
  · have hDisj (i j) (hij : i < j) :
        Disjoint (Ioo (X (cell i).lower) (X (cell i).upper))
          (Ioo (X (cell j).lower) (X (cell j).upper)) := by
      have he := hX (hHi j) (hLo i) (hOrder i j hij)
      exact Set.disjoint_left.mpr fun _ hi hj => he.not_ge (hi.1.trans hj.2).le
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hDisj i j hlt
    · exact (hDisj j i hgt).symm

private theorem varyIdentify (hX : X '' Ioo I.A I.B = Ioo (X I.A) (X I.B))
    {F : ℝ → ℝ} (hf : tsupport F ⊆ Ioo (X I.A) (X I.B)) {G : Fin rows → ℝ → ℝ}
    (hg : ∀ i, tsupport (G i) ⊆ Ioo (X I.A) (X I.B))
    (he : ∀ s ∈ Icc I.A I.B, F (X s) = ∑ i, G i (X s)) :
    F = fun x => ∑ i, G i x := by
  funext x
  by_cases hx : x ∈ Ioo (X I.A) (X I.B)
  · rw [← hX] at hx
    obtain ⟨s,hs,rfl⟩ := hx
    exact he s (Ioo_subset_Icc_self hs)
  · rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hf hy))]
    exact (Finset.sum_eq_zero fun i _ =>
      image_eq_zero_of_notMem_tsupport (fun hy => hx (hg i hy))).symm

/-- Arbitrary cuts with the prescribed traces can be compared without
selecting new representatives. Each physical radius meets at most
one cell of either program, even when the two grids overlap. -/
theorem StationCellChoice.radial_vary {C : StationCellCore} {U : Set StationCellPoint}
    {G b y r : ℝ} {u : ℝ × ℝ} {n d : ℕ} {B : StationCellBasis n}
    (T : StationCellChoice (stationCellMatrix d C.wave B) U G b u y r) (h : C.Analytic U)
    (hI : StationCellPatch b y r I) (hG : 0 < G) (hr : r < u.1) {w : ℝ} (hw : 0 < w) :
    ∃ L > (0:ℝ), ∀ {N : ℕ}, 0 < N → ∀ θ ∈ Metric.closedBall u r,
      ∀ φ ∈ Metric.closedBall u r, ∀ {rows : ℕ} (cell : Fin rows → Cell),
      (∀ i, (cell i).range ⊆ I.range) →
      (∀ i, (cell i).lower + (cell i).upper = 2*(cell i).center) →
      (∀ i j, i < j → (cell j).upper < (cell i).lower) →
      (∀ i, (cell i).upper - (cell i).lower = w * (b/N)) →
      ∀ (v : Fin rows → Bool → ℝ) (F H : ℝ → ℝ),
      let X := C.conformal G b θ
      let Y := C.conformal G b φ
      tsupport F ⊆ Ioo (X I.A) (X I.B) → tsupport H ⊆ Ioo (Y I.A) (Y I.B) →
      (∀ s ∈ Icc I.A I.B, F (X s) = T.radial B θ cell v s) →
      (∀ s ∈ Icc I.A I.B, H (Y s) = T.radial B φ cell v s) →
      let q := ∑ i, ((v i false)^2+(v i true)^2)
      Integrable (fun x => ((F-H) x)^2) ∧
        (∫ x, ((F-H) x)^2) ≤ L*N*‖θ-φ‖^2*q ∧
      Integrable (fun x => (deriv (F-H) x)^2) ∧
        (∫ x, (deriv (F-H) x)^2) ≤ L*(N:ℝ)^3*‖θ-φ‖^2*q := by
  obtain ⟨K,hK,hPiece⟩ := T.piece_vary h hI hG hr hw
  obtain ⟨A,hA,hBound⟩ := h.conformal_bound T.inside hI
  obtain ⟨_,_,hCoord⟩ := h.conformal_vary T.inside hI hG hr
  have hLen := mul_pos (mul_pos hA hw) hI.positive
  refine ⟨4*(A*w*b)*K^2,by positivity,?_⟩
  intro N hN θ hθ φ hφ rows cell hIn hMid hOrder hWidth v F H X Y hF hH hRead hRead' q
  choose f g hf hg ht hd using fun i =>
    hPiece hN θ hθ φ hφ (cell i) (hIn i) (hMid i) (hWidth i) (v i)
  obtain ⟨_,hX,hIm,_⟩ := hCoord θ hθ φ hφ
  obtain ⟨_,hY,hIm',_⟩ := hCoord φ hφ θ hθ
  obtain ⟨hsub,hPair⟩ := varyCells hX hIn hOrder
  obtain ⟨hsub',hPair'⟩ := varyCells hY hIn hOrder
  have he : F = fun x => ∑ i, f i x :=
    varyIdentify hIm hF (fun i => (hf i).2.trans (hsub i)) fun s hs =>
      (hRead s hs).trans (Finset.sum_congr rfl fun i _ => (ht i s hs).1.symm)
  have he' : H = fun x => ∑ i, g i x :=
    varyIdentify hIm' hH (fun i => (hg i).2.trans (hsub' i)) fun s hs =>
      (hRead' s hs).trans (Finset.sum_congr rfl fun i _ => (ht i s hs).2.symm)
  have hLength (ψ) (hψ : ψ ∈ Metric.closedBall u r) (i) :
      C.conformal G b ψ (cell i).upper - C.conformal G b ψ (cell i).lower ≤ A*w*b/N := by
    have hc := (cell i).ordered.1.trans (cell i).ordered.2
    have hl := Ioo_subset_Icc_self (hIn i (left_mem_Icc.mpr hc.le))
    have hu := Ioo_subset_Icc_self (hIn i (right_mem_Icc.mpr hc.le))
    refine (hBound ψ hψ _ hl _ hu hc).2.trans_eq ?_
    rw [hWidth i]
    ring
  rw [he,he']
  exact stationVary_joined f g hLen.le (Nat.cast_pos.mpr hN)
    (q := fun i => (v i false)^2 + (v i true)^2)
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hf hg
    (fun i => ⟨hLength θ hθ i,hLength φ hφ i⟩) hPair hPair' hd

end QG.Scalar.Measurements.Stations
