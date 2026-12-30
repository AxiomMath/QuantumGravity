import QG.Scalar.Measurements.Stations.Cells.StationCellChoice
import QG.Scalar.Measurements.Stations.Cells.StationCellPairs
import QG.Scalar.Measurements.Stations.Cells.StationCellScale

/-! Smooth normalized profiles before and after affine placement. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The tests are fixed before the analytic matrix is formed. -/
structure StationCellBasis (n : ℕ) where
  test : Fin n × Bool → ℝ → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (test i) ∧ tsupport (test i) ⊆ Ioo (-(1/3:ℝ)) (1/3)
  skew : ∀ i j, (∫ t : ℝ, deriv (test i) t * test j t - test i t * deriv (test j) t) =
    if i.1 = j.1 then (if i.2 = j.2 then 0 else if i.2 then -1 else 1) else 0

theorem stationCellBasis (n : ℕ) : Nonempty (StationCellBasis n) := by
  obtain ⟨f,hf,h⟩ := stationCellPairs n
  exact ⟨⟨f,hf,h⟩⟩

variable {n : ℕ} {ρ : Type} {M : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ}
  {U : Set StationCellPoint} {G b y r : ℝ} {u : ℝ × ℝ}
  (T : StationCellChoice M U G b u y r) (F : StationCellBasis n)

def StationCellChoice.weight (s : Bool) (p : StationCellPlace) : Fin n × Bool → ℝ :=
  if s then stationCellQuarter (T.coeff p) else T.coeff p

def StationCellChoice.profile (s : Bool) (p : StationCellPlace) : ℝ → ℝ :=
  stationCellMix F.test (T.weight s p)

def StationCellChoice.placed (s : Bool) (p : StationCellPlace) : ℝ → ℝ :=
  stationCellScale (b*p.2.1) (b*p.2.2) (T.profile F s p)

theorem StationCellChoice.constraints (s : Bool) {p : StationCellPlace}
    (hp : p ∈ stationCellRegion u y r) :
    (M (stationCellParam G b p)).mulVec (T.weight s p) = 0 := by
  cases s
  · exact (T.kernel _ hp).1
  · exact (T.kernel _ hp).2

/-- One compact support works for the two profiles over all parameters.
All fixed mixed derivatives are bounded through zero width. -/
theorem StationCellChoice.profile_bounds :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (-(1/3:ℝ)) (1/3) ∧ ∀ s : Bool,
      let f := fun q : StationCellPlace × ℝ => T.profile F s q.1 q.2
      tsupport f ⊆ Prod.snd ⁻¹' K ∧
      (∀ p ∈ stationCellRegion u y r, ∀ t, ContDiffAt ℝ ∞ f (p,t)) ∧
      ∀ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ p ∈ stationCellRegion u y r, ∀ t,
        ‖iteratedFDeriv ℝ k f (p,t)‖ ≤ C := by
  let K := ⋃ i, tsupport (F.test i)
  have hK : K ⊆ Ioo (-(1/3:ℝ)) (1/3) := iUnion_subset fun i => (F.smooth i).2
  have hClosed : IsClosed K := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hComp := isCompact_Icc.of_isClosed_subset hClosed (hK.trans Ioo_subset_Icc_self)
  refine ⟨K,hComp,hK,?_⟩
  intro s f
  have hSupport : tsupport f ⊆ Prod.snd ⁻¹' K := by
    refine closure_minimal ?_ (hClosed.preimage continuous_snd)
    intro q hq
    by_contra hn
    apply hq
    exact Finset.sum_eq_zero fun i _ =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (fun hi => hn (mem_iUnion.mpr ⟨i,hi⟩)))
  have hSmooth (p) (hp : p ∈ stationCellRegion u y r) (t : ℝ) : ContDiffAt ℝ ∞ f (p,t) := by
    obtain ⟨O,hO,hsub,hc⟩ := T.smooth
    have hBoth := stationCellMix_joint F.test (fun i => (F.smooth i).1) T.coeff hc
    have hMem := (hO.prod isOpen_univ).mem_nhds
      (show (p,t) ∈ O ×ˢ (univ : Set ℝ) from ⟨hsub hp,mem_univ _⟩)
    cases s
    · exact hBoth.1.contDiffAt hMem
    · exact hBoth.2.contDiffAt hMem
  refine ⟨hSupport,hSmooth,?_⟩
  intro k
  have hBox : IsCompact (stationCellRegion u y r) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have hCont : ContinuousOn (iteratedFDeriv ℝ k f) (stationCellRegion u y r ×ˢ K) :=
    fun p hp => ((hSmooth _ hp.1 p.2).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hBox.prod hComp).exists_bound_of_continuousOn hCont
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro p hp t
  by_cases ht : t ∈ K
  · exact (hC _ ⟨hp,ht⟩).trans (le_max_right _ _)
  have hz : iteratedFDeriv ℝ k f (p,t) = 0 := by
    by_contra h
    exact ht (hSupport (support_iteratedFDeriv_subset k h))
  rw [hz,norm_zero]
  exact le_max_left _ _

/-- The affine support and signed unit skew on every face containing
the cell. The interval measure is the literal affine coordinate. -/
theorem StationCellChoice.placed_pair {p : StationCellPlace}
    (hp : p ∈ stationCellRegion u y r) {B : ℝ} (hw : 0 < b*p.2.2)
    (hl : 0 < b*p.2.1 - b*p.2.2/3) (hr : b*p.2.1 + b*p.2.2/3 < B) :
    let f := T.placed F false p
    let g := T.placed F true p
    (∀ s, ContDiff ℝ ∞ (T.placed F s p) ∧
      tsupport (T.placed F s p) ⊆ Ioo (b*p.2.1 - b*p.2.2/3) (b*p.2.1 + b*p.2.2/3)) ∧
    -(∫ t in (0 : ℝ)..B, f t * deriv g t - deriv f t * g t) = 1 := by
  have hu (s : Bool) := stationCellMix_smooth F.test F.smooth (T.weight s p)
  refine ⟨fun s => ⟨stationCellScale_smooth _ _ (hu s).1,stationCellScale_support hw (hu s).2⟩,?_⟩
  exact (stationCellScale_skew hw hl hr (hu false).1 (hu true).1 (hu false).2 (hu true).2).trans
    (stationCellMix_skew F.test F.smooth F.skew _ (T.unit _ hp))

end QG.Scalar.Measurements.Stations
