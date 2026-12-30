import QG.Scalar.Measurements.Stations.Cells.StationCellJetBounds
import QG.Scalar.Measurements.Stations.Cells.StationCellRadial

/-! Uniform estimates for each physical row of the paired affine grid. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Canonical.StationPlacement

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {C : StationCellCore} {U : Set StationCellPoint} {G b y r : ℝ}
  {u : ℝ × ℝ} {n d : ℕ} {B : StationCellBasis n} {I : Band}
  (T : StationCellChoice (stationCellMatrix d C.wave B) U G b u y r)

/-- The zeroth jet reads the physical affine row for all members of
the family. The conformal coordinate and the time derivatives of its
potential refer to the same point. -/
theorem StationCellChoice.row_jets (h : C.Analytic U)
    (hI : StationCellPatch b y r I) {w : ℝ} (hw : 0 < w) :
    ∃ A : Fin (d+1) → ℕ → ℝ, (∀ j l, 0 < A j l) ∧
    ∀ {N : ℕ}, 0 < N → ∀ θ ∈ Metric.closedBall u r, ∀ J : Cell,
      J.range ⊆ I.range → J.upper - J.lower = w * (b/N) →
    ∀ v : Bool → ℝ, (v false)^2 + (v true)^2 = 1 → ∀ m ≥ (0:ℝ),
      let q := stationCellCoord b θ J
      let p := stationCellParam G b q
      let f := fun ξ => v false * T.profile B false q ξ + v true * T.profile B true q ξ
      ∃ F, StationCellJets C p f (m*(m+1)) d F ∧
        (∀ ξ ∈ StationCellInterval, F 0 (C.coordinate p ξ) =
          T.row B θ J v (J.center + (J.upper - J.lower)*ξ)) ∧
        ∀ j : Fin (d+1), ∀ l x, |iteratedDeriv l (F j.val) x| ≤
          A j l * (N:ℝ)^(j.val+l) * (1+m/N)^(2*j.val) := by
  let K := stationCellParam G b '' stationCellRegion u y r
  have hRegion : IsCompact (stationCellRegion u y r) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have hK : IsCompact K := hRegion.image (show Continuous (stationCellParam G b) by
    unfold stationCellParam
    fun_prop)
  choose A hA hBound using fun (j : Fin (d+1)) (l : ℕ) =>
    h.jet_bound hK T.inside.image_subset B hw (Nat.le_of_lt_succ j.isLt) l
  refine ⟨A,hA,?_⟩
  intro N hN θ hθ J hJ hJw v hv m hm q p f
  have hq : q ∈ stationCellRegion u y r := hI.coord hθ hJ
  have hp := T.inside hq
  have hk : p ∈ K := mem_image_of_mem _ hq
  have hw' : p.2 = w/N := by
    change (J.upper-J.lower)/b = _
    rw [hJw]
    field_simp [hI.positive.ne']
  have ht : 0 < p.2 := hw'.symm ▸ div_pos hw (Nat.cast_pos.mpr hN)
  let a := fun i => v false * T.coeff q i + v true * stationCellQuarter (T.coeff q) i
  have ha : (∑ i, (a i)^2) = 1 := stationCellQuarter_norm _ (T.unit q hq) hv
  have ha' : (stationCellMatrix d C.wave B p).mulVec a = 0 := T.combine hq _ _
  have hM := (h.wave d).cancel B hp ha'
  obtain ⟨hf,hs⟩ := stationCellMix_smooth B.test B.smooth a
  obtain ⟨F,hF⟩ := h.jets hp ht hf hs hM (m*(m+1))
  have he : stationCellMix B.test a = f := by
    funext ξ
    change stationCellMix B.test a ξ = v false * stationCellMix B.test (T.coeff q) ξ +
      v true * stationCellMix B.test (stationCellQuarter (T.coeff q)) ξ
    simp only [stationCellMix, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [a]; ring
  refine ⟨F,he ▸ hF,?_,fun j l => hBound j l hN p hk hw' a ha ha' m hm F hF⟩
  intro ξ hξ
  have hc : b*q.2.1 = J.center := mul_div_cancel₀ _ hI.positive.ne'
  have ht' : b*q.2.2 = J.upper-J.lower := mul_div_cancel₀ _ hI.positive.ne'
  have hPos := sub_pos.mpr (J.ordered.1.trans J.ordered.2)
  rw [hF.trace ξ hξ,he]
  change f ξ = f ((J.center + (J.upper - J.lower)*ξ - b*q.2.1)/(b*q.2.2))
  rw [hc,ht',add_sub_cancel_left,mul_div_cancel_left₀ _ hPos.ne']

end QG.Scalar.Measurements.Stations
