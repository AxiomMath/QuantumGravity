import QG.Scalar.Measurements.Stations.Writing.StationCopyDrive
import QG.Scalar.Measurements.Stations.Writing.StationCopySeparate
import QG.Scalar.Measurements.Stations.Writing.StationCopyConcurrent

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι α : Type}
    {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)] {K Y : Hilbert}

/-- The evolution of distinct copied drives factors into their installed evolutions. -/
theorem StationCopies.evolution [Fintype α] (P : StationCopies x Z) (R : Split x.H K Y)
    (row : α → ι) (hr : Function.Injective row) (G : α → ℝ → Op Y) (M : α → ℝ)
    (ha : ∀ i s, (G i s).adjoint = -G i s) (hb : ∀ i s, ‖G i s‖ ≤ M i)
    (hc : ∀ i v, Continuous (fun s => G i s v))
    (he : ∀ i j, i ≠ j → ∀ s t (T : Op Y), (∀ X, Commute T (R.left.pull X)) →
      (∀ E, Commute (G j t) (R.right.pull E) → Commute T (R.right.pull E)) →
      Commute (G i s) T)
    (a : ℝ) (V : ℝ → Unitary Y Y) (hv : ∀ v, V a v = v)
    (hV : ∀ s v, HasDerivAt (fun t => V t v)
      (stationCopyDrive R (P.own ∘ row) (fun i => G i s) (V s v)) s) :
    ∃ U : α → ℝ → Unitary Y Y, (∀ i v, U i a v = v) ∧
      (∀ i s v, HasDerivAt (fun t => U i t v) (G i s (U i s v)) s) ∧
      ∀ t, unitaryOp (V t) = (Finset.univ.toList.map
        (fun i => ((P.own (row i)).install R).left.pull (unitaryOp (U i t)))).prod := by
  have hM (i : α) : 0 ≤ M i := (norm_nonneg (G i a)).trans (hb i a)
  have hOriginal (i : α) := Fields.exists_strongUnitaryEvolution (G i) (ha i) (hc i)
    (fun _ _ => ⟨⟨M i, hM i⟩, fun s _ => hb i s⟩) a
  choose U hUa hU using hOriginal
  refine ⟨U, hUa, hU, ?_⟩
  let J (i : α) := (P.own (row i)).install R
  let F (i : α) (s : ℝ) := (J i).left.pull (G i s)
  let W (i : α) (s : ℝ) := stationPrefixIdleLift (J i) (U i s)
  have hFa (i : α) (s : ℝ) : (F i s).adjoint = -F i s :=
    (pullAdjoint (J i).left.toOperation _).symm.trans (by rw [ha, map_neg])
  have hComm (i j : α) (hij : i ≠ j) (s t : ℝ) : Commute (F i s) (F j t) :=
    P.independent R (fun h => hij (hr h)) (G i s) (G j t) (he i j hij s t)
  have hWa (i : α) (v : Y.E) : W i a v = v := by
    have hOne : unitaryOp (U i a) = 1 := ContinuousLinearMap.ext (hUa i)
    have hLift : unitaryOp (W i a) = 1 := by
      change unitaryOp (stationPrefixIdleLift (J i) (U i a)) = 1
      rw [stationPrefixIdleLift_op, hOne, (J i).left.total]
    exact DFunLike.congr_fun hLift v
  have hW (i : α) (s : ℝ) (v : Y.E) :
      HasDerivAt (fun t => W i t v) (F i s (W i s v)) s :=
    (stationCopyDerivative (J i) (U i) (G i) (hM i) (hb i) (hU i)).2 s v
  have hList (s : ℝ) (v : Y.E) :
      HasDerivAt (fun t => V t v)
        (((Finset.univ : Finset α).toList.map (fun i => F i s)).sum (V s v)) s := by
    simpa only [Finset.sum_map_toList, F, J, stationCopyDrive, Function.comp_apply] using hV s v
  simpa only [W, J, stationPrefixIdleLift_op] using
    stationCopyConcurrent Finset.univ.toList (Finset.nodup_toList _) F W V a
      hFa hComm hWa hv hW hList

end QG.Scalar.Measurements.Stations
