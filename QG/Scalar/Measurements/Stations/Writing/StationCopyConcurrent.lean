import QG.Scalar.Fields.Reconstruction.StrongSourceODE
import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

/-! Finite concurrent evolution for generators commuting across distinct copies. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open private skewODE_unique from QG.Scalar.Fields.Reconstruction.StrongSourceODE
open private response_moving_clock_deriv from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

set_option autoImplicit false

theorem stationCopyConcurrent {H : Hilbert} {ι : Type} (l : List ι) (hl : l.Nodup)
    (G : ι → ℝ → Op H) (U : ι → ℝ → Unitary H H) (V : ℝ → Unitary H H) (a : ℝ)
    (hg : ∀ i s, (G i s).adjoint = -G i s)
    (hc : ∀ i j, i ≠ j → ∀ s t, Commute (G i s) (G j t))
    (hu : ∀ i v, U i a v = v) (hv : ∀ v, V a v = v)
    (hU : ∀ i s v, HasDerivAt (fun t => U i t v) (G i s (U i s v)) s)
    (hV : ∀ s v, HasDerivAt (fun t => V t v) ((l.map (fun i => G i s)).sum (V s v)) s) :
    ∀ t, unitaryOp (V t) = (l.map (fun i => unitaryOp (U i t))).prod := by
  let P (m : List ι) (s : ℝ) := (m.map fun i => unitaryOp (U i s)).prod
  let S (m : List ι) (s : ℝ) := (m.map fun i => G i s).sum
  have hComm (i j : ι) (hij : i ≠ j) (s t : ℝ) :
      Commute (unitaryOp (U i s)) (G j t) := by
    apply ContinuousLinearMap.ext
    intro v
    change U i s (G j t v) = G j t (U i s v)
    have hRight (q : ℝ) :
        HasDerivAt (fun r => G j t (U i r v)) (G i q (G j t (U i q v))) q := by
      have hSwap : G j t (G i q (U i q v)) = G i q (G j t (U i q v)) :=
        DFunLike.congr_fun (hc i j hij q t).symm.eq _
      rw [← hSwap]
      exact ((G j t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt q (hU i q v)
    exact congrFun (skewODE_unique (hg i) (fun q => hU i q (G j t v)) hRight
      (by rw [hu, hu])) s
  have hInit (m : List ι) (v : H.E) : P m a v = v := by
    induction m with
    | nil => rfl
    | cons i m ih =>
      change U i a (P m a v) = v
      rw [ih, hu]
  have hSkew (m : List ι) (s : ℝ) : (S m s).adjoint = -S m s := by
    induction m with
    | nil => simp [S]
    | cons i m ih =>
      change (G i s + S m s).adjoint = -(G i s + S m s)
      rw [map_add, hg, ih, neg_add]
  have hDeriv (m : List ι) (hm : m.Nodup) (s : ℝ) (v : H.E) :
      HasDerivAt (fun t => P m t v) (S m s (P m s v)) s := by
    induction m with
    | nil =>
      change HasDerivAt (fun _ : ℝ => v) ((0 : Op H) v) s
      simpa only [zero_apply] using hasDerivAt_const s v
    | cons i m ih =>
      obtain ⟨hi, hm⟩ := List.nodup_cons.mp hm
      have hSum : Commute (unitaryOp (U i s)) (S m s) := by
        apply Commute.list_sum_right
        intro B hB
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
        exact hComm i j (fun h => hi (h.symm ▸ hj)) s s
      have hSwap : U i s (S m s (P m s v)) = S m s (U i s (P m s v)) :=
        DFunLike.congr_fun hSum.eq _
      have hd := response_moving_clock_deriv (U i) (fun z => (hU i s z).continuousAt)
        (ih hm) (hU i s (P m s v))
      change HasDerivAt (fun t => U i t (P m t v))
        ((G i s + S m s) (U i s (P m s v))) s
      simpa only [add_apply, hSwap] using hd
  intro t
  apply ContinuousLinearMap.ext
  intro v
  exact congrFun (skewODE_unique (hSkew l) (fun s => hV s v) (fun s => hDeriv l hl s v)
    ((hv v).trans (hInit l v).symm)) t

end QG.Scalar.Measurements.Stations
