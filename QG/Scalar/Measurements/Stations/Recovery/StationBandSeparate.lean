import QG.Scalar.Measurements.Stations.Recovery.StationBandMarginal
import QG.Scalar.Measurements.Stations.Writing.StationEquipmentSum

/-! Equipment separation for the actual stationary band solutions. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open scoped InnerProductSpace

/-- A fixed operator commuting with every generator commutes with the unitary path. -/
theorem StationSolution.commutes {Y : Hilbert} {G : ℝ → Op Y} {a : ℝ}
    {V : ℝ → Unitary Y Y} (h : StationSolution G a V)
    (T : Op Y) (hc : ∀ s, Commute (G s) T) (t : ℝ) :
    Commute (unitaryOp (V t)) T := by
  have hSkew (s : ℝ) (u v : Y.E) : ⟪u, G s v⟫_ℂ + ⟪G s u, v⟫_ℂ = 0 := by
    obtain ⟨p, rfl⟩ := (V s).surjective u
    obtain ⟨q, rfl⟩ := (V s).surjective v
    have hConst : HasDerivAt (fun r => ⟪V r p, V r q⟫_ℂ) 0 s :=
      (hasDerivAt_const s ⟪p, q⟫_ℂ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => (V r).inner_map_map p q)
    exact ((h.2 s p).inner ℂ (h.2 s q)).unique hConst
  have hPair (p q : Y.E) : ⟪V t p, T (V t q)⟫_ℂ = ⟪p, T q⟫_ℂ := by
    have hZero (s : ℝ) : HasDerivAt (fun r => ⟪V r p, T (V r q)⟫_ℂ) 0 s := by
      have hApply := DFunLike.congr_fun (hc s).eq (V s q)
      change G s (T (V s q)) = T (G s (V s q)) at hApply
      have hColumn : HasDerivAt (fun r => T (V r q)) (G s (T (V s q))) s := by
        rw [hApply]
        exact (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (h.2 s q)
      simpa only [hSkew s (V s p) (T (V s q))] using (h.2 s p).inner ℂ hColumn
    have hConst := is_const_of_deriv_eq_zero (fun s => (hZero s).differentiableAt)
      (fun s => (hZero s).deriv) t a
    simpa only [h.1 p, h.1 q] using hConst
  apply ContinuousLinearMap.ext
  intro q
  change V t (T q) = T (V t q)
  apply ext_inner_left ℂ
  intro z
  obtain ⟨p, rfl⟩ := (V t).surjective z
  rw [(V t).inner_map_map p (T q), hPair p q]

/-- Generator separation passes to the reader-writer product on each band. -/
theorem stationBandSeparate {H K Y : Hilbert} (R : Split H K Y) (o : H.E) (ho : ‖o‖ = 1)
    {G F G' F' : ℝ → Op Y} {a b : ℝ} {V W V' W' : ℝ → Unitary Y Y}
    (hV : StationSolution G a V) (hW : StationSolution F b W)
    (hV' : StationSolution G' a V') (hW' : StationSolution F' b W')
    (hGG : ∀ s t, StationEquipmentApart R (G s) (G' t))
    (hGF : ∀ s t, StationEquipmentApart R (G s) (F' t))
    (hFG : ∀ s t, StationEquipmentApart R (F s) (G' t))
    (hFF : ∀ s t, StationEquipmentApart R (F s) (F' t)) (t u : ℝ) :
    StationEquipmentApart R (unitaryOp (W u) * unitaryOp (V t))
      (unitaryOp (W' u) * unitaryOp (V' t)) := by
  have product_left {G₁ F₁ : ℝ → Op Y} {V₁ W₁ : ℝ → Unitary Y Y} {A : Op Y}
      (hV₁ : StationSolution G₁ a V₁) (hW₁ : StationSolution F₁ b W₁)
      (hG₁ : ∀ s, StationEquipmentApart R (G₁ s) A)
      (hF₁ : ∀ s, StationEquipmentApart R (F₁ s) A) :
      StationEquipmentApart R (unitaryOp (W₁ u) * unitaryOp (V₁ t)) A := by
    intro T hT hTest
    exact (hW₁.commutes T (fun s => hF₁ s T hT hTest) u).mul_left
      (hV₁.commutes T (fun s => hG₁ s T hT hTest) t)
  have hG' (s : ℝ) : StationEquipmentApart R (G' s) (unitaryOp (W u) * unitaryOp (V t)) :=
    (product_left hV hW (fun r => hGG r s) (fun r => hFG r s)).symm o ho
  have hF' (s : ℝ) : StationEquipmentApart R (F' s) (unitaryOp (W u) * unitaryOp (V t)) :=
    (product_left hV hW (fun r => hGF r s) (fun r => hFF r s)).symm o ho
  exact (product_left hV' hW' hG' hF').symm o ho

end QG.Scalar.Measurements.Stations
