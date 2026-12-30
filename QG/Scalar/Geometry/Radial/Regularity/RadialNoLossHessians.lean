import QG.Scalar.Geometry.Radial.Regularity.RadialNoLossSelectedSources

/-! Recover the highest auxiliary Hessian jets from the differentiated
scalar and longitudinal equations on the selected branch. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.NoLoss
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Scalar.Geometry.Dirichlet.HighScalar (RateRay RateJets)
open private radial_word_partialD from QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice
open private spatialDerivative_append_word from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem hessian_jet_price {m : ℕ} {N D B : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hB : 0 ≤ B) {f : Function3} (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (hLow : ∀ l : List Axis, 0 < l.length → l.length ≤ m+1 →
      MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ D*N)
    (i j : Axis)
    (hTop : ∀ l : List Axis, l.length = m →
      MemLp (spatialDerivative f (i :: j :: l)) 2 volume ∧
        lpNorm (spatialDerivative f (i :: j :: l)) 2 volume ≤ B*N) :
    RateJets m ((D+B)*N) (partialD (partialD f j) i) := by
  refine ⟨spatial_smooth hf [i,j], fun l hl => ?_⟩
  by_cases hlt : l.length < m
  · obtain ⟨hMem,hPrice⟩ := hLow (l ++ [i,j]) (by simp) (by simp; omega)
    have he : spatialDerivative (partialD (partialD f j) i) l = spatialDerivative f (l ++ [i,j]) :=
      spatialDerivative_append_word f [i,j] l
    rw [he]
    exact ⟨hMem, hPrice.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hN)⟩
  · obtain ⟨hMem,hPrice⟩ := hTop l (by omega)
    rw [radial_word_partialD (fun n => partialD_smooth (hf (n+1)) j), radial_word_partialD hf]
    exact ⟨hMem,hPrice.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) hN)⟩

theorem selected_scalar_hessian_price (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ}
    (hm : 6 ≤ m) (b : Bool) (i j : Axis) :
    ∃ B ≥ 0, ∀ r : SelectedScalarDirection A K C,
      RateJets m (B * weight m r)
        (partialD (partialD (auxiliarySlot (nativeAuxiliaryIncrement r.v) (b,none)) j) i) := by
  obtain ⟨B,hB,hSource⟩ := selected_scalar_lap_price (A := A) (C := C) hK hC hm b
  obtain ⟨D,hD,hGradient⟩ := continuation_selected_tangent_high_gradient_jets A hK m hm
  refine ⟨D+B, add_nonneg hD hB, fun r => ?_⟩
  have hv (q : AuxiliarySlot) (x : Space3) := r.jet q [] (by simp) x
  let f := auxiliarySlot (nativeAuxiliaryIncrement r.v) (b,none)
  have hf := continuation_selected_tangent_smooth A r.t r.w r.hw r.v hv (b,none)
  have hLow := hGradient r.t r.ht r.w r.hw r.v hv (b,none)
  refine hessian_jet_price (weight_nonneg m r) hD hB hf hLow i j fun l hl => ?_
  have ht := radial_scalar_top_word_price m f hf (fun _ => by omega)
    (fun a ha ha' => (hLow a ha ha').1)
    (fun a ha => ((hSource r).bound a ha.le).1) i j l hl
  exact ⟨ht.1, ht.2.trans ((hSource r).bound l hl.le).2⟩

theorem selected_vector_hessian_price (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ}
    (hm : 6 ≤ m) (k i j : Axis) :
    ∃ B ≥ 0, ∀ r : SelectedScalarDirection A K C,
      RateJets m (B * weight m r)
        (partialD (partialD (auxiliarySlot (nativeAuxiliaryIncrement r.v) (false,some k)) j) i) := by
  choose B hB hSource using fun a => selected_vector_lap_price (A := A) (C := C) hK hC hm a
  obtain ⟨D,hD,hGradient⟩ := continuation_selected_tangent_high_gradient_jets A hK m hm
  let F := ∑ a, B a
  have hF : 0 ≤ F := Finset.sum_nonneg (fun a _ => hB a)
  refine ⟨D+F, add_nonneg hD hF, fun r => ?_⟩
  have hv (q : AuxiliarySlot) (x : Space3) := r.jet q [] (by simp) x
  let Y := (nativeAuxiliaryIncrement r.v).1.2
  have hY (a : Axis) := continuation_selected_tangent_smooth A r.t r.w r.hw r.v hv (false,some a)
  have hLow (a : Axis) := hGradient r.t r.ht r.w r.hw r.v hv (false,some a)
  refine hessian_jet_price (weight_nonneg m r) hD hF (hY k) (hLow k) i j fun l hl => ?_
  have ht := radial_vector_top_word_price m Y hY (fun _ => by omega)
    (fun a u hu hu' => (hLow a u hu hu').1)
    (fun a u hu => ((hSource a r).bound u hu.le).1) i j k l hl
  exact ⟨ht.1, ht.2.trans (by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => ((hSource a r).bound l hl.le).2)⟩

theorem aux_second_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m)
    (q : AuxiliarySlot) (hq : q.2.isNone ∨ q.1 = false) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => partialD (partialD (auxiliarySlot (r.aux s) q) j) i) := by
  have h (r : SelectedScalarDirection A K C) (x : Space3) := r.jet q [i,j] (by simp) x
  obtain ⟨B,hB,hCentre⟩ := HighScalar.BaseRate.of_rate (HighScalar.aux_second_ray (A := A) (C := C) hK hm q i j)
  have hPrice : ∃ D ≥ 0, ∀ r : SelectedScalarDirection A K C,
      RateJets m (D * weight m r) (partialD (partialD (auxiliarySlot (nativeAuxiliaryIncrement r.v) q) j) i) := by
    rcases q with ⟨b, _ | k⟩
    · exact selected_scalar_hessian_price hK hC hm b i j
    · have hb : b = false := by simpa using hq
      subst b
      exact selected_vector_hessian_price hK hC hm k i j
  obtain ⟨D,hD,hPrice⟩ := hPrice
  refine ⟨max B D,hB.trans (le_max_left _ _), _, fun r => ⟨h r, (hCentre r).1.mono (le_max_left _ _),
    (hCentre r).2.mono (le_max_left _ _), (hPrice r).mono ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_nonneg m r)

end QG.Scalar.Geometry.Dirichlet.HighScalar.NoLoss
