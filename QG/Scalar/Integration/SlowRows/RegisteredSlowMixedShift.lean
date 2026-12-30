import QG.Scalar.Fields.Occupation.OccupiedMixedRow
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor

/-! Count projections on the exact one-to-two momentum plane. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields Fields.OccupiedSandwich Recognition
open ContinuousLinearMap
open private SplitPlane splitMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private mixedPullback_qmp cubicMixedInJoin cubicMixedInJoin_measurable
  cubicMixedInJoin_map_le cubicMixedOutJoin cubicMixedOutJoin_measurable
  cubicMixedOutJoin_map_le from QG.Scalar.Fields.Occupation.OccupiedMixedColumns

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem slow_mixed_count_append {d m : ℕ} {ann : Set Space3} (ha : MeasurableSet ann)
    (x : Modes d) (y : Modes m) :
    (relativeEntry_countBandNumber ann ha).value (d + m) (Removal.join x y).1 =
      (relativeEntry_countBandNumber ann ha).value d x.1 +
      (relativeEntry_countBandNumber ann ha).value m y.1 := by
  simp only [relativeEntry_countBandNumber, Removal.join, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right]

/-- The retained spectators supply the same count on both sides. The active
parent supplies one and the two daughters supply two on the supported plane. -/
theorem slow_mixed_count_intertwine {H : Hilbert} (S : Sectors H) (h : ℝ)
    (c : Constants) (cut : ShearCut) (j m : ℕ) (a : Spins 3)
    {ann : Set Space3} (ha : MeasurableSet ann)
    (hAnn : ∀ q : Space3 × Space3, cubicLabMixed c cut j (cubicMixedPlane q) a ≠ 0 →
      q.1 ∈ ann ∧ q.2 ∈ ann ∧ q.1 + q.2 ∈ ann)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hCuts : ∀ t : ℝ, 0 ≤ t → (2 + t ∈ A ↔ 1 + t ∈ B)) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    let T := cubicMixedSpinBlock (S.fock h) c cut j m a
    N.P A * T = T * N.P B := by
  intro N T
  let L := relativeEntry_countBandNumber ann ha
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u, N.P A (T v)⟫_ℂ = ⟪u, T (N.P B v)⟫_ℂ
  rw [← (N.P A).adjoint_inner_left, (N.symm A hA).adjoint_eq]
  change ⟪N.P A u, cubicMixedSpinBlock (S.fock h) c cut j m a v⟫_ℂ =
    ⟪u, cubicMixedSpinBlock (S.fock h) c cut j m a (N.P B v)⟫_ℂ
  rw [cubicMixedSpinBlock_inner, cubicMixedSpinBlock_inner]
  apply integral_congr_ae
  let inModes (p : SplitPlane × Modes m) := cubicMixedInJoin (a 2) (p.1.1 + p.1.2, p.2)
  let outModes (p : SplitPlane × Modes m) := cubicMixedOutJoin ![a 0, a 1] p
  have hOutQ : QuasiMeasurePreserving (fun p => (outModes p).1) (splitMeasure (dm m)) volume :=
    Measure.quasiMeasurePreserving_fst.comp
      (mixedPullback_qmp (cubicMixedOutJoin_measurable _) (cubicMixedOutJoin_map_le _))
  have hInQ : QuasiMeasurePreserving (fun p => (inModes p).1) (splitMeasure (dm m)) volume :=
    Measure.quasiMeasurePreserving_fst.comp
      ((mixedPullback_qmp (cubicMixedInJoin_measurable _) (cubicMixedInJoin_map_le _)).comp
        (splitIncident_quasiPreserving (dm m)))
  filter_upwards [hOutQ.ae (L.spectral_event S A hA (2 + m) u),
    hInQ.ae (L.spectral_event S B hB (1 + m) v)] with p hu hv
  by_cases hk : cubicLabMixed c cut j (cubicMixedPlane p.1) a = 0
  · simp only [hk, mul_zero, zero_mul]
  obtain ⟨h₁, h₂, h₃⟩ := hAnn p.1 hk
  let t := L.value m p.2.1
  have ht : 0 ≤ t := by
    change 0 ≤ ∑ i : Fin m, if p.2.1 i ∈ ann then (1 : ℝ) else 0
    exact Finset.sum_nonneg fun i _ => by split <;> norm_num
  have hOut : L.value (2 + m) (outModes p).1 = 2 + t := by
    change L.value (2 + m) (Removal.join (![p.1.1, p.1.2], ![a 0, a 1]) p.2).1 = _
    rw [slow_mixed_count_append ha]
    change (∑ i : Fin 2, if ![p.1.1, p.1.2] i ∈ ann then (1 : ℝ) else 0) + t = 2 + t
    rw [Fin.sum_univ_two]
    change ((if p.1.1 ∈ ann then (1 : ℝ) else 0) + (if p.1.2 ∈ ann then 1 else 0)) + t = _
    rw [ite_eq_left h₁, ite_eq_left h₂, one_add_one_eq_two]
  have hIn : L.value (1 + m) (inModes p).1 = 1 + t := by
    change L.value (1 + m) (Removal.join (fun _ => p.1.1 + p.1.2, fun _ => a 2) p.2).1 = _
    rw [slow_mixed_count_append ha]
    simp only [L, relativeEntry_countBandNumber, Fin.sum_univ_one, ite_eq_left h₃, t]
  have hevent : L.value (2 + m) (outModes p).1 ∈ A ↔ L.value (1 + m) (inModes p).1 ∈ B := by
    rw [hOut, hIn]
    exact hCuts t ht
  change S.wave (2 + m) (N.P A u) (outModes p).1 =
    (if L.value (2 + m) (outModes p).1 ∈ A then S.wave (2 + m) u (outModes p).1 else 0) at hu
  change S.wave (1 + m) (N.P B v) (inModes p).1 =
    (if L.value (1 + m) (inModes p).1 ∈ B then S.wave (1 + m) v (inModes p).1 else 0) at hv
  simp only [raw, Sectors.fock]
  erw [hu, hv]
  by_cases hmem : L.value (2 + m) (outModes p).1 ∈ A
  · rw [ite_eq_left hmem, ite_eq_left (hevent.mp hmem)]
    rfl
  · simp only [ite_eq_right hmem, ite_eq_right (mt hevent.mpr hmem), Pi.zero_apply,
      mul_zero, map_zero, zero_mul]

end QG.Scalar.Integration.RegisteredSplitting
