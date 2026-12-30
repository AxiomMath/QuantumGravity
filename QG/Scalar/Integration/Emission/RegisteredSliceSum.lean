import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockFactor

/-! Strong assembly of the positive slice outputs on the original clock. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped BigOperators Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH
open private projection_norm_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction

set_option autoImplicit false

/-- Orthogonal slice outputs dominated by their disjoint spectral cuts sum
strongly, with the original positive projection as the pointwise bound. -/
theorem exists_sliceSum {H : Hilbert} {ι : Type} (s : ι → ScalarModel.BH.IdleLaw.Setting)
    (hin : Function.Injective s) (R : Spectral H QG.Scalar.Microscopic.PhysicalClockFactor.Label)
    (P : Op H) (hp : Body.project P) (Y : ι → Op H)
    (hle : ∀ k v, ‖Y k v‖ ≤ ‖R.P ({s k} ×ˢ Set.univ) (P v)‖)
    (apart : Pairwise fun k l => ∀ u v, ⟪Y k u, Y l v⟫_ℂ = 0) :
    ∃ T : Op H, ∀ v, HasSum (fun k => Y k v) (T v) ∧ ‖T v‖ ≤ ‖P v‖ := by
  let G (k : ι) : Set QG.Scalar.Microscopic.PhysicalClockFactor.Label := {s k} ×ˢ univ
  have hG (k : ι) : MeasurableSet (G k) := (measurableSet_singleton _).prod MeasurableSet.univ
  have hDisjoint : Pairwise (fun k l => Disjoint (G k) (G l)) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    rintro a ⟨hk, _⟩ ⟨hl, _⟩
    exact hkl (hin ((mem_singleton_iff.mp hk).symm.trans (mem_singleton_iff.mp hl)))
  have hSquares (v : H.E) (F : Finset ι) : (∑ k ∈ F, ‖Y k v‖ ^ 2) ≤ ‖P v‖ ^ 2 := by
    let : IsFiniteMeasure (R.law (P v)) := R.finite (P v)
    have hMass : (∑ k ∈ F, (R.law (P v)).real (G k)) ≤ (R.law (P v)).real univ :=
      sum_measureReal_le_measureReal_univ (fun k _ => hG k) (fun _ _ _ _ hkl => hDisjoint hkl)
    rw [R.mass (P v) univ MeasurableSet.univ, R.unit, one_apply_eq_self] at hMass
    refine (Finset.sum_le_sum (fun k _ => ?_)).trans hMass
    rw [R.mass (P v) (G k) (hG k)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hle k v) 2
  have hRanges : OrthogonalFamily ℂ (fun k => (Y k).range)
      (fun k => (Y k).range.subtypeₗᵢ) := by
    intro k l hkl u v
    obtain ⟨a, ha⟩ := u.property
    obtain ⟨b, hb⟩ := v.property
    change ⟪(u : H.E), (v : H.E)⟫_ℂ = 0
    rw [← ha, ← hb]
    exact apart hkl a b
  let u (v : H.E) (k : ι) : (Y k).range := ⟨Y k v, ⟨v, rfl⟩⟩
  have hSum (v : H.E) : HasSum (fun k => Y k v) (∑' k, Y k v) :=
    ((hRanges.summable_iff_norm_sq_summable (u v)).mpr
      (summable_of_sum_le (fun _ => sq_nonneg _) (hSquares v))).hasSum
  have hBound (v : H.E) : ‖∑' k, Y k v‖ ≤ ‖P v‖ := by
    refine le_of_tendsto (hSum v).norm (Eventually.of_forall fun F => ?_)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (hRanges.norm_sum (u v) F).trans_le (hSquares v F)
  let L : H.E →ₗ[ℂ] H.E :=
    { toFun := fun v => ∑' k, Y k v
      map_add' := fun v w =>
        (hSum (v + w)).unique (((hSum v).add (hSum w)).congr_fun (fun k => (Y k).map_add v w))
      map_smul' := fun a v =>
        (hSum (a • v)).unique (((hSum v).const_smul a).congr_fun (fun k => (Y k).map_smul a v)) }
  let T : Op H := L.mkContinuous 1 (fun v => by
    rw [one_mul]
    exact (hBound v).trans (projection_norm_le P hp v))
  exact ⟨T, fun v => ⟨hSum v, hBound v⟩⟩

end QG.Scalar.Integration.RegisteredEmission
