import QG.Scalar.Scattering.Transport.FieldCutSequence

/-! At fixed free energy, only a finite set of physical settings can
contribute. Disjoint momentum supports are unnecessary in this case. -/

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

variable {c : Constants} {x : Realized c} {T : Op x.H}

/-- Recover the full test from cut actions on all integer energy bands. -/
theorem FieldCutAction.of_energy
    (h : ∀ L : ℕ, FieldCutAction x (x.F.energy.P (Iic (L:ℝ)) * T)) :
    FieldCutAction x T := by
  intro v hv g k s
  let E (q : Shell k) := (freeTotal c.hbar q).1
  let D (L : ℕ) := E ⁻¹' Iic (L:ℝ)
  have hD (L : ℕ) : MeasurableSet (D L) :=
    (measurable_fst.comp ((ShellObservable.charge c.hbar).measurable k)) measurableSet_Iic
  refine FieldCutTest.of_cover D hD (fun j => (x.F.valid k (T (v j))).1 s)
    (fieldCut_bound (fieldCut_bound_op T hv) s)
    (fun _ => ae_of_all _ fun q _ => exists_nat_ge (E q)) ?_
  intro L
  refine (h L v hv g k s).congr fun j => ?_
  filter_upwards [energy_wave x (measurableSet_Iic (a := (L:ℝ))) k (T (v j))] with q hq
  change x.F.wave k (x.F.energy.P _ (T (v j))) q s = _
  by_cases he : (freeTotal c.hbar q).1 ∈ Iic (L:ℝ) <;> simp [hq, D, E, he]

private theorem fieldCutProjection_of_orthogonal {S : Set x.H.E} {v : x.H.E}
    (h : ∀ w ∈ S, ⟪w,v⟫_ℂ = 0) :
    (Submodule.span ℂ S).topologicalClosure.starProjection v = 0 := by
  have hs : Submodule.span ℂ S ≤ (Submodule.span ℂ {v})ᗮ :=
    Submodule.span_le.mpr fun w hw =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h w hw)
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  exact fun _ hw => Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    (closure_minimal hs (Submodule.isClosed_orthogonal _) hw)

theorem FieldCutAction.sum {ι : Type*} {A : ι → Op x.H} (I : Finset ι)
    (h : ∀ i ∈ I, FieldCutAction x (A i)) : FieldCutAction x (∑ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ _ => FieldCutSequence.zero
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i I)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- On each band, project to the finitely many remaining closed spans
before testing. The cut itself need not reduce the spans. -/
theorem FieldCutAction.of_locallyFinite {ι : Type*} (S : ι → Set x.H.E)
    (ha : Pairwise fun i j => ∀ u ∈ S i, ∀ v ∈ S j, ⟪u,v⟫_ℂ = 0)
    (hLocal : ∀ L : ℕ, ∃ I : Finset ι, ∀ i ∉ I, ∀ u ∈ S i, x.F.energy.P (Iic (L:ℝ)) u = 0)
    (hTest : ∀ i, ∀ v : ℕ → x.H.E, (∃ C : ℝ, ∀ j, ‖v j‖ ≤ C) →
      (∀ j, v j ∈ closure (Submodule.span ℂ (S i) : Set x.H.E)) → FieldCutSequence x v)
    (hT : ∀ v, T v ∈ closure (Submodule.span ℂ (⋃ i, S i) : Set x.H.E)) :
    FieldCutAction x T := by
  classical
  let P (i : ι) : Op x.H := (Submodule.span ℂ (S i)).topologicalClosure.starProjection
  have hp (i : ι) : FieldCutAction x (P i) :=
    fun v hv => hTest i _ (fieldCut_bound_op (P i) hv)
      (fun j => (Submodule.span ℂ (S i)).topologicalClosure.starProjection_apply_mem _)
  apply FieldCutAction.of_energy
  intro L
  let E := x.F.energy.P (Iic (L:ℝ))
  obtain ⟨I,hI⟩ := hLocal L
  let A : Op x.H := ∑ i ∈ I, P i
  have hK : Submodule.span ℂ (⋃ i, S i) ≤ (E - E * A).ker := by
    apply Submodule.span_le.mpr
    intro u hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    change E u - E (A u) = 0
    have hzero (j : ι) (hne : j ≠ i) : P j u = 0 :=
      fieldCutProjection_of_orthogonal fun w hw => ha hne w hw u hi
    rw [show A u = ∑ j ∈ I, P j u from sum_apply _ _ _]
    by_cases h : i ∈ I
    · rw [Finset.sum_eq_single_of_mem i h (fun j _ hj => hzero j hj),
        show P i u = u from Submodule.starProjection_eq_self_iff.mpr
          (subset_closure (Submodule.subset_span hi)), sub_self]
    · rw [Finset.sum_eq_zero (fun j hj => hzero j (by rintro rfl; contradiction)),
        map_zero, hI i h u hi, sub_self]
  have hEq : E * T = E * (A * T) := by
    apply ContinuousLinearMap.ext
    intro v
    exact sub_eq_zero.mp (show (E - E * A) (T v) = 0 from
      closure_minimal hK (E - E * A).isClosed_ker (hT v))
  have hA : FieldCutAction x A := FieldCutAction.sum I fun i _ => hp i
  rw [hEq]
  exact fun v hv => (hA.mul T v hv).energyCut measurableSet_Iic

end QG.Scalar.Scattering
