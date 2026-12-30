import QG.Scalar.Geometry.Dirichlet.PerturbKernel
import QG.Canonical.RegularPoint

/-! Regularity before imposing the critical equations. Adapted from the
private regularity argument in QG.Canonical.RegularPoint. -/

noncomputable section
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical.Energy

theorem mem_auxFields_iff {f : Function3} {a : Aux} :
    f ∈ auxFields a ↔ ∃ i : AuxiliarySlot, f = auxiliarySlot a i := by
  refine ⟨fun hf => ?_, by rintro ⟨i, rfl⟩; exact auxiliarySlot_mem a i⟩
  simp only [auxFields, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_ofFn] at hf
  rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact ⟨(false, none), rfl⟩
  · exact ⟨(true, none), rfl⟩
  · exact ⟨(false, some i), rfl⟩
  · exact ⟨(true, some i), rfl⟩

theorem auxiliarySlot_plane (a v w : Aux) (t s : ℝ) (i : AuxiliarySlot) :
    auxiliarySlot (a + t • v + s • w) i =
      auxiliarySlot a i + t • auxiliarySlot v i + s • auxiliarySlot w i := by
  rcases i with ⟨(_ | _), (_ | i)⟩ <;> rfl

theorem regularPoint_of_contDiff_two_fields {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hm : ∀ x, (spatialMetric c y a x).PosDef ∧ 0 < 1 + a.2.1 x) :
    RegularPoint c y a := by
  have hu : ContDiff ℝ 2 a.1.1 := ha _ (by simp [auxFields])
  refine
    { metric := ?_
      positive := fun x => (hm x).1
      momentum := ?_
      symmetric := ?_
      u := hu
      n := (ha _ (by simp [auxFields])).of_le (by norm_num)
      lapse := fun x => (hm x).2
      v := fun i => (ha _ (auxiliarySlot_mem a (true, some i))).of_le (by norm_num) }
  · intro i j
    simp only [Fields.metric, data, potentials, Matrix.of_apply]
    exact ((contDiff_const.add hu).mul contDiff_const).add
      (contDiff_const.mul (position_smooth hy (tt i j)))
  · intro i j
    have hD (k l : Axis) : ContDiff ℝ 1 (partialD (a.1.2 k) l) :=
      partialD_smooth (m := 1) (ha _ (auxiliarySlot_mem a (false, some k))) l
    simp only [Fields.momentum, data, potentials, Matrix.of_apply]
    have hvelocity := (velocity_smooth hy (tt i j)).div_const c.kappa
    exact ((hvelocity.add (hD j i)).add (hD i j)).sub
      (contDiff_const.mul (ContDiff.sum fun k _ => hD k k))
  · intro x
    apply Matrix.IsSymm.ext
    intro i j
    simp only [Fields.momentum, data, potentials, Matrix.of_apply]
    rw [(tensor_fields_symm hy j i).2, show kr j i = kr i j by simp only [kr, eq_comm]]
    ring

/-- The regularity of the fields persists along a plane of smooth variations
where the spatial metric is positive definite and the lapse is positive. -/
theorem regularPoint_of_contDiff_two_variations
    {c : Constants} {y : Amp} {a v w : Aux}
    (h : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) (hy : SmoothEnergy y) (hv : variation v) (hw : variation w)
    (t s : ℝ) :
    let b := a + t • v + s • w
    (∀ x, (spatialMetric c y b x).PosDef ∧ 0 < 1 + b.2.1 x) → RegularPoint c y b := by
  intro b hm
  refine regularPoint_of_contDiff_two_fields hy ?_ hm
  intro f hf
  obtain ⟨i, rfl⟩ := mem_auxFields_iff.mp hf
  dsimp only [b]
  rw [auxiliarySlot_plane]
  exact ((h _ (auxiliarySlot_mem a i)).add
    (((hv _ (auxiliarySlot_mem v i)).2 2).const_smul t)).add
      (((hw _ (auxiliarySlot_mem w i)).2 2).const_smul s)

theorem regularPoint_of_smooth_fields {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hm : ∀ x, (spatialMetric c y a x).PosDef ∧ 0 < 1 + a.2.1 x) :
    RegularPoint c y a :=
  regularPoint_of_contDiff_two_fields hy (fun f hf => ha f hf 2) hm

theorem regularPoint_of_smooth_two_variations
    {c : Constants} {y : Amp} {a v w : Aux}
    (h : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f) (hy : SmoothEnergy y) (hv : variation v) (hw : variation w)
    (t s : ℝ) :
    let b := a + t • v + s • w
    (∀ x, (spatialMetric c y b x).PosDef ∧ 0 < 1 + b.2.1 x) → RegularPoint c y b :=
  regularPoint_of_contDiff_two_variations (fun f hf => h f hf 2) hy hv hw t s

end QG.Scalar.Geometry
