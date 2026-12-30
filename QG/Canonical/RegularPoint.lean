import QG.Canonical.CurrentForm
import QG.Canonical.StrongFields

noncomputable section
open QG.ScalarModel QG.Geometry

namespace QG.Canonical.Energy

private theorem vectorPotential_mem (a : Aux) (i : Axis) : a.1.2 i ∈ auxFields a := by
  simp only [auxFields, List.mem_append, List.mem_ofFn]
  exact Or.inl (Or.inr ⟨i, rfl⟩)

private theorem shift_mem (a : Aux) (i : Axis) : a.2.2 i ∈ auxFields a := by
  simp only [auxFields, List.mem_append, List.mem_ofFn]
  exact Or.inr ⟨i, rfl⟩

private theorem regularPoint_of_smooth_fields {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hm : ∀ x, (spatialMetric c y a x).PosDef ∧ 0 < 1 + a.2.1 x) :
    RegularPoint c y a := by
  have hu : ContDiff ℝ 2 a.1.1 := ha _ (by simp [auxFields]) 2
  refine
    { metric := ?_
      positive := fun x => (hm x).1
      momentum := ?_
      symmetric := ?_
      u := hu
      n := ha _ (by simp [auxFields]) 1
      lapse := fun x => (hm x).2
      v := fun i => ha _ (shift_mem a i) 1 }
  · intro i j
    simp only [Fields.metric, data, potentials, Matrix.of_apply]
    exact ((contDiff_const.add hu).mul contDiff_const).add
      (contDiff_const.mul (position_smooth hy (tt i j)))
  · intro i j
    have hD (k l : Axis) : ContDiff ℝ 1 (partialD (a.1.2 k) l) :=
      partialD_smooth (m := 1) (ha _ (vectorPotential_mem a k) 2) l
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

/-- Smooth energy data and the stationary field conditions give pointwise
regularity of the current. -/
theorem regularPoint_of_stationary {c : Constants} {y : Amp} {r : Space3 → Tensor}
    {a : Aux} (h : Stationary c y r a) (hy : SmoothEnergy y) : RegularPoint c y a :=
  regularPoint_of_smooth_fields hy (fun f hf => (h.regular f hf).1)
    (fun x => ⟨(h.margins x).1, (h.margins x).2.1⟩)

/-- The regularity of the fields persists along a plane of smooth variations
where the spatial metric is positive definite and the lapse is positive. -/
theorem regularPoint_of_stationary_two_variations
    {c : Constants} {y : Amp} {r : Space3 → Tensor} {a v w : Aux}
    (h : Stationary c y r a) (hy : SmoothEnergy y) (hv : variation v) (hw : variation w)
    (t s : ℝ) :
    let b := a + t • v + s • w
    (∀ x, (spatialMetric c y b x).PosDef ∧ 0 < 1 + b.2.1 x) → RegularPoint c y b := by
  intro b hm
  refine regularPoint_of_smooth_fields hy ?_ hm
  intro f hf n
  have hcomponent {p q u : Function3}
      (hp : p ∈ auxFields a) (hq : q ∈ auxFields v) (hu : u ∈ auxFields w) :
      ContDiff ℝ n (p + t • q + s • u) :=
    (((h.regular p hp).1 n).add (((hv q hq).2 n).const_smul t)).add
      (((hw u hu).2 n).const_smul s)
  simp only [auxFields, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_ofFn] at hf
  rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact hcomponent (p := a.1.1) (q := v.1.1) (u := w.1.1)
      (by simp [auxFields]) (by simp [auxFields]) (by simp [auxFields])
  · exact hcomponent (p := a.2.1) (q := v.2.1) (u := w.2.1)
      (by simp [auxFields]) (by simp [auxFields]) (by simp [auxFields])
  · exact hcomponent (vectorPotential_mem a i) (vectorPotential_mem v i) (vectorPotential_mem w i)
  · exact hcomponent (shift_mem a i) (shift_mem v i) (shift_mem w i)

end QG.Canonical.Energy
