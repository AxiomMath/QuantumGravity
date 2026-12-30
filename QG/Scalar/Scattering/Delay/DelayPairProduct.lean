import Mathlib.MeasureTheory.Integral.Pi

/-! Exact separation of two selected factors in a finite Cartesian product. -/

noncomputable section

open MeasureTheory Filter Set

namespace QG.Scalar.Scattering

private def twoIndexEquiv {ι : Type*} [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    Fin 2 ≃ {a : ι // a = i ∨ a = j} :=
  Equiv.ofBijective (fun a => if a = 0 then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩) (by
    constructor
    · intro a b he
      fin_cases a <;> fin_cases b <;> simp_all
    · rintro ⟨a, ha | ha⟩
      · subst a
        exact ⟨0, rfl⟩
      · subst a
        exact ⟨1, rfl⟩)

theorem integral_two_coordinates_mul_rest {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {i j : ι} (hij : i ≠ j)
    (F : X × X → ℝ) (H : ι → X → ℝ) :
    (∫ z : ι → X, F (z i, z j) * ∏ a : {a : ι // ¬ (a = i ∨ a = j)}, H a (z a)) =
      (∫ z, F z ∂(volume : Measure X).prod volume) *
        ∏ a : {a : ι // ¬ (a = i ∨ a = j)}, ∫ x, H a x := by
  let Q (a : ι) := a = i ∨ a = j
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) Q
  let T := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => X) (twoIndexEquiv hij).symm
  let p : ({a // Q a} → X) ≃ᵐ X × X := T.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : ι => X) Q
  have hp : MeasurePreserving p volume ((volume : Measure X).prod volume) :=
    (volume_preserving_finTwoArrow X).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => X) (twoIndexEquiv hij).symm)
  let G (w : ({a // Q a} → X) × ({a // ¬Q a} → X)) :=
    F (p w.1) * ∏ a : {a // ¬Q a}, H a (w.2 a)
  have hform (z : ι → X) :
      F (z i, z j) * ∏ a : {a : ι // ¬ (a = i ∨ a = j)}, H a (z a) = G (e z) := by
    have hT (y : {a // Q a} → X) (a : Fin 2) : T y a = y (twoIndexEquiv hij a) := by
      calc
        T y a = T y ((twoIndexEquiv hij).symm (twoIndexEquiv hij a)) :=
          congrArg (T y) ((twoIndexEquiv hij).symm_apply_apply a).symm
        _ = _ := @MeasurableEquiv.piCongrLeft_apply_apply _ _
          (twoIndexEquiv hij).symm (fun _ => X) (fun _ => inferInstance) y (twoIndexEquiv hij a)
    have hpair : p (e z).1 = (z i, z j) := by
      change (T (e z).1 0, T (e z).1 1) = (z i, z j)
      rw [hT, hT]
      rfl
    show _ = F (p (e z).1) * _
    rw [hpair]
    rfl
  simp_rw [hform]
  rw [he.integral_comp e.measurableEmbedding G]
  change (∫ w : ({a // Q a} → X) × ({a // ¬Q a} → X), F (p w.1) * (∏ a : {a // ¬Q a}, H a (w.2 a))
    ∂(volume : Measure ({a // Q a} → X)).prod volume) = _
  rw [integral_prod_mul (fun y => F (p y))
    (fun y : {a // ¬Q a} → X => ∏ a : {a // ¬Q a}, H a (y a)),
    hp.integral_comp p.measurableEmbedding, integral_fintype_prod_volume_eq_prod]

theorem prod_separate_two_coordinates {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoid M] {i j : ι} (hij : i ≠ j) (f : ι → M) :
    (∏ a : ι, f a) = (f i * f j) * ∏ a : {a : ι // ¬ (a = i ∨ a = j)}, f a := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (p := fun a => a = i ∨ a = j) (f := f)]
  congr 1
  rw [← (twoIndexEquiv hij).prod_comp, Fin.prod_univ_two]
  rfl


end QG.Scalar.Scattering
