import QG.Scalar.Scattering.Trees.Expansion.FastTreeOperator

/-! Relative momentum coordinates for the ordered split and join. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

variable (m : ℕ)

/-- Isolate one momentum without moving the remaining list. -/
def fastTreeHead : Shell (m+1) ≃ᵐ Space3 × Shell m where
  toFun k := (k 0,Fin.tail k)
  invFun q := Fin.cons q.1 q.2
  left_inv := Fin.cons_self_tail
  right_inv _ := by simp
  measurable_toFun := (measurable_pi_apply 0).prodMk
    (Measurable.of_eval fun i => measurable_pi_apply i.succ)
  measurable_invFun := by
    apply Measurable.of_eval
    intro i
    cases i using Fin.cases with
    | zero => simpa using (measurable_fst (α := Space3) (β := Shell m))
    | succ i =>
      exact (measurable_pi_apply i).comp (measurable_snd (α := Space3) (β := Shell m))

theorem fastTreeHead_preserving :
    MeasurePreserving (fastTreeHead m) volume volume := by
  have he : ⇑(fastTreeHead m) = ⇑(MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (m+1) => Space3) 0) := by
    funext k
    apply Prod.ext rfl
    funext i
    change k i.succ = k (Fin.succAbove 0 i)
    rw [Fin.zero_succAbove]
  rw [he]
  exact volume_preserving_piFinSuccAbove _ _

/-- Coordinates of the incident particle and spectators, followed by
one of the daughters. The change of variables has unit Jacobian. -/
def fastTreeChart : Shell (m+2) ≃ᵐ Shell (m+1) × Space3 :=
  (fastTreeHead (m+1)).trans
    (((MeasurableEquiv.refl Space3).prodCongr (fastTreeHead m)).trans
      ((MeasurableEquiv.prodAssoc (α := Space3) (β := Space3) (γ := Shell m)).symm.trans
        (((MeasurableEquiv.shearAddRight Space3).prodCongr (MeasurableEquiv.refl (Shell m))).trans
          ((MeasurableEquiv.prodAssoc (α := Space3) (β := Space3) (γ := Shell m)).trans
            (((MeasurableEquiv.refl Space3).prodCongr (fastTreeHead m).symm).trans
              MeasurableEquiv.prodComm)))))

theorem fastTreeChart_preserving :
    MeasurePreserving (fastTreeChart m) volume volume := by
  have he := fastTreeHead_preserving m
  have ht := fastTreeHead_preserving (m+1)
  have h : MeasurePreserving (MeasurableEquiv.shearAddRight Space3) volume volume :=
    measurePreserving_prod_add _ _
  have ha : MeasurePreserving (MeasurableEquiv.prodAssoc (α := Space3) (β := Space3) (γ := Shell m))
      volume volume := measurePreserving_prodAssoc _ _ _
  exact Measure.measurePreserving_swap.comp (((MeasurePreserving.id volume).prod
    (he.symm _)).comp (ha.comp ((h.prod (MeasurePreserving.id volume)).comp
      ((ha.symm _).comp (((MeasurePreserving.id volume).prod he).comp ht)))))

theorem fastTreeChart_apply (k : Shell (m+2)) :
    fastTreeChart m k = (fastTreeIncident k,k 0) := rfl

theorem fastTreeChart_symm (q : Shell (m+1) × Space3) :
    (fastTreeChart m).symm q = fastTreeDaughters q.1 q.2 := by
  apply (fastTreeChart m).injective
  rw [MeasurableEquiv.apply_symm_apply,fastTreeChart_apply]
  simp only [fastTreeIncident,fastTreeDaughters,← Fin.succ_zero_eq_one, Fin.cons_succ,
    Fin.cons_zero,Fin.tail_cons,add_sub_cancel]
  simp

theorem fastTreeIncident_quasi :
    Measure.QuasiMeasurePreserving (fastTreeIncident (m := m)) volume volume :=
  Measure.quasiMeasurePreserving_fst.comp (fastTreeChart_preserving m).quasiMeasurePreserving

theorem fastTreePair_quasi :
    Measure.QuasiMeasurePreserving (fun k : Shell (m+2) => (k 0,k 1)) volume volume := by
  have ha : MeasurePreserving (MeasurableEquiv.prodAssoc (α := Space3) (β := Space3) (γ := Shell m))
      volume volume := measurePreserving_prodAssoc _ _ _
  have he := (ha.symm _).comp (((MeasurePreserving.id volume).prod
    (fastTreeHead_preserving m)).comp (fastTreeHead_preserving (m+1)))
  exact Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving

end QG.Scalar.Scattering
