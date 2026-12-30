import QG.Scalar.Fields.Peierls.WaitGaugeMultiplierJets
import QG.Scalar.Fields.Peierls.WaitBoundaryVariation

/-! Time differentiation of the strong spatial auxiliary translation orbit. -/

noncomputable section

open Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Dirichlet

/-- Differentiating the completed auxiliary path at an interior date
preserves smoothness of its spatial translation orbit. -/
theorem auxShift_timeDerivative_smooth {I : Set ℝ} (hI : IsOpen I) {b : ℝ → Auxiliary 2}
    (hOrbit : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 (b p.1)) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) (hb : DifferentiableAt ℝ b t) :
    ContDiff ℝ ∞ (fun r : Space3 => auxShift r (deriv b t)) := by
  let O (p : Four) := auxShift p.2 (b p.1)
  let v : Four := (1,0)
  let slice (r : Space3) : Four := (t,r)
  have hOpen : IsOpen (I ×ˢ (univ : Set Space3)) := hI.prod isOpen_univ
  have hD : ContDiffOn ℝ ∞ (fun p => fderiv ℝ O p v) (I ×ˢ univ) :=
    (hOrbit.fderiv_of_isOpen hOpen (by simp)).clm_apply contDiffOn_const
  have hs : ContDiffOn ℝ ∞ slice univ := (contDiff_const.prodMk contDiff_id).contDiffOn
  have hComp : ContDiffOn ℝ ∞ (fun r => fderiv ℝ O (slice r) v) univ :=
    hD.comp hs (fun _ _ => ⟨ht,mem_univ _⟩)
  rw [← contDiffOn_univ]
  apply hComp.congr
  intro r _
  have hpt := hOpen.mem_nhds (show (t,r) ∈ I ×ˢ (univ : Set Space3) from ⟨ht,mem_univ _⟩)
  have ho : DifferentiableAt ℝ O (t,r) := (hOrbit.contDiffAt hpt).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => (s,r)) v t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t r)
  have hl : HasDerivAt (fun s => O (s,r)) (fderiv ℝ O (t,r) v) t :=
    ho.hasFDerivAt.comp_hasDerivAt_of_eq t hline rfl
  have hr : HasDerivAt (fun s => O (s,r)) (auxShift r (deriv b t)) t :=
    (auxShift r).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hb.hasDerivAt
  exact hr.unique hl

/-- The time derivative of a realized multiplier is the value of the
corresponding slot of the time derivative in the completed space. -/
theorem d4_auxiliarySlot_timeDerivative {I : Set ℝ} (hI : IsOpen I) {b : ℝ → Auxiliary 2}
    (hOrbit : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 (b p.1)) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) (hb : DifferentiableAt ℝ b t) (j : AuxiliarySlot) (r : Space3) :
    d4 (fun p : Four => auxiliarySlot (realizeAux (b p.1)) j p.2) 0 (t,r) =
      auxiliarySlot (realizeAux (deriv b t)) j r := by
  let O (p : Four) := auxShift p.2 (b p.1)
  let E := (scalarValue 0).comp (slot j)
  have he (p : Four) : E (O p) = auxiliarySlot (realizeAux (b p.1)) j p.2 := by
    rw [auxiliarySlot_realizeAux]
    change scalarValue 0 (slot j (auxShift p.2 (b p.1))) = _
    rw [slot_shift, scalarValue_shift, zero_add]
    rfl
  have hpt := (hI.prod isOpen_univ).mem_nhds (show (t,r) ∈ I ×ˢ (univ : Set Space3) from ⟨ht,mem_univ _⟩)
  have ho : DifferentiableAt ℝ O (t,r) := (hOrbit.contDiffAt hpt).differentiableAt (by simp)
  have hE : DifferentiableAt ℝ (fun p => auxiliarySlot (realizeAux (b p.1)) j p.2) (t,r) := by
    simp_rw [← he]
    exact E.differentiableAt.comp (t,r) ho
  rw [d4_time hE]
  have hF : HasDerivAt (fun s => auxiliarySlot (realizeAux (b s)) j r)
      (auxiliarySlot (realizeAux (deriv b t)) j r) t := by
    have hEval (a : Auxiliary 2) : auxiliarySlot (realizeAux a) j r = scalarValue r (slot j a) :=
      (congrFun (auxiliarySlot_realizeAux a j) r).trans rfl
    simp_rw [hEval]
    change HasDerivAt (((scalarValue r).comp (slot j)) ∘ b)
      (((scalarValue r).comp (slot j)) (deriv b t)) t
    exact ((scalarValue r).comp (slot j)).hasFDerivAt.comp_hasDerivAt t hb.hasDerivAt
  exact hF.deriv

end QG.Scalar.Fields
