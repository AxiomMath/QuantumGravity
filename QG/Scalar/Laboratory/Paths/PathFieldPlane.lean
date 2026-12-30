import QG.Scalar.Laboratory.Paths.PathCCR
import QG.Scalar.Fields.Operators.PlaneVacuum

/-! The actual scaled reset plane as a normalized regular Weyl action. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Approximation

private def physicalPathCoefficients (u : Coord 4) : Paths.Slot → ℝ :=
  fun i => u (Fintype.equivFin Paths.Slot i)

private theorem physicalPathCoefficients_add (u v : Coord 4) :
    physicalPathCoefficients (u+v) = physicalPathCoefficients u + physicalPathCoefficients v := rfl

private theorem physicalPathCoefficients_continuous : Continuous physicalPathCoefficients :=
  continuous_pi fun i => (EuclideanSpace.proj (Fintype.equivFin Paths.Slot i)).continuous

private theorem physicalPathCoefficients_inner (u v : Coord 4) :
    ⟪u,v⟫_ℝ = ∑ i, physicalPathCoefficients u i * physicalPathCoefficients v i := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  exact ((Fintype.equivFin Paths.Slot).sum_comp (fun i => u i * v i)).symm

private theorem physicalPathPlane_phase (a b : PhaseSpace 4) :
    QG.phase 1 ⟪quarter a,b⟫_ℝ =
      cis ((∑ i, (physicalPathCoefficients a.snd i * physicalPathCoefficients b.fst i -
        physicalPathCoefficients a.fst i * physicalPathCoefficients b.snd i)) / 2) := by
  rw [WithLp.prod_inner_apply]
  change QG.phase 1 (⟪-a.snd,b.fst⟫_ℝ + ⟪a.fst,b.snd⟫_ℝ) = _
  rw [inner_neg_left, physicalPathCoefficients_inner, physicalPathCoefficients_inner,
    Finset.sum_sub_distrib]
  unfold QG.phase cis
  congr 1
  push_cast
  ring

/-- The physical field realizes the four reset planes with the canonical
coordinate sign. The spectator space is the one produced by the field
action itself. -/
def physicalPathPlane {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
    (w : Field x) (R : Reset l r c) (hL : 0 < L) : Fields.PlaneAction x.H 4 where
  W a := displacement w R L (physicalPathCoefficients a.snd) (physicalPathCoefficients a.fst)
  zero y := by
    exact DFunLike.congr_fun (PathCCR.displacement_zero (L := L) w R) y
  cont y := by
    let args (a : PhaseSpace 4) : (Paths.Slot → ℝ) × (Paths.Slot → ℝ) :=
      (physicalPathCoefficients a.snd, physicalPathCoefficients a.fst)
    have hs : Continuous (fun a : PhaseSpace 4 => physicalPathCoefficients a.snd) :=
      physicalPathCoefficients_continuous.comp (WithLp.continuous_snd 2 (Coord 4) (Coord 4))
    have hf : Continuous (fun a : PhaseSpace 4 => physicalPathCoefficients a.fst) :=
      physicalPathCoefficients_continuous.comp (WithLp.continuous_fst 2 (Coord 4) (Coord 4))
    have hargs : Continuous args := hs.prodMk hf
    let action (z : (Paths.Slot → ℝ) × (Paths.Slot → ℝ)) : x.H.E :=
      displacement w R L z.1 z.2 y
    have haction : Continuous action := PathCCR.displacement_regular w R hL y
    change Continuous (action ∘ args)
    exact haction.comp hargs
  mul a b y := by
    let p := physicalPathCoefficients a.snd
    let q := physicalPathCoefficients a.fst
    let u := physicalPathCoefficients b.snd
    let v := physicalPathCoefficients b.fst
    change displacement w R L p q (displacement w R L u v y) =
      QG.phase 1 ⟪quarter a,b⟫_ℝ • displacement w R L (p + u) (q + v) y
    rw [physicalPathPlane_phase]
    exact DFunLike.congr_fun (PathCCR.displacement_weyl w R hL p q u v) y

end QG.Scalar.Laboratory
