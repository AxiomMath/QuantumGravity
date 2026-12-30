import QG.Scalar.Fields.Operators.Ladders
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Cutoffs.Differentiate

/-! Transport of the full ordinary occupation decomposition by the
original Fock scaling unitary. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.ScaledLadders

open ScalarModel Boson Canonical.InstalledSupply
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

variable {H : Hilbert} {I : Type}

/-- Scale each column by the same unitary and keep its multiplicity
space and occupation index. -/
def columns (S : Sectors H) (L : ℝ) (T : Columns H I) : Columns H I where
  rem := T.rem
  V i := (S.scaling L).toLinearIsometry.comp (T.V i)
  orthogonal i j hij u v := by
    change ⟪S.scaling L (T.V i u), S.scaling L (T.V j v)⟫_ℂ = 0
    rw [(S.scaling L).inner_map_map]
    exact T.orthogonal i j hij u v
  total := by
    let V := S.scaling L
    have he : (⋃ i, range (fun v => V (T.V i v))) = V '' (⋃ i, range (T.V i)) := by
      rw [image_iUnion]
      congr 1
      funext i
      exact range_comp V (T.V i)
    change Dense ((Submodule.span ℂ (⋃ i, range (fun v => V (T.V i v)))) : Set H.E)
    rw [he]
    change Dense ((Submodule.span ℂ (V.toLinearMap '' (⋃ i, range (T.V i)))) : Set H.E)
    rw [← Submodule.map_span]
    exact V.surjective.denseRange.dense_image V.continuous T.total

theorem columns_apply (S : Sectors H) (L : ℝ) (T : Columns H I) (i : I) (v : T.rem.E) :
    (columns S L T).V i v = S.scaling L (T.V i v) := rfl

theorem columns_range (S : Sectors H) (L : ℝ) (T : Columns H I) (i : I) :
    range ((columns S L T).V i) = S.scaling L '' range (T.V i) :=
  range_comp (S.scaling L) (T.V i)

theorem columns_adjoint (S : Sectors H) (L : ℝ) (T : Columns H I) (i : I) (v : H.E) :
    ((columns S L T).V i).toContinuousLinearMap.adjoint (S.scaling L v) =
      (T.V i).toContinuousLinearMap.adjoint v := by
  apply ext_inner_left ℂ
  intro u
  calc
    _ = ⟪S.scaling L (T.V i u), S.scaling L v⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_right ((columns S L T).V i).toContinuousLinearMap u _
    _ = ⟪T.V i u, v⟫_ℂ := (S.scaling L).inner_map_map _ _
    _ = _ := (ContinuousLinearMap.adjoint_inner_right (T.V i).toContinuousLinearMap u _).symm

variable {c : Constants} {x : Realized c} {w w' : Field x}
  (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
  {L : ℝ} (hL : 0 < L)
include a b hx hL

/-- The free Stone graph is transported by the same dilation as the
displacement group. -/
theorem freeGraph {f : Amp} (hf : Amplitude f) {v z : x.H.E}
    (h : Graph (w.freeΦ f).operator v z) :
    Graph (w'.freeΦ (dilate L f)).operator (S.scaling L v) (S.scaling L z) := by
  have hOld := ((Fields.field_ordinary x a S b hx w hf).2 v z).mpr h
  have hNew := Cutoffs.fixedDerivative (unitaryOp (S.scaling L)) hOld
  change HasDerivAt (fun t : ℝ => S.scaling L (S.displacement (t • f) v))
    (S.scaling L (Complex.I • z)) 0 at hNew
  rw [map_smul] at hNew
  apply ((Fields.field_ordinary x a S b hx w' (dilate_valid hL hf)).2 _ _).mp
  refine hNew.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change S.displacement (t • dilate L f) (S.scaling L v) =
    S.scaling L (S.displacement (t • f) v)
  have hScale : dilate L (t • f) = t • dilate L f := dilate_smul_amp L (t : ℂ) f
  rw [S.scaling_displacement hL (Fields.line_valid hf t), hScale]

/-- The physical amplitudes change by dilation while both number
coefficients and the multiplicity coordinates stay exact. -/
theorem ladder {q p : Amp} (hq : Amplitude q) (hp : Amplitude p)
    (T : Columns x.H (I → ℕ)) (i : I)
    (h : ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E) (w.freeΦ q) (w.freeΦ p) i) :
    ladderAt (columns S L T) (LinearIsometryEquiv.refl ℂ x.H.E)
      (w'.freeΦ (dilate L q)) (w'.freeΦ (dilate L p)) i := by
  intro n v
  change T.rem.E at v
  simp only [LinearIsometryEquiv.coe_refl, id_eq, columns_apply]
  obtain ⟨hQ, hP⟩ := h n v
  simpa only [LinearIsometryEquiv.coe_refl, id_eq, ← Complex.coe_smul,
    map_smul, map_add, map_sub] using And.intro
      (freeGraph (w' := w') a S b hx hL hq hQ) (freeGraph (w' := w') a S b hx hL hp hP)

end QG.Scalar.Measurements.Laboratory.ScaledLadders
