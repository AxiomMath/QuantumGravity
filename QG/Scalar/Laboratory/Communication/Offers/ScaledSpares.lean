import QG.Scalar.Laboratory.Communication.Offers.ScaledLadders
import QG.Scalar.Laboratory.Communication.Controllers.SpareDilation
import QG.Scalar.Laboratory.Communication.Offers.StageScaling
import QG.Scalar.Laboratory.Communication.Offers.Equipment

/-! The unit ordinary and spare factorizations serve the dilated stage
on their original multiplicity spaces. -/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ScaledSpares

open ScalarModel Boson Canonical.InstalledSupply ScaledLadders WorkingPlane
open ScalarModel.Lab (Ordinary)
open private dilate_congr_amp dilate_mate_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private rescale species_scale from QG.Scalar.Laboratory.Communication.Controllers.SpareDilation

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
  {w w' : Field x} {A : OscFrame w ι} {A' : OscFrame w' ι} {L : ℝ} {m : ℕ}

private theorem represented_dilate_map {R : Type*} [Semiring R] [Module R Amp]
    (hL : 0 < L) (D : Amp →ₗ[R] Amp) (hD : ∀ f, D f = dilate L f)
    (U : Submodule R Amp) (f : Amp) :
    (∃ g ∈ U.map D, f =ᵐ[volume] g) ↔ ∃ g ∈ U, dilate L⁻¹ f =ᵐ[volume] g := by
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, he⟩
    rw [hD] at he
    have he' := dilate_congr_amp (inv_pos.mpr hL) he
    rw [show dilate L⁻¹ (dilate L g) = g by
      simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) g] at he'
    exact ⟨g, hg, he'⟩
  · rintro ⟨g, hg, he⟩
    have he' := dilate_congr_amp hL he
    rw [dilate_inverse hL] at he'
    exact ⟨D g, ⟨g, hg, rfl⟩, he'.trans (Filter.EventuallyEq.of_eq (hD g).symm)⟩

omit [Fintype ι] in
private theorem scaled_spans {O : Ordinary A} (F : Canonical.Spares.Frame O m) (hL : 0 < L)
    (hq : A'.q = dilate L ∘ A.q) (hp : A'.p = dilate L ∘ A.p) (f : Amp) :
    Canonical.Spares.finitePlane A' f ↔
      ∃ g ∈ Submodule.span ℝ (range (dilate L ∘ F.q) ∪ range (dilate L ∘ F.p)), f =ᵐ[volume] g := by
  let U := range A.q ∪ range A.p
  let U' := range A'.q ∪ range A'.p
  have hU : U' = dilate L '' U := by
    dsimp [U, U']
    rw [hq, hp, image_union, ← range_comp, ← range_comp]
  have hMate : realMate '' U' = dilate L '' (realMate '' U) := by
    rw [hU, image_image, image_image]
    exact congrArg (fun g : Amp → Amp => g '' U) (funext (dilate_mate_amp L))
  have hA : Submodule.span ℂ (U' ∪ realMate '' U') =
      (Submodule.span ℂ (U ∪ realMate '' U)).map (rescale L) := by
    rw [hMate, hU, ← image_union, Submodule.map_span]
    rfl
  have hF : Submodule.span ℝ (range (dilate L ∘ F.q) ∪ range (dilate L ∘ F.p)) =
      (Submodule.span ℝ (range F.q ∪ range F.p)).map ((rescale L).restrictScalars ℝ) := by
    rw [Submodule.map_span]
    change Submodule.span ℝ _ = Submodule.span ℝ (dilate L '' (range F.q ∪ range F.p))
    rw [image_union, ← range_comp, ← range_comp]
  change (∃ g ∈ Submodule.span ℂ (U' ∪ realMate '' U'), f =ᵐ[volume] g) ↔ _
  rw [hA, hF, represented_dilate_map hL (rescale L) (fun _ => rfl),
    represented_dilate_map hL ((rescale L).restrictScalars ℝ) (fun _ => rfl)]
  exact F.spans (dilate L⁻¹ f)

variable (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
  (hL : 0 < L) (hq : A'.q = dilate L ∘ A.q) (hp : A'.p = dilate L ∘ A.p)

/-- The scaled addressed comparison has the same unit-scale ordinary
columns followed by Fock dilation. -/
def ordinary (O : Ordinary A) : Ordinary A' where
  toColumns := columns S L O.toColumns
  ladder := by
    rw [hq, hp]
    intro i
    exact ScaledLadders.ladder a S b hx hL (A.skew.1 i).1 (A.skew.1 i).2 O.toColumns i
      (O.ladder i)

omit [Fintype ι] in
theorem ordinary_columns (O : Ordinary A) :
    (ordinary a S b hx hL hq hp O).toColumns = columns S L O.toColumns := rfl

omit [Fintype ι] in
theorem ordinary_apply (O : Ordinary A) (n : ι → ℕ) (v : O.rem.E) :
    (ordinary a S b hx hL hq hp O).V n v = S.scaling L (O.V n v) := rfl

/-- Keep the original working–spare split and the original unitary of
the remaining factor. The full columns follow the same Fock dilation
as the addressed ordinary columns. -/
def spareFrame {O : Ordinary A} (F : Canonical.Spares.Frame O m) :
    Canonical.Spares.Frame (ordinary a S b hx hL hq hp O) m where
  toColumns := columns S L F.toColumns
  q := dilate L ∘ F.q
  p := dilate L ∘ F.p
  first i := by
    change dilate L (F.q (.inl i)) = A'.q i ∧ dilate L (F.p (.inl i)) = A'.p i
    rw [hq, hp, (F.first i).1, (F.first i).2]
    exact ⟨rfl, rfl⟩
  pairs := by
    refine ⟨fun i => ⟨dilate_valid hL (F.pairs.1 i).1, dilate_valid hL (F.pairs.1 i).2⟩,
      fun i j => ?_⟩
    simp only [Function.comp_apply, dilate_pair hL]
    exact F.pairs.2 i j
  species i := by
    rcases F.species i with h | h
    · exact .inl ⟨species_scale (t := false) hL h.1, species_scale (t := false) hL h.2⟩
    · exact .inr ⟨species_scale (t := true) hL h.1, species_scale (t := true) hL h.2⟩
  spans := scaled_spans F hL hq hp
  spare := F.spare
  remaining := F.remaining
  split := fun n v => congrArg (S.scaling L) (F.split n v)
  ladder := fun i =>
    ScaledLadders.ladder a S b hx hL (F.pairs.1 i).1 (F.pairs.1 i).2 F.toColumns i (F.ladder i)

omit [Fintype ι] in
theorem spareFrame_columns {O : Ordinary A} (F : Canonical.Spares.Frame O m) :
    (spareFrame a S b hx hL hq hp F).toColumns = columns S L F.toColumns := rfl

omit [Fintype ι] in
theorem spareFrame_apply {O : Ordinary A} (F : Canonical.Spares.Frame O m)
    (n : (ι ⊕ Fin m) → ℕ) (v : F.rem.E) :
    (spareFrame a S b hx hL hq hp F).V n v = S.scaling L (F.V n v) := rfl

omit [Fintype ι] in
theorem spareFrame_axes {O : Ordinary A} (F : Canonical.Spares.Frame O m) :
    (spareFrame a S b hx hL hq hp F).q = dilate L ∘ F.q ∧
      (spareFrame a S b hx hL hq hp F).p = dilate L ∘ F.p := ⟨rfl, rfl⟩

omit [Fintype ι] in
theorem spareFrame_split_factors {O : Ordinary A} (F : Canonical.Spares.Frame O m) :
    (spareFrame a S b hx hL hq hp F).spare = F.spare ∧
      (spareFrame a S b hx hL hq hp F).remaining = F.remaining := ⟨rfl, rfl⟩

/-- The original StageScaling equalities select the transported ordinary
columns for any supplied scaled equipment. -/
def stageOrdinary {n : ℕ} (E₀ : Equipment w 1 n) (E : Equipment w' L n) : Ordinary E.modes :=
  let h := StageScaling.axes_dilate E.hS E₀.axes E.axes
  ordinary E₀.a E₀.B E₀.b E₀.hx E.hS h.1 h.2 E₀.D

/-- The unit spare frame on the same scaled stage geometry. -/
def stageSpares {n : ℕ} (E₀ : Equipment w 1 n) (E : Equipment w' L n)
    (F : Canonical.Spares.Frame E₀.D m) : Canonical.Spares.Frame (stageOrdinary E₀ E) m :=
  let h := StageScaling.axes_dilate E.hS E₀.axes E.axes
  spareFrame E₀.a E₀.B E₀.b E₀.hx E.hS h.1 h.2 F

theorem stageOrdinary_apply {n : ℕ} (E₀ : Equipment w 1 n) (E : Equipment w' L n)
    (k : StageIndex n → ℕ) (v : E₀.D.rem.E) :
    (stageOrdinary E₀ E).V k v = E₀.B.scaling L (E₀.D.V k v) := rfl

theorem stageSpares_apply {n : ℕ} (E₀ : Equipment w 1 n) (E : Equipment w' L n)
    (F : Canonical.Spares.Frame E₀.D m) (k : (StageIndex n ⊕ Fin m) → ℕ) (v : F.rem.E) :
    (stageSpares E₀ E F).V k v = E₀.B.scaling L (F.V k v) := rfl

theorem stageSpares_axes {n : ℕ} (E₀ : Equipment w 1 n) (E : Equipment w' L n)
    (F : Canonical.Spares.Frame E₀.D m) :
    (stageSpares E₀ E F).q = dilate L ∘ F.q ∧ (stageSpares E₀ E F).p = dilate L ∘ F.p := ⟨rfl, rfl⟩

end QG.Scalar.Measurements.Laboratory.ScaledSpares
