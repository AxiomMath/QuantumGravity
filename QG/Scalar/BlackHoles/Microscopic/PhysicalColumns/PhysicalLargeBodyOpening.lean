import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyProduct
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShell
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingOpening
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalBodyAxes

/-! Install the physical large axes on the original opening and level grid. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalLargeBodyOpening

open PhysicalFillingOpening LargeBodyReads PhysicalLargeBodyProduct

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : IdleLaw.Setting} {b : Radius} {p : Body.Calibration b} {τ C Cf : ℝ}
  (P : QG.Canonical.BH.IdleLaw.Opening B s)

private theorem mass_pos (i : HighLevel s) : 0 < IdleLaw.mass s i.1 :=
  (show 0 < threshold s by unfold threshold r; positivity).trans i.2

/-- The supplied partner lives on the same opening, level and physical price. -/
structure Stored (p : Body.Calibration b) (τ C : ℝ) where
  column : (i : HighLevel s) → Fin (dimension P.d i.1) → x.H.E
  physical : ∀ i j, BodyPlacement.Partner x s P.d.partner (IdleLaw.mass s i.1) τ C (column i j)

/-- Levelwise geometry plus the common separation needed to transfer the
filling's cross-level Gram to complete body columns. -/
structure Geometry (τ C Cf : ℝ) : Prop where
  separation : ∀ i : HighLevel s, Separation s (IdleLaw.mass s i.1) C
  soft_hard : ∀ i i' : HighLevel s, Disjoint (soft (IdleLaw.mass s i.1)) (Body.hardBand (IdleLaw.mass s i'.1))
  room : ∀ i : HighLevel s, MomentumRoom (IdleLaw.mass s i.1) τ C Cf

/-- The checked filling family and supplied physical partner give actual
orthonormal body columns in every high level of the original opening. -/
theorem install (A : FillingAxes (x := x) p P τ Cf) (T : Stored P p τ C)
    (G : Geometry (s := s) τ C Cf) (hC : 0 < C) (hCf : Cf ≤ C) :
    Nonempty (PhysicalBodyAxes.LargeAxes P p τ C) := by
  have hh (i : HighLevel s) := PhysicalHardShell.exists_hard x b (mass_pos i) (τ := τ) hC
  choose hard hHard using hh
  let I (i : HighLevel s) :
      Inputs (x := x) p s P.d.partner (IdleLaw.mass s i.1) τ C Cf (dimension P.d i.1) :=
    ⟨A.column i, hard i, T.column i, A.filling i, hHard i, T.physical i, G.separation i, G.room i⟩
  refine ⟨{
    axis := fun m hm => column (I ⟨m, hm⟩)
    basis := ?_
    support := fun m hm j => incoming (I ⟨m, hm⟩) j
    large := fun m hm => large (I ⟨m, hm⟩) (mass_pos ⟨m, hm⟩).le hCf
  }⟩
  intro m n hm hn j k
  by_cases h : m = n
  · subst n
    have he := same_level_gram (I ⟨m, hm⟩) (A.same ⟨m, hm⟩) j k
    simpa only [Prod.mk.injEq, true_and, Fin.val_inj] using he
  · let i : HighLevel s := ⟨m, hm⟩
    let i' : HighLevel s := ⟨n, hn⟩
    change ⟪column (I i) j, column (I i') k⟫_ℂ = _
    rw [column_inner (I i) (I i') (G.soft_hard i i') (G.soft_hard i' i)]
    change ⟪A.column i j,A.column i' k⟫_ℂ * _ * _ = _
    rw [A.distinct i i' (fun hi => h (congrArg Subtype.val hi))]
    simp [h]

/-- At high enough original thresholds the sealed construction supplies
every filling axis with half of the whole-body budget. -/
theorem opening_families (hC : 22 ≤ C) :
    ∃ M > (0 : ℝ), ∀ {s : IdleLaw.Setting}
      (P : QG.Canonical.BH.IdleLaw.Opening B s) (τ : ℝ), 0 < spacing s → M ≤ threshold s →
      Geometry (s := s) τ C (C/2) → Stored P p τ C →
      Nonempty (PhysicalBodyAxes.LargeAxes P p τ C) := by
  obtain ⟨M, hM, hfill⟩ :=
    PhysicalFillingOpening.opening_families (p := p) (x := x) (B := B)
      (C := C/2) (by linarith : 11 ≤ C/2)
  refine ⟨M, hM, fun P τ hsp ht G T => ?_⟩
  obtain ⟨A⟩ := hfill P τ hsp ht
  exact install P A T G (by linarith) (by linarith)

end QG.Scalar.Microscopic.PhysicalLargeBodyOpening
