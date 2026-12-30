import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalInstalledStoredInterior

/-! Read the normalized filling, hard shell and stored slice through the
canonical assembly of the high and low body levels. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.ScalarModel hiding axis
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStoredBodyTransport

open PhysicalBodyAxes (LowAxes LargeAxes assemble)
open PhysicalFillingOpening (HighLevel FillingAxes)
open PhysicalInstalledStoredFrame (Family)
open PhysicalInstalledPartnerBody (Assembly fixedIndex level)
open PhysicalHighBodyInstalled (FillingInput)
open PhysicalInstalledStoredInterior (Stage)
open private axis high_ne_zero from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalBodyAxes

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {b : Radius} {p : Body.Calibration b}
  {P : QG.Canonical.BH.IdleLaw.Opening B s} {τ C Cf : ℝ}
  {T : Family P τ C}
  (L : LowAxes x s) (U : LargeAxes P p τ C) (hf : Assigned x f)
  (hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048))

private theorem cast_reads {m : ℝ} {d : ℕ} {source target : Fin d → x.H.E}
    (h : target = source) (V : BodyPlacement.Large x p s P.d.partner m τ C source) :
    let W : BodyPlacement.Large x p s P.d.partner m τ C target :=
      Eq.mpr (congrArg (BodyPlacement.Large x p s P.d.partner m τ C) h) V
    W.filling = V.filling ∧ W.hard = V.hard ∧ W.partner = V.partner := by
  subst target
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical low/high assembly preserves the literal three high factors. -/
theorem level_assemble_reads (i : HighLevel s) :
    (level (assemble L U hf hr) i).filling = (U.large i.1 i.2).filling ∧
    (level (assemble L U hf hr) i).hard = (U.large i.1 i.2).hard ∧
    (level (assemble L U hf hr) i).partner = (U.large i.1 i.2).partner := by
  have ha : axis L U i.1 = U.axis i.1 i.2 := by
    funext j
    rw [axis, ite_eq_right (high_ne_zero i.2), dite_eq_left i.2]
  exact cast_reads (P := P) ha (U.large i.1 i.2)

/-- Build the canonical partner-body assembly directly from the normalized
mesh filling and the fixed stored slice retained by the large axes. -/
theorem assembly_of_largeAxes (M : FillingAxes p P τ Cf)
    (geometry : PhysicalLargeBodyOpening.Geometry (s := s) τ C Cf) (narrow : Cf ≤ C)
    (hFill : ∀ i : HighLevel s, (U.large i.1 i.2).filling = M.column i)
    (hPartner : ∀ i : HighLevel s, ∀ j,
      (U.large i.1 i.2).partner j = T.column i (fixedIndex P)) :
    Assembly (assemble L U hf hr) T Cf where
  geometry := geometry
  narrow := narrow
  filled i j := by
    rw [(level_assemble_reads L U hf hr i).1, hFill i]
    exact M.filling i j
  same i j k := by
    rw [(level_assemble_reads L U hf hr i).1, hFill i]
    exact M.same i j k
  distinct i i' h j k := by
    rw [(level_assemble_reads L U hf hr i).1, (level_assemble_reads L U hf hr i').1, hFill i, hFill i']
    exact M.distinct i i' h j k
  base_partner i j := by
    rw [(level_assemble_reads L U hf hr i).2.2]
    exact hPartner i j

/-- Read the graph supplier for the same normalized mesh filling after
assembling the canonical high and low body columns. -/
def fillingInput_of_largeAxes {rate nCount ext : ℝ} {bd : ℕ → ℝ} (M : FillingAxes p P τ Cf)
    (i : HighLevel s) (hFill : (U.large i.1 i.2).filling = M.column i)
    (V : FillingInput (M.column i) p (mass s i.1) τ rate nCount ext bd) :
    FillingInput (level (assemble L U hf hr) i).filling p (mass s i.1) τ rate nCount ext bd := by
  rw [(level_assemble_reads L U hf hr i).1, hFill]
  exact V

/-- Register the transported filling reads and the common hard family on
one assembled opening for the uniform stored-interior estimate. -/
def stage_of_largeAxes {rate nCount ext : ℝ} {bd : ℕ → ℝ} {hard : ℝ → x.H.E}
    (M : FillingAxes p P τ Cf)
    (geometry : PhysicalLargeBodyOpening.Geometry (s := s) τ C Cf) (narrow : Cf ≤ C)
    (hFill : ∀ i : HighLevel s, (U.large i.1 i.2).filling = M.column i)
    (hPartner : ∀ i : HighLevel s, ∀ j,
      (U.large i.1 i.2).partner j = T.column i (fixedIndex P))
    (hHard : ∀ i : HighLevel s, (U.large i.1 i.2).hard = hard (mass s i.1))
    (fillingRead : ∀ i : HighLevel s, FillingInput (M.column i) p (mass s i.1) τ rate nCount ext bd) :
    Stage p P τ C rate nCount ext bd hard where
  bodies := assemble L U hf hr
  narrowness := rfl
  bandBudget := rfl
  storedFrame := T
  fillingBudget := Cf
  assembly := assembly_of_largeAxes L U hf hr M geometry narrow hFill hPartner
  fillingRead i := fillingInput_of_largeAxes L U hf hr M i (hFill i) (fillingRead i)
  hard_eq i := ((level_assemble_reads L U hf hr i).2.1).trans (hHard i)

end QG.Scalar.Microscopic.PhysicalStoredBodyTransport
