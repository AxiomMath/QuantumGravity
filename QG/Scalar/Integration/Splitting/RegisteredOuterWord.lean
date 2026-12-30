import QG.Scalar.Integration.LocalTests.RegisteredRawColours
import QG.Scalar.Integration.LocalTests.RegisteredHiddenEnds
import QG.Scalar.Integration.Splitting.RegisteredSpeciesEnds

/-! The physical outer word of `sp:I:qu:outer-bands`. The two colour fields use the same
hidden rows. The slow adjoint acts before the anchor adjoint, with the conversion adjoint
last. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness ColourSeries
open RegisteredSpeciesCompression RegisteredSpeciesConversion
open Scattering.RadialRegistration (base)
open Canonical.CellFrame (decaysOnFree)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} (U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c))

/-- One equivariant factor on the entire elementary space, including
the complementary sectors of each of the five installed maps. -/
def outerWord : FactorMap (elementaryBoundary c) :=
  ((U₀.inverse.trans Ug).trans (Sa.trans Ss).inverse).trans R.inverse

theorem outerWord_apply (v : completedHilbert.E) :
    (outerWord U₀ Ug Sa Ss R).map v =
      R.map.symm (Sa.map.symm (Ss.map.symm (Ug.map (U₀.map.symm v)))) := rfl

theorem outerWord_inverse (v : completedHilbert.E) :
    (outerWord U₀ Ug Sa Ss R).map.symm v =
      U₀.map (Ug.map.symm (Ss.map (Sa.map (R.map v)))) := rfl

theorem FieldPair.inverse {x : Realized c} {out : Bool} {U : Unitary x.H x.H}
    (h : FieldPair x out U) : FieldPair x out U.symm := ⟨h.2, h.1⟩

variable {U₀ Ug Sa Ss R} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A₀ Ag : Bool → ℕ → ℕ → Op completedHilbert}
    {near L : ℕ → Op completedHilbert} {T₀ Tg : Bool → ℕ → Op completedHilbert}
    {C B a : ℝ} {D : PairDyads} {ha : 0 < a}

/-- A single hidden comparison and the right position tests suffice
for strong escape in both directions on the full Hilbert space. -/
theorem outerWord_free
    (h₀ : FromRows c s visible first stage K A₀ near T₀ C B U₀.map)
    (hg : FromRows c s visible first stage K Ag near Tg C B Ug.map)
    (hR : RegisteredSpeciesBlocks.Installed D c s stage ha L B first R.map)
    (hB : B ∈ Ioc 0 (c.mass * r visible)) (hC : 0 ≤ C)
    (hK : ∀ i, Hidden c visible (K i) C) (hNear : Position c first near)
    (hTest : ∀ out, HiddenTest c s visible first stage K near B out)
    (hL : ∀ j, IsSelfAdjoint (L j)) (hFree : ∀ j ≥ first, decaysOnFree (base c) (L j))
    (hSa : decaysOnFree (base c) (unitaryOp (H := (base c).H) Sa.map - 1))
    (hSs : decaysOnFree (base c) (unitaryOp (H := (base c).H) Ss.map - 1)) :
    let Q := outerWord U₀ Ug Sa Ss R
    decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map - 1) ∧
      decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map.symm - 1) := by
  intro Q
  obtain ⟨V, _, hV⟩ := h₀.ordered.free_comparison hg.ordered (by positivity)
    (fun i => (hK i).double hC) hNear hB hTest
  have h : decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map - 1) := by
    refine outerEscape_free (x := base c) Q.map U₀.map Ug.map Sa.map Ss.map R.map rfl
      ?_ (fun out v _ => hSa out v) (fun out v _ => hSs out v)
      (fun out v _ => hR.free hB.1 hL hFree out v)
    intro out v hv
    exact ⟨fun t => V.map.symm ((base c).F.free t v), hV out v hv⟩
  exact ⟨h, outerEscape_free_symm (x := base c) Q.map h⟩

/-- The same word and its adjoint act on the signed field families.
Only local count rows, tests, the uncompressed conversion generator
and the two occupied maps require a field calculation. -/
theorem outerWord_field
    (h₀ : FromRows c s visible first stage K A₀ near T₀ C B U₀.map)
    (hg : FromRows c s visible first stage K Ag near Tg C B Ug.map)
    (hR : RegisteredSpeciesBlocks.Installed D c s stage ha L B first R.map)
    (hB : 0 < B) (hL : ∀ j, IsSelfAdjoint (L j)) (out : Bool)
    (hHidden : ∀ i j, visible ≤ j → ∀ n,
      FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (K i n j))
    (hNear : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (near j))
    (hA₀ : ∀ i j, first ≤ j → ∀ n,
      FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (A₀ i n j))
    (hAg : ∀ i j, first ≤ j → ∀ n,
      FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (Ag i n j))
    (hPos : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (L j))
    (hGen : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j)))
    (hSa : FieldPair (base c) out Sa.map) (hSs : FieldPair (base c) out Ss.map) :
    FieldPair (base c) out (outerWord U₀ Ug Sa Ss R).map := by
  have hColour := (h₀.action out hHidden hNear hA₀).inverse.trans
    (hg.action out hHidden hNear hAg)
  exact (hColour.trans (hSa.trans hSs).inverse).trans (hR.fieldPair hB hL out hPos hGen).inverse

end QG.Scalar.Integration.RegisteredSplitting
