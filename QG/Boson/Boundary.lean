import QG.Boson.Generator
import QG.Boson.Inequivalence

/-! Concrete continuum coordinates at each positive pair of constants. -/

noncomputable section
namespace QG.Boson
open ScalarModel

namespace Shear
variable {H : Hilbert} {c : Constants} (a : Shear c) (S : Sectors H) (b : WhiteBasis)

def boundary : BoundaryData c H :=
  ⟨S.fock c.hbar, a.cutField S b, S.symmetries c.hbar⟩

theorem cut_zero (v : H.E) : (a.cutField S b).W 0 v = v := by
  change a.W S b (amplitude c.hbar 0) v = v
  rw [amplitude_zero_label, W_zero]

theorem cut_inverse (z : Label) (v : H.E) :
    (a.cutField S b).W z ((a.cutField S b).W (-z) v) = v := by
  change a.W S b _ (a.W S b (amplitude c.hbar (-z)) v) = v
  rw [amplitude_neg_label]
  exact a.W_inv S b (amplitude_valid c.quantum z) v

theorem cut_span : S.annularSpan c.hbar ≤
    Submodule.span ℂ (Set.range (fun z => (a.cutField S b).W z S.vac)) := by
  apply S.annularSpan_le c.quantum
  intro z hz
  exact Submodule.subset_span ⟨z, a.W_shift_zero S b hz S.vac⟩

theorem cut_dense {A : PartialOp H} (hc : S.AnnularCore c.hbar A)
    (v : A.domain) (ε : ℝ) (he : 0 < ε) :
    ∃ w : A.domain, (w : H.E) ∈ Submodule.span ℂ
      (Set.range (fun z => (a.cutField S b).W z S.vac)) ∧
        ‖(v : H.E) - w‖ ^ 2 + ‖A v - A w‖ ^ 2 < ε ^ 2 := by
  obtain ⟨w, hw, hd⟩ := hc.2 v ε he
  exact ⟨w, a.cut_span S b hw, hd⟩

end Shear

def cut (c : Constants) : CutField c completedHilbert (fock c.hbar) :=
  (lateShear c).cutField completedSectors whiteBasis

def boundary (c : Constants) : BoundaryData c completedHilbert :=
  (lateShear c).boundary completedSectors whiteBasis

def orbit (c : Constants) : Construction.FreeOrbit (boundary c).fock :=
  freeOrbit (fock c.hbar) c.quantum

theorem inequivalent (c : Constants) : Inequivalent (cut c) :=
  (lateShear c).inequivalent completedSectors whiteBasis (lateShear_spec c).2.1

end QG.Boson
