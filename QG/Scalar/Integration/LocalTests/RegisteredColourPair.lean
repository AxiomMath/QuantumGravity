import QG.Scalar.Integration.LocalTests.RegisteredColourField

/-! The ordered colours of the local and global fields use identical
carriers, position tests, windows and hidden generators. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

/-- False is colour zero and true is colour one. Colour zero is
applied first in the direct map. -/
def Ordered (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (T : Bool → ℕ → Op completedHilbert) (C B : ℝ)
    (V : Unitary completedHilbert completedHilbert) : Prop :=
  ∃ U₀ U₁ : Unitary completedHilbert completedHilbert, V = U₀.trans U₁ ∧
    Installed c s visible first stage (K false) near (T false) C B U₀ ∧
    Installed c s visible first stage (K true) near (T true) C B U₁

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
variable {K : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
variable {T T₀ Tg : Bool → ℕ → Op completedHilbert} {C B : ℝ}

theorem Ordered.fieldPair {U : Unitary completedHilbert completedHilbert}
    (h : Ordered c s visible first stage K near T C B U) (hB : 0 < B) {out : Bool}
    (hRows : ∀ i, FieldRows c visible first stage (K i) near (T i) out) :
    FieldPair (base c) out U := by
  obtain ⟨_, _, rfl, h₀, h₁⟩ := h
  exact (h₀.fieldPair hB (hRows false)).trans (h₁.fieldPair hB (hRows true))

private theorem install_ordered (s : Schedule) (hC : 0 ≤ C) (hK : ∀ i, Hidden c visible (K i) C)
    (hNear : Position c first near) (hT : ∀ i, Difference c visible first stage (T i) C)
    (hB : B ∈ Ioc 0 (c.mass * r visible)) :
    ∃ U : FactorMap (elementaryBoundary c), Ordered c s visible first stage K near T C B U.map ∧
      OuterBands c B 9 U.map ∧ JointOrders (base c).F U.map := by
  obtain ⟨X, hX, hBX, hJX⟩ := install s hC (hK false) hNear (hT false) hB
  obtain ⟨Y, hY, hBY, hJY⟩ := install s hC (hK true) hNear (hT true) hB
  refine ⟨X.trans Y, ⟨X.map, Y.map, rfl, hX, hY⟩, ?_, hJX.compose hJY⟩
  exact (show (3 : ℝ) * 3 = 9 by norm_num) ▸ hBX.colours hBY

/-- Simultaneous construction on the same two hidden colours.
Only the middle differences vary between the two fields. -/
theorem install_both (s : Schedule) (hC : 0 ≤ C) (hK : ∀ i, Hidden c visible (K i) C)
    (hNear : Position c first near) (h₀ : ∀ i, Difference c visible first stage (T₀ i) C)
    (hg : ∀ i, Difference c visible first stage (Tg i) C)
    (hB : B ∈ Ioc 0 (c.mass * r visible)) :
    ∃ U₀ Ug : FactorMap (elementaryBoundary c),
      Ordered c s visible first stage K near T₀ C B U₀.map ∧
      Ordered c s visible first stage K near Tg C B Ug.map ∧
      OuterBands c B 9 U₀.map ∧ OuterBands c B 9 Ug.map ∧
      JointOrders (base c).F U₀.map ∧ JointOrders (base c).F Ug.map := by
  obtain ⟨U₀, hU₀, hB₀, hJ₀⟩ := install_ordered s hC hK hNear h₀ hB
  obtain ⟨Ug, hUg, hBg, hJg⟩ := install_ordered s hC hK hNear hg hB
  exact ⟨U₀, Ug, hU₀, hUg, hB₀, hBg, hJ₀, hJg⟩

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
