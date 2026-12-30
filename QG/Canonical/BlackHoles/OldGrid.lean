import QG.Canonical.BlackHoles.TrainTransfer

/-! Theorem 16 uses the oscillator lattice of Theorem 13 before the final old cell. This
grid supplies the addresses of the actual padded terminal tape. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Canonical.OldGrid
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.RecordTape

abbrev Early (P : Tape) (last : Fin P.n) := {j : Fin P.n // j < last}

structure Grid (R : ℝ) (P : Tape) (last : Fin P.n) where
  cells : TrainTransfer.Cells (P.time last)
  count : ℕ
  bands : Fin count → BandPackets
  apart : Pairwise fun i j => Disjoint (tsupport (bands i).g) (tsupport (bands j).g)
  harmonics : Finset ModeIndex
  address : Early P last ↪ ModeIndex × Fin count × ℕ
  complete : ∀ j ν k, (j, ν, k) ∈ Set.range address ↔
    j ∈ harmonics ∧ cells.covers (TrainTransfer.site (P.time last) R (bands ν) k)
  dated : ∀ j, P.time j.1 =
    TrainTransfer.site (P.time last) R (bands (address j).2.1) (address j).2.2
  failureDigit : ∀ j : Early P last, 1 < P.digits j.1

variable {R : ℝ} {P : Tape} {last : Fin P.n} (G : Grid R P last)

def Grid.band (j : Early P last) := G.bands (G.address j).2.1
def Grid.place (j : Early P last) := (G.address j).2.2
def Grid.harmonic (j : Early P last) := (G.address j).1

theorem Grid.siteUnique (j : ModeIndex) (ν : Fin G.count) (k : ℕ)
    (hj : j ∈ G.harmonics)
    (hk : G.cells.covers (TrainTransfer.site (P.time last) R (G.bands ν) k)) :
    ∃! u, G.address u = (j, ν, k) := by
  obtain ⟨u, hu⟩ := (G.complete j ν k).mpr ⟨hj, hk⟩
  exact ⟨u, hu, fun v hv => G.address.injective (hv.trans hu.symm)⟩

/-- Occupations start with vacuum at zero. The highest digit is the
overflow flag and is outside the successful isometric comparison. -/
def Grid.accepts (_ : Grid R P last) (a : P.String) : Prop :=
  ∀ j : Early P last, (a j.1).val + 1 < P.digits j.1

/-- Shrink the date cells and exhaust each fixed compact positive
frequency interval and every fixed harmonic on the retained tape. -/
def Grid.refines (ε : ℝ) : Prop :=
  G.cells.margin ≤ ε ∧ G.cells.mesh ≤ ε ∧
    ∀ m : ModeIndex, (m.degree : ℝ) ≤ ε⁻¹ →
      m ∈ G.harmonics ∧ (volume : Measure ℝ).real
        (Set.Icc ε ε⁻¹ \
          ⋃ j : Early P last, ⋃ (_ : G.harmonic j = m), tsupport (G.band j).g) ≤ ε

end QG.Canonical.OldGrid
