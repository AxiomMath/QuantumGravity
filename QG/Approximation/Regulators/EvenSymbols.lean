import QG.Approximation.Regulators.HighPart
import QG.Oscillator.BandSymbol

/-! Identify the canonical reflections in the two symbol interfaces. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {g s a b : ℕ}

theorem reversal_eq (g s : ℕ) : diagonalMap (signs g s .reversal) = reverseSymbol := by
  apply MvPolynomial.algHom_ext
  intro v
  obtain ⟨i,rfl⟩ := (Slot.coordinates g s).surjective v
  rw [show (Slot.coordinates g s) i = i.coord from rfl,diagonal_X,signs_coord]
  cases i <;> simp [Slot.coord,Slot.field,Parity.sign,Parity.changes]

theorem scalar_eq (g s : ℕ) :
    diagonalMap (signs g s .scalar) = flipSymbol (scalarSigns g s) := by
  apply MvPolynomial.algHom_ext
  intro v
  obtain ⟨i,rfl⟩ := (Slot.coordinates g s).surjective v
  rw [show (Slot.coordinates g s) i = i.coord from rfl,diagonal_X,signs_coord]
  cases i <;> simp [Slot.coord,Slot.field,Parity.sign,Parity.changes,scalarSigns]

theorem BoxPolynomial.parities {P : Box a b → PhasePoly (g+s)}
    (h : BoxPolynomial g s P) (θ : Box a b) : RealEven (scalarSigns g s) (P θ) := by
  exact ⟨(real_iff _).mp (h.real _),by rw [← reversal_eq g s,h.even],
    by rw [← scalar_eq,h.even]⟩

theorem box_of_realEven {P : Box a b → PhasePoly (g+s)}
    (hf : SymbolFamily P) (h : ∀ θ, RealEven (scalarSigns g s) (P θ))
    (hp : ∀ q θ, diagonalMap (keep g s q) (P θ) = 0) : BoxPolynomial g s P := by
  refine ⟨hf,fun θ => (real_iff _).mpr (h θ).real,?_,fun q θ η _ => (hp q θ).trans (hp q η).symm⟩
  intro e θ
  cases e with
  | reversal => rw [reversal_eq,(h θ).momentum]
  | scalar => rw [scalar_eq,(h θ).scalar]

end QG.Approximation
