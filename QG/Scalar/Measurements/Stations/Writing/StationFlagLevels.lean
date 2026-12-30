import QG.Canonical.FlagStock
import QG.Spectral.Diagonal

/-! Physical flag levels and finite register rotations. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical QG.Recognition QG.Spectral

set_option autoImplicit false

variable {α β : Type} {H K : Hilbert}

theorem stationBasis_inner (B : HilbertBasis α ℂ H.E) (i j : α) :
    ⟪B i, B j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp B.orthonormal i j

private theorem stationBasisRelabel_exists (B : HilbertBasis α ℂ H.E)
    (D : HilbertBasis β ℂ K.E) (f : α ≃ β) : ∃ U : Unitary H K, ∀ a, U (B a) = D (f a) := by
  have hD : Total (fun a => D (f a)) := by
    apply (totalSpan _).mpr
    have hr : Set.range (fun a => D (f a)) = Set.range D := f.surjective.range_comp D
    rw [hr]
    exact (totalSpan _).mp (basisTotal D)
  apply totalEquiv (basisTotal B) hD
  ext i j
  simp only [Matrix.gram_apply, stationBasis_inner]
  by_cases h : i = j
  · simp only [h, ite_true]
  · have hf : f i ≠ f j := fun h' => h (f.injective h')
    simp only [h, hf, ite_false]

/-- Implement a permutation of physical orthonormal labels on the full carriers. -/
def stationBasisRelabel (B : HilbertBasis α ℂ H.E) (D : HilbertBasis β ℂ K.E)
    (f : α ≃ β) : Unitary H K :=
  (stationBasisRelabel_exists B D f).choose

theorem stationBasisRelabel_apply (B : HilbertBasis α ℂ H.E) (D : HilbertBasis β ℂ K.E)
    (f : α ≃ β) (a : α) : stationBasisRelabel B D f (B a) = D (f a) :=
  (stationBasisRelabel_exists B D f).choose_spec a

abbrev stationRegisterBasis (α : Type) [Fintype α] : HilbertBasis α ℂ (Register α).E :=
  (EuclideanSpace.basisFun α ℂ).toHilbertBasis

theorem stationRegisterBasis_ket [Fintype α] (i : α) : stationRegisterBasis α i = ket i :=
  congrFun (EuclideanSpace.basisFun α ℂ).coe_toHilbertBasis i

/-- The numerical level has physical charge ℏ times the level divided by L. -/
abbrev stationBasisSpectrum (c : Constants) (B : HilbertBasis α ℂ H.E)
    (L : ℝ) (e : α → ℝ) : Spectrum H :=
  basisSpectrum B (fun i => c.hbar / L * e i)

theorem stationBasisSpectrum_nonnegative (c : Constants) (B : HilbertBasis α ℂ H.E)
    {L : ℝ} (hL : 0 < L) (e : α → ℝ) (he : ∀ i, 0 ≤ e i) :
    (stationBasisSpectrum c B L e).nonnegative :=
  (basisDiagonal B (fun i => c.hbar / L * e i)).nonnegative (basisTotal B)
    (fun i => mul_nonneg (div_nonneg c.quantum.le hL.le) (he i))

theorem stationLevelPhase (c : Constants) (L t e : ℝ) :
    forward c.hbar t (c.hbar / L * e) = cis (-t * e / L) := by
  have hh := c.quantum.ne'
  rw [forwardWave]
  unfold wave cis
  congr 2
  field_simp

/-- An exact eigenvector of the physical graph and of every free wait. -/
def stationBasisLevel (c : Constants) (B : HilbertBasis α ℂ H.E) (L : ℝ)
    (e : α → ℝ) (i : α) (he : 0 ≤ e i) :
    StationFlags.Level (c := c) (stationBasisSpectrum c B L e) L (e i) where
  vector := B i
  unit := B.orthonormal.1 i
  nonnegative := he
  graph := (basisDiagonal B (fun j => c.hbar / L * e j)).graphAt freqMeas i
  phase := by
    intro t
    rw [(basisDiagonal B (fun j => c.hbar / L * e j)).boundedAt (forwardBB c.hbar t) i,
      stationLevelPhase]

/-- The finite ket is the unit vector of its ordinary register basis. -/
theorem stationPointer_ket [Fintype α] (i j : α) :
    StationFlags.pointer (ket i) (ket j) = if i = j then ket j else 0 := by
  unfold StationFlags.pointer
  rw [InnerProductSpace.rankOne_apply]
  have h : ⟪ket i, ket j⟫_ℂ = if i = j then 1 else 0 := by
    rw [← stationRegisterBasis_ket i, ← stationRegisterBasis_ket j]
    exact stationBasis_inner (stationRegisterBasis α) i j
  rw [h]
  by_cases h : i = j <;> simp [h]

variable {Slot : Type} [Fintype Slot]

abbrev StationFlagRegister (Slot : Type) [Fintype Slot] := Register (Bool × Slot)

abbrev stationFlagBasis (Slot : Type) [Fintype Slot] :
    HilbertBasis (Bool × Slot) ℂ (StationFlagRegister Slot).E :=
  stationRegisterBasis (Bool × Slot)

/-- Read the true bit without measuring its slot. -/
def stationFlagOn : Op (StationFlagRegister Slot) :=
  ∑ s : Slot, StationFlags.pointer (ket (true, s))

theorem stationFlagOn_ket (q : Bool × Slot) :
    stationFlagOn (ket q) = if q.1 then ket q else 0 := by
  rcases q with ⟨y, s⟩
  have hs (t : Slot) := stationPointer_ket (true, t) (y, s)
  simp only [stationFlagOn, sum_apply]
  simp_rw [hs]
  cases y <;> simp [Finset.sum_ite_eq']

/-- Retuning only swaps the two designated false slots. -/
def stationFlagRotation (nominal out : Slot) : Unitary (StationFlagRegister Slot) (StationFlagRegister Slot) :=
  stationBasisRelabel (stationFlagBasis Slot) (stationFlagBasis Slot)
    (Equiv.swap (false, nominal) (false, out))

theorem stationFlagRotation_ket (nominal out : Slot) (q : Bool × Slot) :
    stationFlagRotation nominal out (ket q) = ket (Equiv.swap (false, nominal) (false, out) q) := by
  rw [← stationRegisterBasis_ket q]
  unfold stationFlagRotation
  rw [stationBasisRelabel_apply, stationRegisterBasis_ket]

theorem stationFlagRotation_true (nominal out slot : Slot) :
    stationFlagRotation nominal out (ket (true, slot)) = ket (true, slot) := by
  rw [stationFlagRotation_ket, Equiv.swap_apply_of_ne_of_ne] <;> simp

theorem stationFlagRotation_final (nominal out : Slot) :
    stationFlagRotation nominal out (ket (false, nominal)) = ket (false, out) := by
  rw [stationFlagRotation_ket, Equiv.swap_apply_left]

omit [Fintype Slot] in
theorem stationFlagRotation_bit (nominal out : Slot) (q : Bool × Slot) :
    (Equiv.swap (false, nominal) (false, out) q).1 = q.1 := by
  by_cases hn : q = (false, nominal)
  · simp [hn]
  · by_cases ho : q = (false, out)
    · simp [ho]
    · rw [Equiv.swap_apply_of_ne_of_ne hn ho]

theorem stationFlagRotation_read (nominal out : Slot) :
    Commute (unitaryOp (stationFlagRotation nominal out)) (stationFlagOn (Slot := Slot)) := by
  show unitaryOp (stationFlagRotation nominal out) * stationFlagOn =
    stationFlagOn * unitaryOp (stationFlagRotation nominal out)
  apply onTotal (basisTotal (stationFlagBasis Slot))
  intro q
  rw [stationRegisterBasis_ket]
  change stationFlagRotation nominal out (stationFlagOn (ket q)) =
    stationFlagOn (stationFlagRotation nominal out (ket q))
  rw [stationFlagOn_ket, stationFlagRotation_ket, stationFlagOn_ket, stationFlagRotation_bit]
  split
  · exact stationFlagRotation_ket nominal out q
  · exact map_zero _

end QG.Scalar.Measurements.Stations
