import QG.ScalarModel.BlackHoles.FreshWrite

/-! Volume IV · Capture and recovery. The receiver acts on the specified number states of
the two trapped oscillators and uses a fixed default on their complementary number
patterns. -/

noncomputable section
open Filter TopologicalSpace
open scoped Classical InnerProductSpace

namespace QG.Canonical.NumberRails

open QG.ScalarModel

abbrev Pattern := Fin 2 → ℕ

private abbrev NumberSpace := lp (fun _ : Pattern => ℂ) 2

private instance : SeparableSpace NumberSpace := by
  let finiteSum (s : Finset Pattern) (f : s → ℂ) : NumberSpace :=
    ∑ i : s, lp.single 2 i.1 (f i)
  let D := ⋃ s : Finset Pattern, Set.range (finiteSum s)
  have hD : IsSeparable D := by
    refine IsSeparable.iUnion fun s => isSeparable_range ?_
    exact continuous_finsetSum _ fun i _ =>
      (lp.isometry_single (p := 2) (E := fun _ : Pattern => ℂ) i.1).continuous.comp
        (continuous_apply i)
  have hdense : Dense D := by
    intro v
    refine mem_closure_of_tendsto (lp.hasSum_single (by simp) v) (Eventually.of_forall fun s => ?_)
    refine Set.mem_iUnion.mpr ⟨s, fun i => v i.1, ?_⟩
    exact Finset.sum_coe_sort s (fun i => lp.single 2 i (v i))
  exact hdense.isSeparable_iff.mp hD

abbrev Number : Hilbert := .mk NumberSpace

def occupied (i : Fin 2) : Pattern := fun j => if j = i then 1 else 0

theorem occupied_injective : Function.Injective occupied := by
  intro i j h
  by_contra hne
  have hi := congrFun h i
  simp [occupied, hne] at hi

theorem order_occupied (i : Fin 2) : ScalarModel.BH.orderDoublet (occupied i) = i.val := by
  fin_cases i <;> decide

theorem occupied_of_order {p : Pattern} {i : Fin 2}
    (h : ScalarModel.BH.orderDoublet p = i.val) : p = occupied i := by
  have hi := i.isLt
  change (if p 0 + p 1 = 1 then p 1 else if p 0 + p 1 = 0 then 2
    else (p 0 + p 1) * (p 0 + p 1 + 1) / 2 + p 0) = i.val at h
  split at h
  · rename_i hs
    funext j
    fin_cases i <;> fin_cases j <;> simp [occupied] at * <;> omega
  · rename_i hs
    split at h
    · omega
    · rename_i hz
      have hmul : 6 ≤ (p 0 + p 1) * (p 0 + p 1 + 1) :=
        Nat.mul_le_mul (by omega : 2 ≤ p 0 + p 1) (by omega : 3 ≤ p 0 + p 1 + 1)
      omega

def basis (a : Pattern) : Number.E := lp.single 2 a (1 : ℂ)

def letter (a : Pattern) : Qubit.E :=
  ∑ i : Fin 2, if a = occupied i then ket i else 0

@[simp] theorem letter_occupied (i : Fin 2) : letter (occupied i) = ket i := by
  classical
  simp [letter, occupied_injective.eq_iff]

theorem letter_other {a : Pattern} (h : a ∉ Set.range occupied) : letter a = 0 := by
  have h' (i : Fin 2) : a ≠ occupied i :=
    fun e => h ⟨i, e.symm⟩
  simp [letter, h']

def encode (v : Qubit.E) : Number.E :=
  ∑ i : Fin 2, ⟪ket i, v⟫_ℂ • basis (occupied i)

@[simp] theorem encode_ket (i : Fin 2) : encode (ket i) = basis (occupied i) := by
  classical
  have h (j : Fin 2) : ⟪ket j, ket i⟫_ℂ = if j = i then 1 else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal j i
  simp [encode, h, ite_smul]

/-- Test the actual matrix units on 10 and 01. The fixed state is used
on every other occupation, with all cross terms to those patterns zero. -/
structure Readout where
  channel : Channel Number Qubit
  default : State Qubit
  columns : ∀ a b X, ⟪basis a, channel.pull X (basis b)⟫_ℂ =
    ⟪letter a, X (letter b)⟫_ℂ +
      if a = b ∧ a ∉ Set.range occupied then default.read X else 0

theorem Readout.on_rails (D : Readout) (i j : Fin 2) (X : Op Qubit) :
    ⟪basis (occupied i), D.channel.pull X (basis (occupied j))⟫_ℂ =
      ⟪ket i, X (ket j)⟫_ℂ := by
  have h : occupied i ∈ Set.range occupied := ⟨i, rfl⟩
  simp [D.columns, h]

theorem Readout.on_other (D : Readout) {a : Pattern} (h : a ∉ Set.range occupied)
    (X : Op Qubit) :
    ⟪basis a, D.channel.pull X (basis a)⟫_ℂ = D.default.read X := by
  simp [D.columns, letter_other h, h]

variable {c : Constants} {x : Realized c} {w : Field x}

abbrev Others (rails : Fin 2 ↪ Fin 5) := {i : Fin 5 // i ∉ Set.range rails}

/-- Identify the two-oscillator tensor factor inside the actual physical
five-mode frame, retaining the other modes and the original multiplicity. -/
structure Physical (T : OscFrame w (Fin 5)) (rails : Fin 2 ↪ Fin 5) where
  remainder : Hilbert
  rest : (Others rails → ℕ) → Iso T.rem remainder
  split : Split Number remainder x.H
  columns : ∀ n v,
    split.pair (basis (n ∘ rails)) (rest (fun j => n j.val) v) = T.V n v
  algebra : Set.range split.left.pull = T.axes (Set.range rails)
  readout : Readout

def Physical.read {T : OscFrame w (Fin 5)} {rails : Fin 2 ↪ Fin 5}
    (D : Physical T rails) : Pull x.H Qubit := D.split.left.pull ∘ D.readout.channel.pull

def Physical.close {T : OscFrame w (Fin 5)} {rails : Fin 2 ↪ Fin 5}
    (D : Physical T rails) (U : Iso Qubit x.H) (δ : ℝ) : Prop :=
  ∃ v : D.remainder.E, ‖v‖ = 1 ∧
    ∀ z, ‖z‖ ≤ 1 → ‖U z - D.split.pair (encode z) v‖ ≤ δ

theorem Physical.matrix {T : OscFrame w (Fin 5)} {rails : Fin 2 ↪ Fin 5}
    (D : Physical T rails) (n m : Fin 5 → ℕ) (u v : T.rem.E) (X : Op Qubit) :
    ⟪T.V n u, D.read X (T.V m v)⟫_ℂ =
      ⟪basis (n ∘ rails), D.readout.channel.pull X (basis (m ∘ rails))⟫_ℂ *
        ⟪D.rest (fun j => n j.val) u, D.rest (fun j => m j.val) v⟫_ℂ := by
  rw [← D.columns n u, ← D.columns m v]
  unfold Physical.read Function.comp
  rw [D.split.first, D.split.inner]

theorem Physical.read_access {T : OscFrame w (Fin 5)} {rails : Fin 2 ↪ Fin 5}
    (D : Physical T rails) : Accessible (T.axes (Set.range rails)) D.read := by
  intro X
  rw [← D.algebra]
  exact ⟨D.readout.channel.pull X, rfl⟩

end QG.Canonical.NumberRails
