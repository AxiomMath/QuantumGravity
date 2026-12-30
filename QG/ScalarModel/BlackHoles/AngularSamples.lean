import QG.ScalarModel.BlackHoles.Outgoing

/-! Volume IV · Profiles valued in a fixed finite harmonic space and arbitrary unit real
harmonics in the quadrupole count. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open scoped Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

namespace Angular
variable {n m : ℕ} {I : Finset ModeIndex}

/-- The Gram condition contracts all harmonic components at the same
centre. The finite set is chosen before varying the size. -/
structure ListAt (I : Finset ModeIndex) (n : ℕ) where
  y : Fin n → ℝ
  offset : Fin n → ℝ
  form : Fin n → ModeIndex → Wave
  smooth : ∀ i, ∀ j ∈ I, positiveBand (form i j)
  gram : ∀ i l, y i = y l →
    (∑ j ∈ I, waveGram (fun k => cis (k*offset i) * form i j k)
      (fun k => cis (k*offset l) * form l j k)) = if i = l then 1 else 0

def regular (D : ℝ → ListAt I n) (T : ℝ) :=
  ∃ K : Band, ∃ B > (0:ℝ), ∃ p : ℕ → ℝ, ∀ᶠ R in atTop, ∀ i,
    |(D R).offset i| ≤ B ∧ (D R).y i ∈ Set.Icc B⁻¹ (T-B⁻¹) ∧
    (∀ l, (D R).y l ≠ (D R).y i → B⁻¹ ≤ |(D R).y i-(D R).y l|) ∧
    ∀ j ∈ I, localized ((D R).form i j) K ∧
      ∀ d : ℕ, ∀ k, ‖iteratedDeriv d ((D R).form i j) k‖ ≤ p d

variable {a : Pair J} {w : Field x} {F : Barrier} {f : Factors x}
variable {d : HighClock x f J} {E : Exhaustion F}

def normalEntry (a : Pair J) (F : Barrier) (b : Bool) (D : ListAt I n) : MatrixN n :=
  fun i l => if D.y i = D.y l then
    ∑ j ∈ I, ∫ k in Set.Ioi (0:ℝ),
      cis (-k*(D.offset l-D.offset i)) * D.form i j k * conj (D.form l j k) *
        occupation F j (muLaw a F b (D.y i)*k)
    else 0

def axes (H : Harmonics) (c : Constants) (D : ListAt I n) (R : ℝ)
    (pos : ℝ → ℝ) (i : Fin n) :=
  dilate (length c R) (∑ j ∈ I, mode H j fun k =>
    cis (k*(D.offset i-pos (D.y i))) * D.form i j k)

def quadrupole (D : ListAt I 2) :=
  D.y 0 ∈ Set.Icc (20:ℝ) 40 ∧ D.y 1 ∈ Set.Icc (60:ℝ) 80 ∧
  ∃ (b : ModeIndex → ℝ) (g : Fin 2 → Wave), (∑ j ∈ I, b j^2) = 1 ∧
    (∀ j ∈ I, b j ≠ 0 → j.type = .odd ∧ j.degree = 2) ∧
    ∀ i, unitWave (g i) ∧ tsupport (g i) ⊆ Set.Ioo (0.42:ℝ) 0.45 ∧
      ∀ j ∈ I, D.form i j = b j • g i

def packets (H : Harmonics) (Y : Analysis w a d) (b : Travel E d.s) (i : Bool) :=
  ∀ m (V : ℝ → Iso (Dits m) x.H), occupied x V → ∀ I : Finset ModeIndex,
    (∀ T ∈ Set.Ioc (0:ℝ) 120, ∀ n (D : ℝ → ListAt I n), regular D T →
      ∀ k, ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ optical : Bool, ∃ p g,
        (∀ y ∈ Set.range (D R).y, if optical then endpoints Y b i R (T*R^3) (y*R^3) (p y*R)
          else p y = R^2*(T-y)) ∧ ortho (axes H c (D R) R p) g ε ∧
        thermalTest w g (normalEntry a F i (D R)) (carry a w i (V R) R (T*R^3)) k ε) ∧
    ∀ D : ℝ → ListAt I 2, regular D 100 → (∀ᶠ R in atTop, quadrupole (D R)) →
      ∀ k, ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∃ g,
        ortho (axes H c (D R) R (fun y => R^2*(100-y))) g ε ∧
        clicks w g (normalEntry a F i (D R)) (carry a w i (V R) R (100*R^3)) k ε

def single (u : ModeIndex) (D : Sample n) (h : ∀ i, D.channel i = u) :
    ListAt {u} n where
  y := D.y
  offset := D.offset
  form i _ := D.g i
  smooth i _ _ := D.smooth i
  gram i l same := by
    rw [Finset.sum_singleton]
    exact D.bank i l same ((h i).trans (h l).symm)

theorem oneHarmonic (u : ModeIndex) (D : Sample n) (h : ∀ i, D.channel i = u) (i : Bool) :
    normalEntry a F i (single u D h) = outgoingLaw a F i D := by
  funext j l
  simp only [single, normalEntry, outgoingLaw, spectrumAt, h, Finset.sum_singleton,
    and_true]

theorem separated (D : ListAt I n) (b : Bool) (i l : Fin n) (h : D.y i ≠ D.y l) :
    normalEntry a F b D i l = 0 := by simp [normalEntry, h]

end Angular

end BH

end QG.ScalarModel
