import QG.ScalarModel.Oscillators

/-! Theorem 1 · Scalar tests before choosing any embeddings. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

abbrev Words := Word Label
abbrev Coeff := Words →₀ ℂ

def oneWord (w : Words) : Coeff := Finsupp.single w 1

def coherent (c : Coeff) : Prop :=
  ∀ w ∈ c.support, ∃ z, w = [.disp z]

def VacuumAverage (k : Gram Label) : Prop :=
  ∀ w u, Tendsto (fun T : ℝ =>
    (∫ t in Set.Icc (-T) T, k w (.wait t :: u)) / (2 * T : ℂ))
    atTop (𝓝 (k w [] * k [] u))

/-- Finite liminf at the puncture. K1 supplies a nonnegative numerator. -/
def FieldTest (k : Gram Label) : Prop :=
  ∀ z : Label, ∃ C : ℝ, ∃ᶠ b in 𝓝[≠] (0 : ℝ),
    (2 - 2 * (k [] [.disp (b • z)]).re) / b ^ 2 ≤ C

def InvariantDomination (k : Gram Label) : Prop :=
  ∀ l : Gram Label, l.PosSemidef → (k - l).PosSemidef →
    (∀ z w u, l (.disp z :: w) (.disp z :: u) = l w u) →
    ∃ c : ℝ, c ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ w u, l w u = c * k w u

def K2 (k : Gram Label) : Prop :=
  VacuumAverage k ∧ FieldTest k ∧ InvariantDomination k

/-- Diagonal measures on *all* finite combinations determine the polarized
measures. Their positive support follows from K1 on these positive arrays. -/
def FourierLaws (hbar : ℝ) (k : Gram Label) (μ : Coeff → Measure ℝ) : Prop :=
  ∀ c, IsFiniteMeasure (μ c) ∧ μ c (Set.Iio 0) = 0 ∧ ∀ t,
    (∫ e, forward hbar t e ∂μ c) =
      QG.form (Matrix.of fun w u => k w (.wait t :: u)) c c

/-- The difference of the two middle measures is four times the real part
of the cross measure. No energy moment of the unsmoothed word is used. -/
def smoothError (μ : Coeff → Measure ℝ) (w c : Coeff) : ℝ :=
  (∫ e, (1 + e) * Real.exp (-2 * e) ∂μ w) -
  ((∫ e, (1 + e) * Real.exp (-e) ∂μ (w + c)) -
   (∫ e, (1 + e) * Real.exp (-e) ∂μ (w - c))) / 2 +
  (∫ e, 1 + e ∂μ c)

def SmoothCore (μ : Coeff → Measure ℝ) : Prop :=
  (∀ c, coherent c → Integrable (fun e => 1 + e) (μ c)) ∧
  ∀ w, ∀ ε : ℝ, 0 < ε → ∃ c, coherent c ∧ |smoothError μ (oneWord w) c| < ε

variable {hbar : ℝ}

def CoherentTails (A : Arrays hbar) : Prop :=
  ∀ z, QG.Targets.FirstMomentTail A.grid.tail fun i =>
    (A.osc i).dyn.energy.law ((A.osc i).dyn.displaced z)

def K3 (A : Arrays hbar) (k : Gram Label) : Prop :=
  CoherentTails A ∧ ∃ μ, FourierLaws hbar k μ ∧ SmoothCore μ

/-- Encode the old signed wait directly as g(−t,0). -/
abbrev Extended := List (Label ⊕ Four)
abbrev Extension := Matrix Extended Extended ℂ

def old : Words → Extended := List.map fun
  | .disp z => .inl z
  | .wait t => .inr (-t, 0)

def ExtendedContinuous (l : Extension) : Prop :=
  ∀ n m : ℕ, Continuous fun p : (Fin n → Label ⊕ Four) × (Fin m → Label ⊕ Four) =>
    l (List.ofFn p.1) (List.ofFn p.2)

def AllContexts (hbar : ℝ) (l : Extension) : Prop :=
  (∀ b u v, l (b :: u) (b :: v) = l u v) ∧
  ∀ u p q : Extended,
    l u (p ++ .inr (0 : Four) :: q) = l u (p ++ q) ∧
    l u (p ++ .inl (0 : Label) :: q) = l u (p ++ q) ∧
    (∀ a b, l u (p ++ .inr a :: .inr b :: q) = l u (p ++ .inr (a + b) :: q)) ∧
    ∀ z w, l u (p ++ .inl z :: .inl w :: q) =
      phase hbar (sigma z w) * l u (p ++ .inl (z + w) :: q)

def OldSpan (l : Extension) : Prop :=
  ∀ v : Extended, ∀ ε : ℝ, 0 < ε → ∃ c : Extended →₀ ℂ,
    (∀ w ∈ c.support, w ∈ Set.range old) ∧
    let d := Finsupp.single v 1 - c
    (QG.form l d d).re < ε ^ 2

def ConeTest (hbar : ℝ) (l : Extension) : Prop :=
  ∀ w, ∃ μ : Measure Four, IsFiniteMeasure μ ∧ μ coneᶜ = 0 ∧
    ∀ a, l (old w) (.inr a :: old w) = ∫ p, character hbar a p ∂μ

def K4 (hbar : ℝ) (k : Gram Label) (l : Extension) : Prop :=
  l.PosSemidef ∧ (∀ w u, l (old w) (old u) = k w u) ∧ ExtendedContinuous l ∧
  AllContexts hbar l ∧ OldSpan l ∧ ConeTest hbar l

structure Tests (A : Arrays hbar) (k : Gram Label) (l : Extension) : Prop where
  continuity : K1 A.net k
  vacuumFields : K2 k
  energy : K3 A k
  momentum : K4 hbar k l

theorem kernelPositive {A : Arrays hbar} {k : Gram Label} {l : Extension}
    (h : Tests A k l) : k.PosSemidef :=
  (boundedLimit h.continuity).kernel.positive

end QG.ScalarModel
