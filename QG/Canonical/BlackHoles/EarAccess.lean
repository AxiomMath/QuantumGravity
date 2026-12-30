import QG.ScalarModel.BlackHoles.Listen

/-! The full oscillator algebra is compared on orthonormal lists. Fixed moments use the
number-capped physical output for every list. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexOrder

namespace QG.Canonical.EarAccess
open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw

variable {c : Constants} {x : Realized c} {n : ℕ}

def orthonormal (g : Fin n → Amp) : Prop :=
  ∀ i j, pairAmp (g i) (g j) = if i = j then 1 else 0

def numberClip (x : Realized c) (R : ℝ) (A : Op x.H) : Op x.H :=
  let Q := x.F.number.P (Set.Icc 0 (R ^ 5))
  Q * A * Q + ev x.o A • (1 - Q)

/-- Read a scalar observable against an idle effect on the same input state.
The positive contractive matrices include off-diagonal idle coherences. -/
def idleRead {A B : Hilbert} {m : ℕ} (ρ : Density (Idle A (Fin m)))
    (C : Fin m → Fin m → ℂ) (Φ : Pull A B) (P : Op B) : ℂ :=
  ∑ i, ∑ j, block ρ i j (Φ (C i j • P))

def idleEffect (A : Hilbert) {m : ℕ} (C : Fin m → Fin m → ℂ) : Prop :=
  MatrixPositive (fun i j => C i j • (1 : Op A)) ∧
    matrixBound (fun i j => C i j • (1 : Op A))

/-- Absolute integrability is checked against each actual law, before taking
its ordinary signed moment. -/
def momentComparison (μ ν : Measure ℝ) (K : ℕ) (ε : ℝ) : Prop :=
  ∀ k ≤ K, Integrable (fun a => a ^ k) μ ∧ Integrable (fun a => a ^ k) ν ∧
    |(∫ a, a ^ k ∂μ) - ∫ a, a ^ k ∂ν| ≤ ε

/-- The two spectral measures are the pulls of the same quadrature with the
idle effect. The physical channel has already saturated the output, while
the ordinary comparison has no number or spectral-value cut. -/
def reachedMoments (w : Field x) (V : Iso Letters x.H) (g : Fin n → Amp)
    (E : Channel x.H x.H) (K : ℕ) (ε : ℝ) : Prop :=
  ∀ (z : Phases n), ‖z‖ ≤ 1 → ∀ m (ρ : Density (Idle Letters (Fin m))) C,
    idleEffect Letters C →
    let D := w.freeΦ (linearAxis g z)
    ∃ μ ν : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      (∀ S, MeasurableSet S →
        (μ.real S : ℂ) = idleRead ρ C (isometry V ∘ E.pull) (D.P S) ∧
          (ν.real S : ℂ) = idleRead ρ C (isometry V ∘ pullOp x.J.symm) (D.P S)) ∧
      momentComparison μ ν K ε

def blankMoments (w : Field x) (g : Fin n → Amp) (E : Channel x.H x.H)
    (K : ℕ) (ε : ℝ) : Prop :=
  ∀ z : Phases n, ‖z‖ ≤ 1 →
    let D := w.freeΦ (linearAxis g z)
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      (∀ S, MeasurableSet S → (μ.real S : ℂ) = ev x.o (E.pull (D.P S))) ∧
      momentComparison μ (D.law x.o) K ε

def boundedComparison (w : Field x) (V : Iso Letters x.H) (g : Fin n → Amp)
    (E : Channel x.H x.H) (ε : ℝ) : Prop :=
  let M := generated (Set.range (characteristicRead w true g))
  restrictedError (isometry V ∘ E.pull) (isometry V ∘ pullOp x.J.symm) M ε ∧
    ∀ P ∈ M, ‖P‖ ≤ 1 → ‖ev x.o (E.pull P) - ev x.o P‖ ≤ ε

def test (w : Field x) (V : Iso Letters x.H) (g : Fin n → Amp) (R ε : ℝ) (K : ℕ) : Prop :=
  ∃ E raw : Channel x.H x.H,
    Accessible (shell x (R ^ (3/2 : ℝ)) (6 * R ^ 2)) E.pull ∧
    (∀ A, E.pull A = raw.pull (numberClip x R A)) ∧
    (orthonormal g → boundedComparison w V g E ε) ∧
    reachedMoments w V g E K ε ∧ blankMoments w g E K ε

end QG.Canonical.EarAccess
