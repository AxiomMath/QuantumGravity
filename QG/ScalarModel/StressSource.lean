import QG.ScalarModel.MetricRead

/-! Stationary variation before positive quantization. See `eq:positive-quant` and
`eq:source` in the exposition. -/

noncomputable section
open Filter MeasureTheory
open scoped Matrix.Norms.Frobenius Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

variable {c : Constants} {x : Realized c} {n : ℕ}
variable (w : Field x) (e : Background x) (b : ℕ → Amp)

def MetricSource (m : Metric4) : Prop :=
  HasCompactSupport m ∧ (∀ k : ℕ, ContDiff ℝ k m) ∧ ∀ p, (m p).IsSymm

def orientedStress (m : Metric4) (d : History) (i : ℕ) :=
  let g := waitMetric e d i
  let T := stress g (waitScalar e d i)
  ∫ t in (0 : ℝ)..(waitTime d i), ∫ r,
    contract (m (t,r)) (raise (g (t,r)) (T (t,r))) * massElement (g (t,r))

def Slow (c : Constants) (q : ℝ → ℕ) : Prop :=
  Tendsto q atTop atTop ∧ ∀ m (ε : ℝ), 0 < ε → ∀ᶠ L in atTop,
    (q L : ℝ) ≤ L ^ ε ∧ ∀ j < q L, normAmp (probeWeight c m (coordinate c b j)) ≤ L ^ ε

/-- The perturbation is computed at the same y for both stationary actions.
A rank cutoff has compact support inside the common inverse ball. -/
def Perturbation (m : Metric4) (D : Set History) (i : ℕ) (η : ℝ)
    (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∃ χ : (Fin n → ℝ) → ℝ, HasCompactSupport χ ∧ (∀ k : ℕ, ContDiff ℝ k χ) ∧
    (∀ d ∈ D, ∀ t ∈ interior d i, ∀ᶠ u in 𝓝 (fun j : Fin n =>
      ell c (coordinate c b j) (segment e d i t)), χ u = 1) ∧
    ∀ t u,
      let y := combination b u
      (χ u = 0 → ∀ a, A a t u = 0) ∧
      (χ u ≠ 0 → inBall e.radius y ∧ ∃ v : ℝ → Aux, v 0 = e.lift y ∧
        (∀ r, ContinuousOn (fun a => liftMetric c y (v a) r) (Set.Ioo (-η) η)) ∧
        ∀ a, |a| < η →
          let ma := fun r => a • m (t,r)
          Stationary c y ma (v a) ∧ InverseBound (action c y ma) (v a) η⁻¹ ∧
          A a t u = χ u * (action c y ma (v a) - e.E y))

def fourierWeight (A : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) : ℂ :=
  (∫ z, A z * cis (-(∑ i, ξ i * z i))) / (2 * Real.pi : ℝ) ^ n

def PositiveQuant (L : ℝ) (A : (Fin n → ℝ) → ℝ) (Q : Op x.H) : Prop :=
  HasCompactSupport A ∧ (∀ k : ℕ, ContDiff ℝ k A) ∧ IsSelfAdjoint Q ∧
    ∀ v, let K := fun ξ =>
      let f := rankTest c b ξ
      (fourierWeight A ξ * Real.exp (-normAmp f ^ 2 / (2 * L ^ 2))) •
        w.W (responseProbe L f) v
      Integrable K ∧ Q v = ∫ ξ, K ξ

def SourceFlight (L η : ℝ) (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (U : ℝ → ℝ → Unitary x.H x.H) : Prop :=
  ∀ a, |a| < η → (∀ v, U a 0 v = v) ∧ ∀ t, ∃ Q, PositiveQuant w b L (A a t) Q ∧
    ∀ v, HasDerivAt (fun s => (x.wait (L*s)).symm (U a s v))
      ((-Complex.I * (L ^ 2 / c.hbar : ℝ)) • (x.wait (L*t)).symm (Q (U a t v))) t

def StressTest : Prop :=
  ∀ D, GoodFamily e D → ∀ i m, MetricSource m → Inside D i (tsupport m) → XBasis b →
    ∃ η > (0 : ℝ), ∃ q, Slow b c q ∧
    ∃ (A : ∀ L, ℝ → ℝ → (Fin (q L) → ℝ) → ℝ) (U : ℝ → ℝ → ℝ → Unitary x.H x.H)
      (R : ℝ → ℝ → Op x.H),
      (∀ᶠ L in atTop, Perturbation e b m D i η (A L) ∧ SourceFlight w b L η (A L) (U L) ∧
        ∀ t v, HasDerivAt (fun a => (U L 0 t).symm (U L a t v))
          ((Complex.I * (L ^ 2 / (2 * c.hbar) : ℝ)) • R L t v) 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ d ∈ D,
        let T := R L (waitTime d i)
        let ψ := run w L (atDate d i 0) x.o
        ‖T ψ - (ev x.o T + orientedStress e m d i) • ψ‖ < ε

end QG.ScalarModel
