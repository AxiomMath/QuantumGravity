import QG.ScalarModel.BlackHoles.ThermalRead
import QG.ScalarModel.BlackHoles.Trapping

/-! Tests for Theorem 11. Ordered limits for compressed banks and fixed-width monopole
readings, including the noise at finite launch. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}

structure Atlas (D : Set Shape) (J : ℝ) where
  C : ℝ
  d : ℝ
  small : 0 < C ∧ 0 < d ∧ C*d^3 < 1/2
  ref : ∀ δ ∈ Set.Ioo 0 d, ∀ P ∈ D, Reference P δ J C

variable {J C δ : ℝ} {P : Shape}
def hawkingLaw (F : Barrier) (m : ℝ) : Law := fun j k => occupation F j (m*k)
def noise (r : Reference P δ J C) (A : ℝ) :=
  let ρ := (r.evolution.D (r.evolution.launch A)).joinR
  Real.sinh (Real.log (A/ρ))^2

def finiteLaunch (F : Barrier) (r : Reference P δ J C) (A : ℝ) : Law :=
  fun j k => let z := r.escape.mf*k
             Γ F j.type j.degree z*(thermal z + noise r A*(1+2*thermal z))

def through (r : Reference P δ J C) (T τ : ℝ) :=
  ∃ ρ > (0:ℝ),
    let p := (r.evolution.D τ).vr ρ
    0 < p.1 ∧ p.2 = T ∧ r.escape.ray T p.1 = T

def FixedWidth (w : Field x) (F : Barrier) (H : Harmonics) (r : Reference P δ J C) :=
  ∀ n (B : Bank n), (∀ i, B.channel i = monopole) →
    ∀ d : Windowed, ∀ D ≥ (1:ℝ), ∀ ε > (0:ℝ),
      let read := fun W T τ A R h =>
        measured w B H (r.evolution.D τ) d h (bare r w R A)
          (r.evolution.launch A) W T D R ε
      (∀ᶠ W in atTop, ∀ᶠ T in atTop, W+1 < T-D ∧ ∃ τ, through r T τ ∧
        ∀ᶠ A in atTop, ∀ᶠ R in atTop, read W T τ A R (hawkingLaw F r.escape.mf)) ∧
      ∀ A > 4, ∀ᶠ W in atTop, ∀ᶠ T in atTop, W+1 < T-D ∧ ∃ τ, through r T τ ∧
        ∀ᶠ R in atTop, read W T τ A R (finiteLaunch F r A)

variable {D : Set Shape}
def Ordered (w : Field x) (F : Barrier) (H : Harmonics) (a : Atlas D J) :=
  ∀ n (B : Bank n), ∀ d : Windowed, ∀ t ≥ (1:ℝ), ∀ ε > (0:ℝ),
    ∀ᶠ W in atTop, ∀ᶠ u in atTop, W+1 < u-t ∧
      ∀ᶠ Rd in atTop, 2+u+t+W < Rd ∧
        ∀ᶠ A in atTop, 4 < A ∧
          ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ hδ : δ ∈ Set.Ioo 0 a.d, ∀ P hP,
            let r := a.ref δ hδ P hP
            let τ := u+tortoise Rd
            |r.escape.mf-1| < ε ∧ ∃ m, ∃ E : Bank m, compressed B E ∧
              ∀ᶠ R in atTop, measured w E H (r.evolution.D τ) d
                (hawkingLaw F r.escape.mf) (bare r w R A) (r.evolution.launch A) W Rd t R ε

def RegularTests (w : Field x) (F : Barrier) (H : Harmonics) (a : Atlas D J) :=
  Ordered w F H a ∧ ∀ δ hδ, Trapping w D δ J a.C (a.ref δ hδ) ∧
    ∀ P hP, FixedWidth w F H (a.ref δ hδ P hP)

theorem noPolarLoss {n m : ℕ} {B : Bank n} {E : Bank m} (h : compressed B E)
    (j : ModeIndex) (p : j.type ≠ .polar) : E.count j = B.count j := by
  exact le_antisymm (h.2.1 j).1 (by simpa [p] using (h.2.1 j).2)

end BH

end QG.ScalarModel
