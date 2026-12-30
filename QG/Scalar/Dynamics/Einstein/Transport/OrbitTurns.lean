import QG.Scalar.Dynamics.Einstein.Transport.OrbitFaces

/-! Both signed regular changes retain the predicate on actual reached labels. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (TangentBound regularMark xNorm_eq_of_ae xNorm_nonneg xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add amplitude_norm_of_order)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}

structure OrbitTurns (f : Factors X) (A : Shear c) (S : Sectors X.H)
    (P : (ℕ → ℝ) → (ℕ → Amp) → Prop) : Prop where
  forward : ∀ {L : ℕ → ℝ} {a : ℕ → Amp}, Tendsto L atTop atTop → ∀ hl : ∀ n, 0 < L n,
    P L (fun n => scaleKickCentre A (L n) (toAmp c (a n))) →
    BroadEntry c L (fun _ => 1) (fun n => toAmp c (a n)) →
    (∀ᶠ n in atTop, xNorm 0 (toEnergy c (scaleKickCentre A (L n) (toAmp c (a n)))) ≤ 1/2) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (q : ℕ → Amp) (R : ℕ → Tangent),
      P (L ∘ φ) q ∧ OrbitStart f A S (L := L ∘ φ) (fun n => hl (φ n)) (a ∘ φ) q R
  backward : ∀ {L : ℕ → ℝ} {p : ℕ → Amp}, Tendsto L atTop atTop → ∀ hl : ∀ n, 0 < L n,
    P L p → BroadEntry c L (fun _ => 1) p →
    (∀ᶠ n in atTop, xNorm 0 (toEnergy c (p n)) ≤ 1/2) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (x : ℕ → Amp) (V : ℕ → Tangent),
      P (L ∘ φ) x ∧ OrbitReturn f A S (L := L ∘ φ) (fun n => hl (φ n)) (p ∘ φ) x V

end QG.Scalar.Dynamics.Einstein
