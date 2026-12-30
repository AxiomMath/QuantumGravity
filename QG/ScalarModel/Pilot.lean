import QG.ScalarModel.Boundary
import QG.ScalarModel.Laboratory
import QG.ScalarModel.Entanglement

/-! Theorem 10. Geometry from one occupied flight. The same network also gives Theorem 9.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open Null Shares
namespace Stations
variable {c : Constants} {x : Realized c} {w : Field x} {e : Background x} {H : Harmonics}
variable {b : ℝ} {χ : Test} {N : ℕ} {S : History → Tangent} {P : Prior e χ b H}
variable {L C : ℝ} {k : Scale N} {C₅ : Encoder} {T : PilotPlan w P N L C}
variable {A : Slots P k} {E : Code k C₅} {θ : P.box}

def interiorCompact (P : Prior e χ b H) (K : Set Four) :=
  IsCompact K ∧ ∃ u > (0:ℝ), ∀ β : P.box, Metric.thickening u K ⊆ (P.D β.val).domain

def marks (P : Prior e χ b H) (β : P.box) (v : ℝ) :=
  let D := P.D β.val
  let r := Function.invFunOn D.affine (Set.Icc 0 D.rim) (v*D.B)
  (D.B,r,4*Real.pi*r^2,D.q (0,r))

def fitsInterior (T : PilotPlan w P N L C) (ρ : State x.H)
    (β : P.box) (K : Set Four) (n : ℕ) (B : ℝ) :=
  ∃ E : P.box → ℝ, T.rms ρ E ≤ B ∧
    ∀ y : P.box, (∀ p ∈ K, ∀ js : List Index, js.length ≤ n → geometricError β y p js ≤ E y) ∧
      ∀ v ∈ Set.Icc (0:ℝ) 1, ‖marks P y v - marks P β v‖ ≤ E y

def placed (T : PilotPlan w P N L C) (β : P.box) (r : Record) :=
  r ∉ T.miss ∧ ∀ v ∈ Set.Icc (0:ℝ) 1,
    ‖marks P (T.estimate r) v - marks P β v‖ ≤ b/(C*N)

def Accuracy (T : PilotPlan w P N L C) (β : P.box) (ρ : State x.H) (δ : ℝ) :=
  let u := (N:ℝ)^(-4:ℤ)
  T.rms ρ (fun y => ‖y.val-β.val‖) ≤ C*u ∧
  (∀ G, c.G/2 ≤ G → |G-c.G| ≤ u →
    T.rms ρ (fun y => y.val.1/(Real.pi*G) - β.val.1/(Real.pi*c.G)) ≤ C*u) ∧
  (∑ r ∈ T.records, if placed T β r then 0 else T.probability ρ r) ≤ δ

def Survey (U : Network w S P) :=
  (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∃ (h : ℝ → ℝ) (m : Fin 6 → ℝ → ℝ) (K : Fin 6 → ℝ),
      ∀ᶠ n in atTop, ∀ L l d,
        let T := (U.system n L l).pilot d
        T.h₀ = h ∧ Calibrated S T (ε n) ∧ (∀ i, T.K i = K i * frequency (U.N n) i ∧
          (T.arms i 0).sample = m i) ∧
        ∀ β ρ, ∃ σ, Reduced (atPilot T ((U.system n L l).write β)) ρ σ ∧
          Accuracy T β σ (U.δ n)) ∧
  ∀ K, interiorCompact P K → ∀ j, ∃ B > (0:ℝ), ∀ᶠ n in atTop, ∀ L l d β ρ,
    let T := (U.system n L l).pilot d
    ∃ σ, Reduced (atPilot T ((U.system n L l).write β)) ρ σ ∧
      fitsInterior T σ β K j (B*(U.N n:ℝ)^(-4:ℤ))

end Stations
open Stations
variable {c : Constants} {x : Realized c}

def Pilot (w : Field x) (e : Background x) (S : History → Tangent) :=
  ∃ H : Harmonics, ∀ χ, Completion χ → ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ P : Prior e χ b H,
      P.center = (Real.pi*c.G*η^2,a) ∧ BothFaces w S P ∧ ∃ U : Network w S P, Survey U

theorem Pilot.boundary {w : Field x} {e : Background x} {S : History → Tangent}
    (h : Pilot w e S) : Boundary w e S := by
  obtain ⟨H, box⟩ := h
  refine ⟨H, fun χ hχ => (box χ hχ).mono ?_⟩
  intro a ha
  exact ha.mono fun _ hb => hb.mono fun _ ⟨P, c₀, faces, U, _⟩ => ⟨P, c₀, faces, ⟨U⟩⟩

def Experiments (w : Field x) (e : Background x) (S : History → Tangent) (Gm : ℝ) :=
  Laboratory w ∧ Entanglement w Gm ∧ AreaSlope w e Gm ∧ Pilot w e S

end QG.ScalarModel
