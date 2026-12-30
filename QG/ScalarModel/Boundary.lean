import QG.ScalarModel.PilotTests

/-! Theorem 9. All masks on a single write with one pilot per retained disk. -/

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

def SpaceBudget {A B : Hilbert} (Φ : Pull A B) (bits : ℝ) : Prop :=
  ∃ n : ℕ, log2 n ≤ bits ∧ 0 < n ∧
    ∃ V : Iso (Dits n) B, Φ (projector V) = 1

def instrumentCost (D : Reader w S A T) (W : Writer w S P A E θ L C) : Prop :=
  let B := C*(N:ℝ)^3
  SpaceBudget W.ports B ∧ SpaceBudget (W.written ∘ W.lab.split.right.pull) B ∧
    log2 T.records.card ≤ B ∧ ∀ M, T.disk ∈ M →
      SpaceBudget (received D W M) B ∧ Accessible (memoryAlgebra D M) (D.decoded M).pull

structure Installation (w : Field x) (S : History → Tangent)
    (P : Prior e χ b H) (k : Scale N) (E : Code k C₅) (L C : ℝ) where
  ports : Slots P k
  axes : ∀ β, boundedAxes k b C fun i s =>
    (P.right β.val β.property).f (ports.sample β i s)
  write : ∀ β, Writer w S P ports E β L C
  pilot : Fin 5 → PilotPlan w P N L C
  plate : ∀ d, (pilot d).disk = d
  get : ∀ d, Reader w S ports (pilot d)

def Sound (U : Installation w S P k E L C) (δ : ℝ) :=
  ∀ β : P.box, let W := U.write β
               MarkAccess W δ ∧ ∀ d, OnTrial (U.get d) W δ ∧
                instrumentCost (U.get d) W ∧
                ∀ ρ, ∃ σ, Reduced (atPilot (U.pilot d) W) ρ σ ∧
                  PilotPrice (U.pilot d) σ (stateMean W.field x.D.energy)

structure Network (w : Field x) (S : History → Tangent) (P : Prior e χ b H) where
  C : ℝ
  N : ℕ → ℕ
  k : (n : ℕ) → Scale (N n)
  C₅ : Encoder
  fiveSites : FiveCode C₅
  large : 1 ≤ C ∧ Tendsto N atTop atTop ∧ Tendsto (fun n => (k n).s) atTop atTop
  count : ∀ n, Adequate (k n) C ∧ (N n:ℝ)^3/C ≤ (k n).qubits ∧ (k n).qubits ≤ C*(N n:ℝ)^3
  level : ∀ n, (k n).level = (k 0).level
  E : ∀ n, Code (k n) C₅
  scale : ℕ → ℝ
  threshold : ∀ n, 0 < scale n
  system : ∀ n L, scale n ≤ L → Installation w S P (k n) (E n) L C
  δ : ℕ → ℝ
  errors : rapid atTop (fun n => N n) δ ∧ ∀ n, 0 ≤ δ n
  delivery : ∀ᶠ n in atTop, ∀ L h, Sound (system n L h) (δ n)

def AtFace {z : Label} {D : Diamond e b z} {t : Bool}
    (w : Field x) (S : History → Tangent) (J : Inverse H D t C) :=
  Equivalence w J S ∧ PatchCommutation w J S ∧
    ∀ K, IsCompact K → K ⊆ D.slab → ∀ t ∈ K, ∃ (R p : ℝ → ℝ → ℝ),
      ∀ r ∈ Set.Icc (b/7) (b/6), p 0 r = 1 ∧ movingRadius D.g R p t r

def BothFaces (w : Field x) (S : History → Tangent) (P : Prior e χ b H) :=
  (∃ D : Diamond e b 0, ∃ J : Inverse H D false P.C, AtFace w S J) ∧
  (∀ β : P.box, AtFace w S (P.right β.val β.property)) ∧
    ∃ ε > (0:ℝ), ∀ u ∈ P.layer.range, ∀ β : P.box,
      let D := P.D β.val
      let r := Function.invFunOn D.affine (Set.Icc 0 D.rim) u
      let a := D.q (0,r)
      ε ≤ |a.2 + a.1 - b|

end Stations
open Stations in
def Boundary {c : Constants} {x : Realized c} (w : Field x) (e : Background x) (S : History → Tangent) : Prop :=
  ∃ H : Harmonics, ∀ χ, Completion χ → ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ P : Prior e χ b H,
      P.center = (Real.pi*c.G*η^2,a) ∧ BothFaces w S P ∧ Nonempty (Network w S P)

end QG.ScalarModel
