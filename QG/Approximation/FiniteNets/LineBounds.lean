import QG.Approximation.FiniteNets.Coupled

/-! Bounds on each finite sum after applying an arbitrary equal-time prefix on its successive domains. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {F H : Hilbert} {k : ℕ} {x : F.E} {y : H.E} {A : Snapshot F} {B : Snapshot H}
    {f : Fin k → F.E} {v : Fin k → H.E} {δ R M : ℝ}
    {U : Unitary F H}

theorem lineSum_ready {c : Fin k → ℂ} (hf : ∀ i, A.ReadyAt (f i)) :
    A.ReadyAt (lineSum f c x) ∧ ∀ u, A.act u (lineSum f c x) =
      ∑ i, (c i * ⟪f i,x⟫_ℂ) • A.act u (f i) :=
  Snapshot.ReadyAt.sum hf _

def lineCost (k : ℕ) (K R M : ℝ) : ℝ :=
  ∑ _ : Fin k, 2 * (2 * K * (2 * R * M)) * R

theorem lineCost_nonneg {K : ℝ} (hk : 0 ≤ K) (hr : 0 ≤ R) (hm : 0 ≤ M) :
    0 ≤ lineCost k K R M :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem lineSum_coupled {c : Fin k → ℂ} {K : ℝ} {u : List Pulse}
    (hδ : 0 ≤ δ) (hc : ∀ i, ‖c i‖ ≤ K)
    (hf : ∀ i, A.ReadyAt (f i)) (hv : ∀ i, B.ReadyAt (v i))
    (hi : ∀ i, Coupled δ R (U (f i)) (v i))
    (hu : ∀ i, Coupled δ R (U (A.act u (f i))) (B.act u (v i)))
    (hx : Coupled δ M (U x) y) :
    Coupled δ (lineCost k K R M) (U (A.act u (lineSum f c x))) (B.act u (lineSum v c y)) := by
  rw [(lineSum_ready hf).2,(lineSum_ready hv).2,map_sum]
  apply Coupled.sum
  intro i
  rw [map_smul, ← U.inner_map_map (f i) x]
  exact ((Coupled.same hδ (hc i)).smul ((hi i).inner hx)).smul (hu i)

def Accepts (L : Set Label) : ProductLetter → Prop
  | .generator | .time _ => True
  | .displacement z | .field z => z ∈ L

def Pack (L : Set Label) (n : ℕ) (w : List Pulse) : Prop :=
  w.length ≤ n ∧ ∀ a ∈ w, a.label ∈ L

theorem empty_pack (L : Set Label) (n : ℕ) : Pack L n [] :=
  ⟨Nat.zero_le _,fun _ h => by cases h⟩

end QG.Approximation
