import QG.Cosmology.Canonical.PlanarGenerator

/-! Volume VI · Bridge and common aperture. The i-th physical edge is fixed before choosing
the states. One block comprises stages I+1 through 2I. -/
noncomputable section
open Filter
open scoped Topology
namespace QG.Canonical.DS
open ScalarModel ScalarModel.DS

structure FitEdges where
  box : ℕ → ℝ
  upper : ℕ → ℝ
  lower : ℕ → ℝ
  boxes : Tendsto box atTop atTop
  large : ∀ i, 1 < box i ∧ box i ^ (2*i) < upper i
  small : ∀ i, lower i ∈ Set.Ioo 0 ((upper i)⁻¹ ^ (2*i))
  next : ∀ i, (lower i)⁻¹ ^ 2 < box (i+1)
  grow : StrictMono upper
  decrease : StrictAnti lower
  exhaust : Tendsto lower atTop (𝓝 0)

variable {n : ℕ} (A : FitEdges)

def slot (i : Fin (n+1)) := n + 2 + i.val

def FitEdges.h (i : Fin (n+1)) := A.lower (slot i)

theorem FitEdges.ordered (n : ℕ) : StrictAnti (A.h (n := n)) :=
  fun _ _ h => A.decrease (Nat.add_lt_add_left (Fin.lt_def.mp h) _)

theorem FitEdges.ceiling (i : Fin (n+1)) :
    0 < A.h i ∧ A.h i ≤ A.h (0 : Fin (n+1)) :=
  ⟨(A.small _).1, (A.ordered n).antitone (Fin.zero_le i)⟩

variable {L : ℝ} {p : Plane} {H : Hilbert} {F : Fock H 1}

def middleBand (G : Generator F p L) (i : Fin (G.e.n+1)) :=
  Set.Icc (G.e.edge i) (L * A.h i) \ (reserve L ∪ G.shell)

def FitEdges.block (G : Generator F p L) (lo hi high : ℝ)
    (middle : ℝ → Unitary H H) :=
  let I := G.e.n + 1
  (I:ℝ) ≤ Real.log (Real.log L) ∧ (A.lower (2*I))⁻¹ ≤ L^((I:ℝ)⁻¹) ∧
  lo = 8 * A.lower (I+1) ∧ hi = A.upper (I+1) ∧ high = L * A.upper (2*I) ∧
  (∀ i, G.e.edge i < L * A.h i ∧
    G.shell ⊆ Set.Icc (G.e.edge i) (L * A.h i) ∧
    outside F (middleBand A G i) (G.middle i) ∧ G.middle i F.o = 0) ∧
  ∃ C : Fin I → Unitary H H,
    (∀ i, outside F (middleBand A G i) (unitaryOp (C i))) ∧
    ∀ t ≥ start, unitaryOp (middle t) =
      ∑ i, (G.ref (date t)).proj i * unitaryOp (C i)

theorem FitEdges.block.reaches {A : FitEdges} {G : Generator F p L} {lo hi high : ℝ}
    {C : ℝ → Unitary H H} (b : A.block G lo hi high C) (i : Fin (G.e.n+1)) :
    0 < A.h i ∧ 8 * A.h i ≤ lo ∧ G.e.edge i < L * A.h i := by
  obtain ⟨hp,hmax⟩ := A.ceiling i
  have fixed : lo = 8 * A.h (0 : Fin (G.e.n+1)) := b.2.2.1
  exact ⟨hp, fixed ▸ mul_le_mul_of_nonneg_left hmax (by norm_num), (b.2.2.2.2.2.1 i).1⟩

end QG.Canonical.DS
