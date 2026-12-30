import QG.Approximation.GramKernels.ReflectedGram
import QG.Approximation.GramKernels.FlagLimit

/-! One finite coherent recipe per list. The two reflections are taken before insertion in any shaped oscillator. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson


variable {k j r : ℕ} {H : Hilbert} {c : Constants} {C : Continuum c.hbar}
    {L : LabelLists} {V : ActivePlane} {D : Dynamics H c.hbar} {ε : ℝ}

abbrev Stamp (r : ℕ) := Mirror × Fin r

structure Recipe (k : ℕ) where
  rank : ℕ
  count : Fin k → ℕ
  factor : ∀ i, Fin rank → Fin (count i) → ℂ
  start : ∀ i, Fin rank → Fin (count i) → Label

namespace Recipe

variable (R : Recipe k)

abbrev Slot (i) := Stamp R.rank × Fin (R.count i)

def coeff (d : Levels k) (i) (a : R.Slot i) :=
  (1/2 : ℂ) * a.1.1.parity (d.sign i) * a.1.1.val (R.factor i a.1.2 a.2)

def shift (i) (a : R.Slot i) := a.1.1.act (R.start i a.1.2 a.2)

def response (d : Levels k) (G : FormPair) (i t : Fin k) (w : List Pulse) :=
  ∑ a : R.Slot i, ∑ b : R.Slot t, conj (R.coeff d i a) * R.coeff d t b *
    samplePair G (R.shift i a) (R.shift t b) w

def Approximates (d : Levels k) (h : ℝ) (A : Snapshot H)
    (L : LabelLists) (j : ℕ) (v : Fin k → H.E) (ε : ℝ) :=
  ∀ i t u w, L.tested j u → L.tested j w →
    dist (R.response d (fullForm h) i t (foldPair u w)) ⟪A.act u (v i),A.act w (v t)⟫_ℂ ≤ ε

end Recipe

namespace Expansion

variable (E : Expansion (c := c) V D k)

structure Coordinates where
  rank : ℕ
  value : ∀ i, Fin rank → Fin (E.count i) → ℂ
  gram : ∀ i t a b, ∑ q, conj (value i q a) * value t q b = ⟪E.ground i a,E.ground t b⟫_ℂ

theorem coordinates_exist : Nonempty E.Coordinates := by
  let F (a : Σ i, Fin (E.count i)) := E.ground a.1 a.2
  let S := Submodule.span ℂ (range F)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (finite_range F)
  let u (i) (a : Fin (E.count i)) : S :=
    ⟨E.ground i a,Submodule.subset_span ⟨⟨i,a⟩,rfl⟩⟩
  let b := stdOrthonormalBasis ℂ S
  refine ⟨⟨_,fun i q a => ⟪b q,u i a⟫_ℂ,?_⟩⟩
  intro i t a z
  simp only [inner_conj_symm]
  exact b.sum_inner_mul_inner (u i a) (u t z)

end Expansion
end QG.Approximation
