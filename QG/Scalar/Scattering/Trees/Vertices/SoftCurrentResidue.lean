import QG.Scalar.Scattering.Radial.SoftPoleNumerator
import QG.Scalar.Scattering.Trees.Vertices.SoftTreeCurrent
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRestrict
import QG.Scalar.Scattering.Trees.Vertices.FourScalarMandelstam

/-! Extract the soft propagators before taking any limit. Complementary
currents use only hard inverse squares, also at zero mark momentum. -/

noncomputable section
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def softCurrentContact (c : Constants) (e : ι ↪ κ) (b : κ) (k : κ → Four) (u : κ → Mode) : ℂ :=
  let J := wardEuler c (k ∘ e) (wardPartial c (k ∘ e) (u ∘ e) 1)
  softContract (J univ) (u b)

def softCurrentResidue (c : Constants) (e : ι ↪ κ) (b : κ) (a : ι)
    (k : κ → Four) (u : κ → Mode) : ℂ :=
  let J := wardEuler c (k ∘ e) (wardPartial c (k ∘ e) (u ∘ e) 1)
  softContract (J (univ \ {a})) (pairSeedNumerator c k u {e a,b})

omit [DecidableEq ι] in
private theorem softPartner_ne {e : ι ↪ κ} {b : κ}
    (he : univ.map e = univ.erase b) (a : ι) : e a ≠ b := by
  have hm : e a ∈ univ.map e := mem_map.mpr ⟨a,mem_univ _,rfl⟩
  rw [he] at hm
  exact (mem_erase.mp hm).1

omit [Fintype κ] in
/-- A signed hard momentum is used directly. For an outgoing leg both
its energy and its spatial momentum are negative in this formula. -/
theorem softSignedSquare {a b : κ} (k : κ → Four) (hab : a ≠ b)
    (ha : minkowski (k a) (k a) = 0) (q : Space3) (hq : k b = -nullVec q) :
    squareMass k {a,b} = 2 * ‖q‖ * ((k a).1 - ⟪(k a).2,unitDirection q⟫_ℝ) := by
  have hb : minkowski (k b) (k b) = 0 := by
    rw [hq]
    simp only [minkowski, Prod.fst_neg, Prod.snd_neg, nullVec, inner_neg_neg,
      real_inner_self_eq_norm_sq]
    ring
  rw [squareMass_two_null k hab ha hb, hq]
  have hdir : ‖q‖ • unitDirection q = q := by
    by_cases hq' : q = 0
    · simp [hq']
    rw [unitDirection, smul_inv_smul₀ (norm_ne_zero_iff.mpr hq')]
  have hid : ‖q‖ * ⟪(k a).2,unitDirection q⟫_ℝ = ⟪(k a).2,q⟫_ℝ := by
    rw [← real_inner_smul_right, hdir]
  simp only [minkowski, Prod.fst_neg, Prod.snd_neg, nullVec, inner_neg_right]
  linear_combination 2 * hid

/-- The full finite action is a sum of a regular term and exactly four
external denominators with their hard currents. -/
theorem softCurrent_expansion (c : Constants) (e : ι ↪ κ) (b : κ)
    (he : univ.map e = univ.erase b) (k : κ → Four) (u : κ → Mode)
    (hcard : Fintype.card κ = 5) (hzero : ∑ a, k a = 0)
    (hn : ∀ a, minkowski (k a) (k a) = 0) (h : ∀ a, CovariantScreen (k a) (u a).1)
    (hpair : ∀ A : Finset κ, A.card = 2 → squareMass k A ≠ 0)
    (q : Space3) (hq : k b = -nullVec q) :
    tree c k u = softCurrentContact c e b k u +
      ∑ a, ((2 * ‖q‖ * ((k (e a)).1 - ⟪(k (e a)).2,unitDirection q⟫_ℝ))⁻¹ : ℝ) *
        softCurrentResidue c e b a k u := by
  have hfree (a) : wardEuler c k (jetSeed u) {a} = 0 :=
    seedEuler_null c k u a (hn a) (h a).1 (h a).2.1 (h a).2.2
  rw [softFive_current c k u b hcard hzero (fun a => (h a).1) hfree hpair,
    sdiff_singleton_eq_erase, ← he, sum_map, softRestrict_current]
  refine congrArg (_ + ·) (sum_congr rfl fun a _ => ?_)
  have hc : (univ \ {a}).map e = univ \ {e a,b} := by
    rw [sdiff_singleton_eq_erase, map_erase, he]
    ext d
    simp [and_comm]
  rw [softSignedSquare k (softPartner_ne he a) (hn _) q hq, ← hc, softRestrict_current]
  rfl

/-- The numerator of each pole at zero mark momentum is the TT symbol
times the entire four-point action. No propagator containing b has to
be invertible at this evaluation. -/
theorem softCurrent_symbol (c : Constants) (e : ι ↪ κ) (b : κ)
    (he : univ.map e = univ.erase b) (a : ι) (k : κ → Four) (u : κ → Mode)
    (hcard : Fintype.card ι = 4) (hzero : ∑ a, k (e a) = 0)
    (hn : ∀ a, minkowski (k a) (k a) = 0) (h : ∀ a, CovariantScreen (k a) (u a).1)
    (hpair : ∀ A : Finset ι, A.card = 2 → squareMass (k ∘ e) A ≠ 0)
    (hk : k b = 0) (l : Space3) (i j : Axis) (hu : u b = basisMode l (.inl (i,j))) :
    softCurrentResidue c e b a k u =
      ((c.vertex : ℂ) *
        (TTproject l (Matrix.of fun d f => (k (e a)).2 d * (k (e a)).2 f) i j : ℝ)) *
      tree c (k ∘ e) (u ∘ e) := by
  have hfree (a) : wardEuler c (k ∘ e) (jetSeed (u ∘ e)) {a} = 0 :=
    seedEuler_null c (k ∘ e) (u ∘ e) a (hn (e a)) (h (e a)).1 (h (e a)).2.1 (h (e a)).2.2
  obtain ⟨hJ,hg⟩ := softFour_current c (k ∘ e) (u ∘ e) a hcard hzero
    (fun d => (h (e d)).1) hfree hpair
  obtain ⟨y,hy⟩ := softPoleNumerator c k u hn h (softPartner_ne he a) hk l i j hu
  have hp : derivativeMultiplier k {e a} = derivativeMultiplier (k ∘ e) {a} := by
    funext i
    simp only [derivativeMultiplier, sum_singleton, Function.comp_apply]
  simp only [softCurrentResidue, hy, hp, softContract_add, softContract_smul, hg,
    add_zero, ← hJ, Function.comp_apply]

end QG.Scalar.Scattering
