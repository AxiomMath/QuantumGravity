import QG.Boson.SpinForm
import QG.Boson.WickForm
import QG.Boson.LabelShift

/-! A white form for the actual curvature and matter density. Its first
contraction has a square bound uniform over all orthonormal frames. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Boson
open ScalarModel

abbrev WhiteTrilinear := RealTrilinear ↥realFrameSpace

def contractionCost (C : ℝ) : ℝ :=
  (Fintype.card (Spins 3) : ℝ)^2 * C^2 * ∫ k, shellMajorant 0 k ^ 2

theorem contractionCost_nonneg (C : ℝ) : 0 ≤ contractionCost C := by
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

theorem contractionCost_limit (C : ℝ) :
    Tendsto (fun n : ℕ => contractionCost C / 2 ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- The trilinear polarization has the primitive itself on the diagonal.
The third differential, in these coordinates, is six times A. -/
structure Shear (c : Constants) where
  cut : ShearCut
  C : ℝ
  pos : 0 < C
  K : Shell 3 → Spins 3 → ℂ
  measurable : ∀ a, Measurable (fun k => K k a)
  bound : ∀ k a i, ‖K k a‖ ≤ C * shellMajorant cut.first (k i)
  A : WhiteTrilinear
  eval : ∀ u v w, A u v w = (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => K k a) (frameRep u) (frameRep v) (frameRep w) p).re
  swap₁ : ∀ u v w, A u v w = A v u w
  swap₂ : ∀ u v w, A u v w = A u w v
  hs : ∀ (b : WhiteBasis) u,
    Summable (fun ij : ℕ × ℕ => A u (b ij.1) (b ij.2) ^ 2) ∧
    (∑' ij : ℕ × ℕ, A u (b ij.1) (b ij.2) ^ 2) ≤
      contractionCost C / 2 ^ cut.first * ‖u‖ ^ 2
  integrable : ∀ f, Amplitude f → Integrable (cutDensity c cut (white c.hbar f))
  diagonal : ∀ u : realFrameSpace, primitive c cut (white c.hbar (frameRep u)) = A u u u

set_option maxHeartbeats 900000 in
theorem shear_exists (c : Constants) :
    ∃ C : ℝ, 0 < C ∧ ∀ cut, ∃ a : Shear c, a.cut = cut ∧ a.C = C := by
  obtain ⟨C, hc, h⟩ := white_symbol c
  refine ⟨C, hc, fun cut => ?_⟩
  obtain ⟨K, hk, hp, hb, hi⟩ := h cut
  obtain ⟨A, hA, h₁, h₂, hs⟩ :=
    spin_form hk hp ((shellMajorant_mem cut.first).const_mul C) hb
  have heq : (Fintype.card (Spins 3) : ℝ)^2 * (∫ k, (C * shellMajorant cut.first k)^2) =
      contractionCost C / 2 ^ cut.first := by
    simp only [mul_pow, integral_const_mul, shellMajorant_sq cut.first, contractionCost]
    ring
  refine ⟨⟨cut, C, hc, K, hk, hb, A, hA, h₁, h₂, ?_, fun f hf => (hi f hf).1, ?_⟩, rfl, rfl⟩
  · intro b u
    rw [← heq]
    exact hs b u
  intro u
  rw [primitive, (hi _ (frameRep_real u).1).2]
  exact (hA u u u).symm

/-- Explicit index in terms of the single-leg constant and an arbitrary
positive tolerance for the square bound. -/
def firstIndex (h C ε : ℝ) : ℕ := 300 + ⌈max (2*h) (contractionCost C / ε)⌉₊

theorem firstIndex_bound (h C : ℝ) {ε : ℝ} (he : 0 < ε) :
    let n := firstIndex h C ε
    300 ≤ n ∧ 2 * h < (2 : ℝ) ^ n ∧ contractionCost C / 2 ^ n < ε := by
  let n := firstIndex h C ε
  have hn : max (2*h) (contractionCost C / ε) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have hp : (n : ℝ) < 2 ^ n := by
    have hl := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) n
    rw [show (1:ℝ) + 1 = 2 by norm_num] at hl
    linarith
  refine ⟨Nat.le_add_right _ _, (le_max_left _ _).trans_lt (hn.trans_lt hp), ?_⟩
  rw [div_lt_iff₀ (by positivity), mul_comm ε]
  exact (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt (hn.trans_lt hp))

def lateShear (c : Constants) : Shear c :=
  let C := (shear_exists c).choose
  let n := firstIndex c.hbar C (c.hbar^2 / 36)
  ((shear_exists c).choose_spec.2 (dyadicCut n)).choose

theorem lateShear_spec (c : Constants) :
    let a := lateShear c
    a.cut = dyadicCut (firstIndex c.hbar a.C (c.hbar^2 / 36)) ∧
    300 ≤ a.cut.first ∧ 2 * c.hbar < (2 : ℝ) ^ a.cut.first ∧
    contractionCost a.C / 2 ^ a.cut.first < c.hbar^2 / 36 := by
  let C := (shear_exists c).choose
  let n := firstIndex c.hbar C (c.hbar^2 / 36)
  have hc : (lateShear c).cut = dyadicCut n ∧ (lateShear c).C = C :=
    ((shear_exists c).choose_spec.2 (dyadicCut n)).choose_spec
  dsimp only
  rw [hc.1, hc.2]
  have := c.quantum
  exact ⟨rfl, firstIndex_bound c.hbar C (by positivity)⟩

end QG.Boson
