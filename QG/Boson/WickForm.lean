import QG.Boson.Cylinder

/-! A real Wick polynomial specified independently of the white basis. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace QG.Boson
open ScalarModel

abbrev WhiteLinear := realFrameSpace →L[ℝ] ℝ
abbrev WhiteBilinear := realFrameSpace →L[ℝ] WhiteLinear

theorem linear_square {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] ℝ) (b : HilbertBasis ℕ ℝ E) :
    Summable (fun i => L (b i) ^ 2) ∧ (∑' i, L (b i) ^ 2) ≤ ‖L‖ ^ 2 := by
  let v := (InnerProductSpace.toDual ℝ E).symm L
  have hv (i : ℕ) : ‖⟪b i,v⟫_ℝ‖ ^ 2 = (L (b i))^2 := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, Real.norm_eq_abs, sq_abs]
  have hn : ‖v‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ _
  simp_rw [← hv, ← hn]
  exact ⟨b.orthonormal.inner_products_summable v, b.orthonormal.tsum_inner_products_le v⟩

structure WickForm where
  B : WhiteBilinear
  L : WhiteLinear
  r : ℝ
  symm : ∀ x y, B x y = B y x
  hs : ∀ b : WhiteBasis, Summable (fun ij : ℕ × ℕ => B (b ij.1) (b ij.2) ^ 2)

namespace WickForm
variable (P : WickForm) (b : WhiteBasis) {n : ℕ}

def matrix (i j : ℕ) := P.B (b i) (b j)

def linear (i : ℕ) := P.L (b i)

def poly (n : ℕ) := wickPrefix (P.matrix b) (P.linear b) P.r n

def moment := 2 * (∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2) + ‖P.L‖ ^ 2 + P.r ^ 2

theorem moment_nonneg : 0 ≤ P.moment b := by
  unfold moment
  positivity

theorem measurable (n : ℕ) : Measurable (P.poly b n) := by
  unfold poly wickPrefix wickPoly wickLinear wickQuad
  fun_prop

theorem mem (n : ℕ) : MemLp (P.poly b n) 2 (gaussLaw 0) := wickPoly_mem _ _ _

theorem bound (n : ℕ) :
    (∫ x, (P.poly b n x)^2 ∂gaussLaw 0) ≤ P.moment b :=
  (wickPrefix_bound (P.matrix b) (P.linear b) P.r (fun _ _ => P.symm _ _) (P.hs b)
    (linear_square P.L b).1 n).trans
      (add_le_add_left (add_le_add_right (linear_square P.L b).2 _) _)

theorem cauchy : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n (h : m ≤ n),
    (∫ x, (P.poly b n x - P.poly b m (initial h x)) ^ 2 ∂gaussLaw 0) < ε :=
  wickPrefix_cauchy (P.matrix b) (P.linear b) P.r (fun _ _ => P.symm _ _) (P.hs b)
    (linear_square P.L b).1

theorem linear_assemble (a : Fin n → ℝ) :
    P.L (assemble b a) = wickLinear (fun i => P.linear b i.val) a := by
  rw [assemble, map_sum]
  exact Finset.sum_congr rfl fun i _ => (P.L.map_smul _ _).trans (mul_comm _ _)

theorem bilinear_assemble (a : Fin n → ℝ) :
    P.B (assemble b a) (assemble b a) =
      ∑ i, ∑ j, P.matrix b i.val j.val * (a i * a j) := by
  rw [assemble, map_sum P.B, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  change a i * (a j * P.B (b i.val) (b j.val)) = P.B (b i.val) (b j.val) * (a i * a j)
  ring

theorem poly_eq (a : Fin n → ℝ) :
    P.poly b n a = P.B (assemble b a) (assemble b a) + P.L (assemble b a) + P.r -
      ∑ i : Fin n, P.B (b i.val) (b i.val) := by
  rw [bilinear_assemble, linear_assemble]
  simp only [poly, wickPrefix, wickPoly, wickQuad, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, matrix]
  ring

def translated (u : realFrameSpace) : WickForm where
  B := P.B
  L := P.L + (2 : ℝ) • P.B u
  r := P.r + P.L u + P.B u u
  symm := P.symm
  hs := P.hs

theorem poly_translate (a : Fin n → ℝ) (v : realFrameSpace) :
    P.poly b n (a + readout b n v) = (P.translated (project b n v)).poly b n a := by
  rw [poly_eq, poly_eq, assemble_add]
  simp only [translated, project, map_add, add_apply,
    smul_apply, smul_eq_mul]
  rw [P.symm (assemble b a) (assemble b (readout b n v))]
  ring

end WickForm
end QG.Boson
