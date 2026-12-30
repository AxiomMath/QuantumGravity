import QG.Approximation.FiniteNets.ActionPrices
import QG.Spectral.SparseDisplacement

/-! Label variation via symmetric Weyl products and the actual Stone generator. No derivative of a clipping map is used. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {x y : H.E}
    {z w : Label} {p q l : ℕ} {R C : ℝ}

theorem ray_distance (hy : Graph (D.field z).operator x y) (b : ℝ) :
    dist (pushLabel D (b • z) x) x ≤ ‖y‖ * ‖b‖ := by
  have hb (t : ℝ) (_ : t ∈ uIcc 0 b) : ‖Complex.I • pushLabel D (t • z) y‖ ≤ ‖y‖ := by
    rw [norm_smul,Complex.norm_I,one_mul,pushLabel,LinearIsometryEquiv.norm_map]
  have hm := (convex_uIcc (𝕜 := ℝ) 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (stoneAlong (D.stone z) hy t).2.hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  rw [dist_eq_norm]
  simpa only [pushLabel,zero_smul,Cutoffs.displacementZero,sub_zero] using hm

theorem push_distance (hw : Cutoffs.HalfStep D) (hy : Graph (D.field (z-w)).operator x y)
    {u : H.E} (hu : Graph (D.field (z-w)).operator (pushLabel D w x) u) :
    dist (pushLabel D z x) (pushLabel D w x) ≤ ‖y‖ + ‖u‖ := by
  let r := (1/2:ℝ) • (z-w)
  have he : w + (r+r) = z := by unfold r; module
  have ht : pushLabel D r (pushLabel D w (pushLabel D r x)) = pushLabel D z x :=
    (hw w r x).trans (congrArg (fun f => pushLabel D f x) he)
  have hi {a b : H.E} (h : Graph (D.field (z-w)).operator a b) :
      dist (pushLabel D r a) a ≤ ‖b‖ :=
    (ray_distance h (1/2)).trans (mul_le_of_le_one_right (norm_nonneg _) (by norm_num))
  rw [← ht]
  apply (dist_triangle _ (pushLabel D r (pushLabel D w x)) _).trans
  rw [LinearIsometryEquiv.dist_map,LinearIsometryEquiv.dist_map]
  exact add_le_add (hi hy) (hi hu)

theorem read_sub (hs : Preserved (current D) (regularSet D.energy))
    (hw : Cutoffs.HalfStep D) (hx : x ∈ regularSet D.energy) (z w : Label) :
    readLabel D z x - readLabel D w x = readLabel D (z-w) x := by
  have h := Cutoffs.fieldShift hw (read_graph hs hx z) (read_graph hs hx w) (-1)
  rw [show z + (-1:ℝ) • w = z-w by module,neg_one_smul,← sub_eq_add_neg] at h
  exact graphUnique h (read_graph hs hx _)

theorem Price.norm (a : Price D p q l R C)
    (hs : Preserved (current D) (regularSet D.energy)) (hx : x ∈ regularSet D.energy)
    (z : Label) :
    ‖readLabel D z x‖ ≤ C * ‖gauge l z‖ * grade D.energy q x :=
  (le_grade D.positive (hs.act hx [.field z]) p).trans (a.field z x hx)

end QG.Approximation
