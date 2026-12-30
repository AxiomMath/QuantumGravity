import QG.Approximation.GramKernels.PivotControl
import QG.Approximation.GramKernels.BandPivot

/-! Pay for one Gram–Schmidt step simultaneously on every mixed column. Only the pivot's original tested columns and the original empty-word matrix are needed. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {H F : Hilbert} {j k : ℕ} {L : LabelLists} {A : Snapshot H}
    {v : Fin k → H.E} {B : Snapshot F} {f : Fin k → F.E} {δ M : ℝ}

theorem Snapshot.ReadyAt.subtract {x y : H.E} (hx : A.ReadyAt x) (hy : A.ReadyAt y)
    (a : ℂ) (u : List Pulse) :
    A.act u (x - a • y) = A.act u x - a • A.act u y := by
  have hs := hy.scale (-a)
  have he := (hx.add hs.1).2 u
  rw [hs.2,neg_smul,neg_smul,← sub_eq_add_neg,← sub_eq_add_neg] at he
  exact he

theorem pivot_price
    (hc : GramClose δ (table B f L j) (table A v L j))
    (ho : Orthonormal ℂ v) (hd : δ ≤ 1/2) (hp : 0 < δ) (hM : 0 < M)
    (hb : ∀ i, ‖table B f L j i‖ ≤ M) (hf : ∀ i, B.ReadyAt (f i)) (i : Fin k)
    (a : SlotTest L j k) :
    dist (table B (pivotAt f i) L j a) (table B f L j a) ≤ δ * (4*M) := by
  obtain ⟨_,hn,hr⟩ := hc.pivot_norm ho hd i
  obtain ⟨w,t⟩ := a
  let r : ℂ := (‖f i‖:ℂ)⁻¹
  have ht : ‖B.act w.val (f i)‖ ≤ M := hb (w,i)
  have hs := (hf i).scale r
  change dist (B.act w.val (pivotAt f i t)) (B.act w.val (f t)) ≤ _
  rw [dist_eq_norm_sub,pivotAt]
  split
  next he =>
    subst t
    change ‖B.act w.val (r • f i) - B.act w.val (f i)‖ ≤ _
    have hsub (x : F.E) : r • x - x = (r-1) • x := by rw [sub_smul,one_smul]
    rw [hs.2,hsub,norm_smul]
    exact (mul_le_mul hr ht (norm_nonneg _) (by positivity)).trans (by nlinarith)
  next he =>
    unfold unitLine
    rw [(hf t).subtract hs.1,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      hs.2,norm_smul,inner_smul_left,norm_mul,Complex.norm_conj]
    exact (mul_le_mul (mul_le_mul hn (hc.cross ho he) (norm_nonneg _) (by norm_num))
      (mul_le_mul hn ht (norm_nonneg _) (by norm_num)) (by positivity)
      (by positivity)).trans_eq (by ring)

end QG.Approximation
