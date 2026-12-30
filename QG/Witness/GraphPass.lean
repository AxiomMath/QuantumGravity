import QG.Cutoffs.Recovery
import QG.Spectral.Core

/-! Passing one unbounded insertion by two independent recoveries.
A bound on the next iterate suffices on each moving input. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {H : Hilbert} {T : PartialOp H} {x y z a b c d : H.E}

/-- Only this estimate uses symmetry. Neither recovery needs to lie
on the graph of the square. -/
theorem graphComparison (hs : T.IsFormalAdjoint T)
    (hxy : Graph T x y) (hyz : Graph T y z)
    (hab : Graph T a b) (hcd : Graph T c d)
    {M : ℝ} (hm : ‖z‖ ≤ M) :
    dist c y ^ 2 ≤ 2 * ((M + ‖d‖) * dist x a) + dist c b ^ 2 := by
  have he := Spectral.symmetricPair hs (Spectral.graphSub hyz hcd) (Spectral.graphSub hxy hab)
  have hi := Complex.re_le_norm ⟪y-c,y-b⟫_ℂ
  rw [← he] at hi
  have hu := hi.trans ((norm_inner_le_norm (𝕜 := ℂ) (z-d) (x-a)).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add_left hm _)) (norm_nonneg _)))
  have hp := norm_sub_sq (𝕜 := ℂ) (y-c) (y-b)
  rw [sub_sub_sub_cancel_left, RCLike.re_to_complex,← he] at hp
  rw [dist_comm,dist_comm c b,dist_eq_norm,dist_eq_norm,dist_eq_norm]
  linarith [sq_nonneg ‖y-b‖]

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {K : ι → Hilbert} {U : ∀ i, Unitary (K i) H}
    {A : ∀ i, Spectrum (K i)} {B : Spectrum H}

theorem graphLifts (h : CharLimits A B U l) (hg : Graph B.operator x y) :
    GraphRecovery l (fun i => (U i).toLinearIsometry) (fun i => (A i).operator) x y := by
  have hr (v : H.E) : Tendsto (fun i => carry (U i) 1 v) l (𝓝 v) := by
    simp only [carryApply,one_apply_eq_self,LinearIsometryEquiv.apply_symm_apply]
    exact tendsto_const_nhds
  have hi := calculusLimits h (inverseContinuous continuous_id) (inverseBB continuous_id)
  exact (graphLimitIff (B := A) (L := B) (J := fun i => (U i).toLinearIsometry)
    continuous_id hr hi x y).mp hg

theorem graphPass (h : CharLimits A B U l)
    {u v w : ∀ i, (K i).E}
    (huv : ∀ i, Graph (A i).operator (u i) (v i))
    (hvw : ∀ i, Graph (A i).operator (v i) (w i))
    (hxy : Graph B.operator x y) (hyz : Graph B.operator y z)
    (hu : Tendsto (fun i => U i (u i)) l (𝓝 x))
    (hw : ∃ M : ℝ, ∀ᶠ i in l, ‖w i‖ ≤ M) :
    Tendsto (fun i => U i (v i)) l (𝓝 y) := by
  obtain ⟨a,b,hab,ha,hb⟩ := graphLifts h hxy
  obtain ⟨c,d,hcd,hc,hd⟩ := graphLifts h hyz
  obtain ⟨M,hM⟩ := hw
  have he : Tendsto (fun i => 2 * ((M + ‖U i (d i)‖) * dist (U i (u i)) (U i (a i))) +
      dist (U i (c i)) (U i (b i)) ^ 2) l (𝓝 0) := by
    have ht := (((hd.norm.const_add M).mul (hu.dist ha)).const_mul 2).add ((hc.dist hb).pow 2)
    rw [dist_self,dist_self,mul_zero,mul_zero,zero_pow (by decide),add_zero] at ht
    exact ht
  have hs : Tendsto (fun i => dist (U i (c i)) (U i (v i)) ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ he
    filter_upwards [hM] with i hi
    simp only [LinearIsometryEquiv.dist_map,LinearIsometryEquiv.norm_map]
    have ht : IsSelfAdjoint (A i).operator := (A i).real id measurable_id
    exact graphComparison (Spectral.symmetricOfSelfAdjoint ht) (huv i) (hvw i) (hab i) (hcd i) hi
  refine hc.congr_dist ?_
  have ht := hs.sqrt
  simp only [Real.sqrt_sq dist_nonneg,Real.sqrt_zero] at ht
  exact ht

end QG.Witness
