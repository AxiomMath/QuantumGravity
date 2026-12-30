import QG.Approximation.Symbols.Support
import QG.Approximation.Symbols.Tuning

/-! Old columns after scaling. The factor left by every old input vanishes uniformly on the whole frequency space, including a fixed neighborhood of zero. -/

noncomputable section
open Filter Metric Set
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {g s a b A K : ℕ} {D : Direction} {M L R : ℝ} {p : Columns g s}

def ShapedBand (D : Direction) (a b : ℕ) (L : ℝ) (p : Columns g s) :=
  ∀ j i, ∀ θ : Box a b, ∀ k : Space3, L < ‖k‖ → channel j (Slot.read D p θ i) k = 0

theorem ShapedBand.support (h : ShapedBand D a b L p) (hR : 1 ≤ R)
    (j : SourceTensor) (i : Slot g s) (θ : Box a b) (k : Space3) (hk : L < ‖k‖) :
    tuned D A K R p j i (θ,k) = 0 := by
  have ht : L < ‖R • k‖ := by
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hR)]
    exact hk.trans_le (le_mul_of_one_le_left (norm_nonneg _) hR)
  simp only [tuned,modified,h j i θ _ ht,smul_zero]

theorem ShapedBand.bound (h : ShapedBand D a b L p) (A : ℕ)
    (j : SourceTensor) (i : Slot g s) :
    ∃ C : ℝ, ∀ x : Box a b × Space3, ‖tuned D A 0 1 p j i x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_univ.prod (isCompact_closedBall (0:Space3) L)).exists_bound_of_continuousOn
    (tuned_continuous (a := a) (b := b) D A 0 1 p j i).continuousOn
  refine ⟨max C 0,fun x => ?_⟩
  rcases le_or_gt ‖x.2‖ L with hx|hx
  · exact (hC x ⟨mem_univ _,by simpa [mem_closedBall] using hx⟩).trans (le_max_left ..)
  rw [h.support le_rfl j i x.1 x.2 hx,norm_zero]
  exact le_max_right ..

theorem tuned_scale (h : K ≤ 2*A) (hR : 0 < R)
    (j : SourceTensor) (i : Slot g s) (θ : Box a b) (k : Space3) :
    tuned D A K R p j i (θ,k) =
      (R⁻¹^(2*A-K)) • tuned D A 0 1 p j i (θ,R • k) := by
  simp only [tuned,modified,one_pow,one_mul,signed_scale A k hR,smul_smul]
  congr 1
  rw [inv_pow,pow_sub₀ _ hR.ne' h]
  field_simp

theorem ShapedBand.vanish (h : ShapedBand D a b L p) (hK : K < 2*A)
    (j : SourceTensor) (i : Slot g s) (x : Box a b × Space3) :
    Tendsto (fun u : ℝ × (Box a b × Space3) => tuned D A K u.1 p j i u.2)
      (atTop ×ˢ 𝓝 x) (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.bound A j i
  have ht := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (2*A-K)).norm.mul_const C
  rw [zero_pow (Nat.sub_pos_of_lt hK).ne',norm_zero,zero_mul] at ht
  refine squeeze_zero_norm' (a := fun u => ‖u.1⁻¹^(2*A-K)‖ * C) ?_ (ht.comp (f := Prod.fst) tendsto_fst)
  filter_upwards [(eventually_gt_atTop (0:ℝ)).prod_inl (𝓝 x)] with u hu
  rw [tuned_scale hK.le hu _ _ u.2.1 u.2.2,norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem tuned_add (D : Direction) (A K : ℕ) (R : ℝ) (p q : Columns g s)
    (j : SourceTensor) (i : Slot g s) (x : Box a b × Space3) :
    tuned D A K R (p+q) j i x =
      tuned D A K R p j i x + tuned D A K R q j i x := by
  simp only [tuned,modified,read_channel,unshaped_add,smul_add]

end QG.Approximation
