import QG.Approximation.Symbols.ChannelOps

/-! A common upper frequency for both shape boxes and all the finite channels after shaping old band-limited columns. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {g s a b : ℕ} {M : ℝ}

def BandLimited (M : ℝ) (p : Columns g s) :=
  ∀ j i k, M < ‖k‖ → unshaped p j i k = 0

theorem truncated_band {R : ℝ} (hR : 0 < R) (p : Columns g s) :
    BandLimited (2*R) (truncated R p) :=
  fun j i k hk => unshaped_truncated hR p j i k hk.le

theorem uniform_inverse (D : Direction) (a b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : SourceTensor) (θ : Box a b) (k : Space3),
      ‖k‖ ≤ C * ‖D.flow.change (parameter (fieldShape j θ)).val k‖ := by
  obtain ⟨T,hT,ht⟩ := cutoff_bound D.flow
  let B (n : ℕ) := Real.exp (T * (n * Real.exp 1) + n)
  refine ⟨max (B a) (B b),lt_max_of_lt_left (Real.exp_pos _),fun j θ k => ?_⟩
  apply (inverse_radius_bound D.flow hT ht (fieldShape j θ) k).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change B (fieldBox a b j) ≤ _
  cases j <;> simp [fieldBox]

theorem BandLimited.shaped {p : Columns g s} (h : BandLimited M p)
    (D : Direction) (a b : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j i, ∀ θ : Box a b, ∀ k : Space3, L < ‖k‖ →
      channel j (Slot.read D p θ i) k = 0 := by
  obtain ⟨C,hC,hc⟩ := uniform_inverse D a b
  refine ⟨max 0 (C*M),le_max_left ..,fun j i θ k hk => ?_⟩
  have ht := lt_of_mul_lt_mul_left
    (((le_max_right _ _).trans_lt hk).trans_le (hc j θ k)) hC.le
  rw [read_channel,h j i _ ht,smul_zero]

end QG.Approximation
