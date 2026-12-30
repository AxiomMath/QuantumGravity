import QG.Approximation.GramKernels.NumberLetter
import QG.Approximation.GramKernels.HermiteSection

/-! Convergence on all equal-time words of bounded length after cutting a moving vector in one common occupation band. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {H : Hilbert} {h : ℝ} {g s : ℕ} {K : Set Label} {ε : ℝ} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}

theorem number_word (hh : 0 < h) (F : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    (hk : L2Small K) (n p : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : Resolution g s) (w : List Pulse), Pack K n w →
      ∀ x y, Graph (numberOp hh U (n+p)) x y →
      ∃ u, Graph (numberOp hh U p) ((finiteCut hh B U).act w x) u ∧ ‖u‖ ≤ C * ‖y‖ := by
  induction n generalizing p with
  | zero =>
    refine ⟨1,le_rfl,fun B w hw x y hg => ?_⟩
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw.1),Snapshot.act_nil,one_mul]
    rw [zero_add] at hg
    exact ⟨_,hg,le_rfl⟩
  | succ n ih =>
    obtain ⟨C,hC,hc⟩ := number_letter hh F U hk p
    obtain ⟨D,hD,hd⟩ := ih (1+p)
    have hm := one_le_mul_of_one_le_of_one_le hC hD
    refine ⟨C*D,hm,fun B w hw x y hg => ?_⟩
    cases w with
    | nil =>
      obtain ⟨u,hu,hb⟩ := number_lower hg
      exact ⟨_,hu,hb.trans (le_mul_of_one_le_left (norm_nonneg _) hm)⟩
    | cons a w =>
      rw [add_assoc] at hg
      obtain ⟨v,hv,hb⟩ := hd B w hw.drop x y hg
      obtain ⟨u,hu,ht⟩ := hc B a (hw.2 a List.mem_cons_self) _ _ hv
      rw [Snapshot.act,mul_assoc]
      exact ⟨_,hu,ht.trans (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hC))⟩

theorem section_words {hh : 0 < h} {X : Type} [TopologicalSpace X] [CompactSpace X] {f : X → H.E}
    (F : Resolution g s) (hf : QG.Oscillator.SmoothFamily hh U f)
    (hk : L2Small K) (n : ℕ) (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ (B : Resolution g s) t w, Pack K n w →
      dist ((finiteCut hh B U).act w (sectionAt (occupationBasis hh U) r (f t)))
        ((finiteCut hh B U).act w (f t)) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := number_word hh F U hk n 0
  have hp := zero_lt_one.trans_le hC
  filter_upwards [uniform_section hf (n+0) (div_pos he hp)] with r hr B t w hw
  obtain ⟨y,hy,hb⟩ := hr t
  obtain ⟨z,hz,hz'⟩ := hc B w hw _ _ hy
  rw [(numberOp_zero hh U _ _).mp hz] at hz'
  have hx : f t ∈ rapid (g := g) (s := s) hh U := by
    intro p
    obtain ⟨a,_,ha⟩ := hf p
    exact ⟨fun _ => a t,continuous_const,fun _ => ha t⟩
  rw [dist_eq_norm_sub,Snapshot.act_sub (finite_preserved hh B U)
    (section_support _ _ _).rapid hx]
  exact hz'.trans ((le_div_iff₀' hp).mp hb)

end QG.Approximation
