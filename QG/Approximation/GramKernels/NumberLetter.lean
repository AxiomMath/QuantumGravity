import QG.Approximation.GramKernels.ReferenceResolution

/-! Power estimates for arbitrary mixed words with moving frames at fixed counts. One order per letter suffices uniformly over the frames. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {H : Hilbert} {h : ℝ} {g s n : ℕ} {x y : H.E} {K : Set Label}

theorem number_lower {hh : 0 < h} {U : H.E ≃ₗᵢ[ℂ] Osc n} {p q : ℕ}
    (hg : Graph (numberOp hh U (p+q)) x y) :
    ∃ u, Graph (numberOp hh U q) x u ∧ ‖u‖ ≤ ‖y‖ := by
  obtain ⟨u,hu,hv⟩ := (numberOp_add hh U p q _ _).mp hg
  exact ⟨_,hu,numberGraph_norm_le hh U _ hv⟩

theorem L2Small.project_bound (hk : L2Small K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (B : Resolution g s), ∀ z ∈ K,
      ‖B.project z.1‖ ≤ R ∧ ‖B.project z.2‖ ≤ R := by
  obtain ⟨A,hA⟩ := TotallyBounded.isBounded hk |>.exists_norm_le
  refine ⟨max 0 A,le_max_left ..,fun B z hz => ?_⟩
  have he : max ‖inL2 z.1‖ ‖inL2 z.2‖ ≤ max 0 A :=
    (hA (pairL2 z) (mem_image_of_mem _ hz)).trans (le_max_right ..)
  exact ⟨(project_norm_le ..).trans (le_of_max_le_left he),
    (project_norm_le ..).trans (le_of_max_le_right he)⟩

variable (hh : 0 < h) (F : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
include F

theorem number_letter (hk : L2Small K) (p : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : Resolution g s) (e : Pulse), e.label ∈ K →
      ∀ x y, Graph (numberOp hh U (1+p)) x y →
      ∃ u, Graph (numberOp hh U p) (applied ((finiteCut hh B U).rule e) x) u ∧
        ‖u‖ ≤ C * ‖y‖ := by
  obtain ⟨R,hR,hr⟩ := hk.project_bound (g := g) (s := s)
  obtain ⟨D,hD,hd⟩ := disp_number_bound hh F U p R hR
  obtain ⟨A,hA,ha⟩ := field_number_bound hh F U p
  refine ⟨max (max 1 D) (A*(R+R)),(le_max_left ..).trans (le_max_left ..),?_⟩
  intro B e he x y hg
  have hq := hr B _ he
  cases e with
  | move z =>
    obtain ⟨w,hw,hb⟩ := number_lower hg
    obtain ⟨u,hu,hn⟩ := hd (reread F B z)
      ((congrArg norm (project_reread F B z).1).trans_le hq.1)
      ((congrArg norm (project_reread F B z).2).trans_le hq.2)
      _ _ hw
    rw [same_move] at hu
    have h : Graph ((finiteCut hh B U).rule (.move z)) x (disp hh B U z x) :=
      (Recognition.everywhereGraph _).mpr rfl
    rw [applied_eq h]
    exact ⟨_,hu,hn.trans (mul_le_mul ((le_max_right ..).trans (le_max_left ..))
      hb (norm_nonneg _) (hD.le.trans ((le_max_right ..).trans (le_max_left ..))))⟩
  | field z =>
    rw [add_comm 1 p] at hg
    obtain ⟨w,u,hw,hu,hn⟩ := ha (reread F B z) _ _ hg
    rw [same_field] at hw
    rw [(project_reread F B z).1,(project_reread F B z).2] at hn
    change Graph ((finiteCut hh B U).rule (.field z)) x w at hw
    rw [applied_eq hw]
    exact ⟨_,hu,hn.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (add_le_add hq.1 hq.2) hA.le).trans (le_max_right ..))
      (norm_nonneg _))⟩

end QG.Approximation
