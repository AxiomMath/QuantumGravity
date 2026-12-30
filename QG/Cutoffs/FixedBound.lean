import QG.Cutoffs.FixedPower

/-! Compact uniformity of both graph estimates and transfer of whole
families of vectors, without choosing phases continuously. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral

variable {H : Hilbert} {g s d : ℕ} {hbar : ℝ} {hh : 0 < hbar}
    {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] {b : Series} {w : Wall}

private theorem uniformLower {T : Ω → Op H} (hc : Continuous T)
    (h : ∀ θ, ∃ C : ℝ, 0 < C ∧ ∀ y, ‖y‖ ≤ C * ‖T θ y‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ y, ‖y‖ ≤ C * ‖T θ y‖ := by
  choose C hC hT using h
  let V (θ) := {x | C θ * ‖T θ - T x‖ < 1 / 2}
  have hv (θ) : IsOpen (V θ) :=
    isOpen_lt (continuous_const.mul (continuous_const.sub hc).norm) continuous_const
  have hu : univ ⊆ ⋃ θ, V θ := fun x _ => mem_iUnion.mpr ⟨x,by simp [V]⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V hv hu
  obtain ⟨M,hM⟩ := (s.finite_toSet.image C).bddAbove
  refine ⟨2 * max 1 M,by positivity,fun x y => ?_⟩
  obtain ⟨θ,hθ⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨hθ,hx⟩ := mem_iUnion.mp hθ
  have ha := (T θ - T x).le_opNorm y
  rw [sub_apply] at ha
  have hb := (hT θ y).trans (mul_le_mul_of_nonneg_left
    ((norm_le_norm_sub_add (T θ y) (T x y)).trans (add_le_add ha le_rfl)) (hC θ).le)
  have hd : C θ * ‖T θ - T x‖ < 1 / 2 := hx
  have hm : C θ ≤ max 1 M := le_max_of_le_right (hM ⟨θ,hθ,rfl⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm zero_le_two) (norm_nonneg (T x y)))
  nlinarith [mul_le_mul_of_nonneg_right hd.le (norm_nonneg y)]

/-- Bounds for arbitrary compact tests at all number orders. -/
def InGraphs {Z : Type} (T : Ω → ℕ → PartialOp H) (X : Ω → Z → H.E) (K : Set Z) : Prop :=
  ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ z, z ∈ K → ∃ y, Graph (T θ k) (X θ z) y ∧ ‖y‖ ≤ C

namespace FiniteFamily

variable {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {q : Ω → SymbolPoly (g+s)}
    {A : Ω → ScalarModel.Oscillator H hbar g s} (F : FiniteFamily hh U b d w q A)

include F in
theorem estimates (hn : 0 < g+s) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ x,
      (∀ y, Graph (numberOp hh U (k*(d/2+1))) x y →
        ∃ z, Graph ((A θ).dyn.energy.power k) x z ∧ ‖z‖ ≤ C * ‖y‖) ∧
      (∀ y, Graph ((A θ).dyn.energy.power k) x y →
        ∃ z, Graph (numberOp hh U (k*(d/2+1))) x z ∧ ‖z‖ ≤ C * ‖y‖) := by
  obtain ⟨T,hc,hT⟩ := F.comparison k
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi (θ) : ∃ C : ℝ, 0 < C ∧ ∀ y, ‖y‖ ≤ C * ‖T θ y‖ := by
    obtain ⟨C,hC,h⟩ := (F.model θ).choose_spec.choose_spec.number_of_energy hn k
    refine ⟨C,hC,fun y => ?_⟩
    have hg := (inversePowerGraph (number_nonnegative hh U)
      (Nat.cast_nonneg (k*(d/2+1))) _ y).mpr rfl
    obtain ⟨z,hz,hb⟩ := h _ _ (hT θ _ _ hg)
    rwa [graphUnique hz hg] at hb
  obtain ⟨B,hB,h⟩ := uniformLower hc hi
  refine ⟨max M B,hB.trans_le (le_max_right _ _),fun θ x => ⟨?_,?_⟩⟩
  · exact fun y hy => ⟨_,hT θ _ _ hy,((T θ).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right ((hM θ (mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _))⟩
  · intro y hy
    obtain ⟨_,_,hb⟩ := (F.model θ).choose_spec.choose_spec.number_of_energy hn k
    obtain ⟨z,hz,_⟩ := hb _ _ hy
    rw [graphUnique hy (hT θ _ _ hz)]
    exact ⟨z,hz,(h θ z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

include F in
theorem transfer {Z : Type} (hn : 0 < g+s) {X : Ω → Z → H.E} {K : Set Z} :
    InGraphs (fun _ => numberOp hh U) X K ↔
      InGraphs (fun θ k => (A θ).dyn.energy.power k) X K := by
  constructor
  · intro h k
    obtain ⟨C,hC,hb⟩ := F.estimates hn k
    obtain ⟨M,hM,hm⟩ := h (k*(d/2+1))
    refine ⟨C*M,by positivity,fun θ z hz => ?_⟩
    obtain ⟨v,hv,hv'⟩ := hm θ z hz
    obtain ⟨u,hu,hu'⟩ := (hb θ _).1 v hv
    exact ⟨_,hu,hu'.trans (mul_le_mul_of_nonneg_left hv' hC.le)⟩
  · intro h k
    obtain ⟨C,hC,hb⟩ := F.estimates hn k
    obtain ⟨M,hM,hm⟩ := h k
    refine ⟨C*M,by positivity,fun θ z hz => ?_⟩
    obtain ⟨v,hv,hv'⟩ := hm θ z hz
    obtain ⟨u,hu,hu'⟩ := (hb θ _).2 v hv
    obtain ⟨t,ht,ht'⟩ := number_mono hh U (show k ≤ k*(d/2+1) by rw [Nat.mul_succ]; omega) hu
    exact ⟨_,ht,ht'.trans (hu'.trans (mul_le_mul_of_nonneg_left hv' hC.le))⟩

end FiniteFamily
end QG.Cutoffs
