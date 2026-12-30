import QG.Scalar.Scattering.Trees.Expansion.FastTreeGeometry

/-! The external annuli alone give all three vertex bounds. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

namespace FastTreeLayout

variable {L : FastTreeLayout} {s : Spins 7} {δ R : ℝ} {k : Shell 4}

theorem Fits.external (h : L.Fits s)
    (hU : ∀ i, ‖fastTreePacket L.neg L.input k i‖ ∈ Icc δ R)
    (hV : ∀ i, ‖fastTreePacket L.neg L.output k i‖ ∈ Icc δ R)
    (e : Fin 7) (he : 2 ≤ e) : ‖fastTreeLeg e k‖ ∈ Icc δ R := by
  simp only [fastTreePacket,fastTreeMomentum_norm] at hU hV
  by_cases hv : e ∈ L.outgoing
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact hV i
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ((h.cover e he).mpr hv)
    exact hU i

/-- The two disjoint leaf pairs bound both internal momenta above.
The central external leg separates at least one of them from zero. -/
private theorem lengths (hR : 0 < R)
    (h : ∀ e : Fin 7, 2 ≤ e → ‖fastTreeLeg e k‖ ∈ Icc δ R) :
    ‖k‖ ≤ 2*R ∧ δ / 2 ≤ max ‖k 0‖ ‖k 1‖ ∧ ∀ e, ‖fastTreeLeg e k‖ ≤ 2*R := by
  have h₂ : ‖k 2‖ ≤ R := (h 2 le_rfl).2
  have h₃ : ‖k 0 - k 2‖ ≤ R := (h 3 (by decide)).2
  have h₄ : ‖k 3‖ ≤ R := (h 4 (by decide)).2
  have h₅ : ‖k 1 - k 3‖ ≤ R := (h 5 (by decide)).2
  have h₆ : δ ≤ ‖-(k 0 + k 1)‖ := (h 6 (by decide)).1
  rw [norm_neg] at h₆
  have h₀ : ‖k 0‖ ≤ 2*R := by
    simpa only [sub_add_cancel, two_mul] using
      (norm_add_le (k 0 - k 2) (k 2)).trans (add_le_add h₃ h₂)
  have h₁ : ‖k 1‖ ≤ 2*R := by
    simpa only [sub_add_cancel, two_mul] using
      (norm_add_le (k 1 - k 3) (k 3)).trans (add_le_add h₅ h₄)
  have hu : R ≤ 2*R := by linarith
  refine ⟨?_,?_,?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂.trans hu
    · exact h₄.trans hu
  · linarith only [h₆,norm_add_le (k 0) (k 1),le_max_left ‖k 0‖ ‖k 1‖,le_max_right ‖k 0‖ ‖k 1‖]
  · intro e
    by_cases he : 2 ≤ e
    · exact (h e he).2.trans hu
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · exact h₀
    · exact h₁

private theorem port (h : ∀ e : Fin 7, 2 ≤ e → ‖fastTreeLeg e k‖ ∈ Icc δ R)
    (hu : ∀ e, ‖fastTreeLeg e k‖ ≤ 2*R) {F : FastTreeFork} {neg : Fin 7 → Bool}
    {I : Finset (Fin 7)} (hF : F.Fits neg I) {leaf : Bool} (hs : leaf = true → F.Leaf s)
    {m : ℝ} (hm : 0 < m) (hl : ∀ e ∈ I, e < 2 → m ≤ ‖fastTreeLeg e k‖) :
    FastTreePort δ R m leaf (s F.fst) (s F.snd) (F.pair neg k) := by
  have low (e) (he : e ∈ I) : min δ m ≤ ‖fastTreeLeg e k‖ := by
    rcases lt_or_ge e 2 with h' | h'
    · exact (min_le_right _ _).trans (hl e he h')
    · exact (min_le_left _ _).trans (h e h').1
  refine ⟨hm,?_,?_,?_,?_⟩
  · rw [rareReturn_splitLeastLeg,hF.total]
    simp only [FastTreeFork.pair,fastTreeMomentum_norm,le_min_iff]
    exact ⟨low _ hF.fst,low _ hF.snd,low _ hF.parent⟩
  · rw [rareReturn_splitGreatestLeg,hF.total]
    simp only [FastTreeFork.pair,fastTreeMomentum_norm,max_le_iff]
    exact ⟨hu _,hu _,hu _⟩
  · intro h' hx
    simpa only [FastTreeFork.pair,fastTreeMomentum_norm] using (h _ ((hs h').1 hx)).1
  · intro h' hy
    simpa only [FastTreeFork.pair,fastTreeMomentum_norm] using (h _ ((hs h').2 hy)).1

theorem Fits.ports (h : L.Fits s) (hR : 0 < R)
    (hU : ∀ i, ‖fastTreePacket L.neg L.input k i‖ ∈ Icc δ R)
    (hV : ∀ i, ‖fastTreePacket L.neg L.output k i‖ ∈ Icc δ R)
    (h₀ : 0 < ‖k 0‖) (h₁ : 0 < ‖k 1‖) :
    ‖k‖ ≤ 2*R ∧ δ / 2 ≤ max ‖k 0‖ ‖k 1‖ ∧
    FastTreePort δ R ‖k 0‖ true (s L.left.fst) (s L.left.snd) (L.left.pair L.neg k) ∧
    FastTreePort δ R ‖k 1‖ true (s L.right.fst) (s L.right.snd) (L.right.pair L.neg k) ∧
    FastTreePort δ R (min ‖k 0‖ ‖k 1‖) false (s L.middle.fst) (s L.middle.snd)
      (L.middle.pair L.neg k) := by
  have he := h.external hU hV
  obtain ⟨hk,hm,hu⟩ := lengths hR he
  refine ⟨hk,hm,port he hu h.left (fun _ => h.first) h₀ ?_,
    port he hu h.right (fun _ => h.second) h₁ ?_,
    port he hu h.middle (by simp) (lt_min h₀ h₁) ?_⟩
  · intro e hx hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rw [show e = 0 by omega]
    exact le_rfl
  · intro e hx hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rw [show e = 1 by omega]
    exact le_rfl
  · intro e _ hl
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

end FastTreeLayout

end QG.Scalar.Scattering
