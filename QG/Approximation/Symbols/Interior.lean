import QG.Approximation.Symbols.Columns

/-! Every nonempty relative open set of allowed lists contains, on each prescribed finite section, a nonempty ambient open set. The strict radii are obtained before spectral truncation. -/

noncomputable section
open Set Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {L : V →ₗ[ℝ] Slice} {a : ℕ → V}

theorem finite_interior (hL : Continuous L) {b : Changes L a}
    {U : Set (Changes L a)} (hU : U ∈ 𝓝 b) (n : ℕ) :
    ∃ S : Set (Fin n → V), IsOpen S ∧ S.Nonempty ∧
      ∀ p ∈ S, ∃ w ∈ U, (fun i : Fin n => w.val i) = p := by
  obtain ⟨U',hsub,ho,hb⟩ := mem_nhds_iff.mp hU
  obtain ⟨O,hO,rfl⟩ := isOpen_induced_iff.mp ho
  let replace (p : Fin n → V) (i : ℕ) := if h : i < n then p ⟨i,h⟩ else b.val i
  have hr : Continuous replace := by
    refine continuous_pi fun i => ?_
    by_cases hi : i < n
    · simpa only [replace,dite_eq_left hi] using continuous_apply (A := fun _ : Fin n => V) ⟨i,hi⟩
    · simpa only [replace,dite_eq_right hi] using
        (continuous_const (X := Fin n → V) (y := b.val i))
  let A (i : Fin n) := {p : Fin n → V | control (L (p i - a i)) < allowance i}
  have ha : IsOpen (⋂ i, A i) := isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_control.comp (hL.comp ((continuous_apply i).sub continuous_const)))
      continuous_const
  refine ⟨replace ⁻¹' O ∩ ⋂ i, A i,(hO.preimage hr).inter ha,?_,?_⟩
  · let f (r : ℝ) (i : Fin n) := a i + r • (b.val i - a i)
    have hc : Continuous (fun r => replace (f r)) := hr.comp
      (continuous_pi fun i => continuous_const.add (continuous_id.smul continuous_const))
    have he : replace (f 1) = b.val := by
      funext i
      simp [replace,f]
    have hu : ∀ᶠ r in 𝓝[<] (1:ℝ), replace (f r) ∈ O :=
      nhdsWithin_le_nhds (hc.continuousAt (hO.mem_nhds (he.symm ▸ hb : replace (f 1) ∈ O)))
    obtain ⟨r,hr',h0,h1⟩ := (hu.and (Ioo_mem_nhdsLT zero_lt_one : ∀ᶠ r in 𝓝[<] (1:ℝ),
      r ∈ Ioo 0 1)).exists
    refine ⟨f r,hr',mem_iInter.mpr fun i => ?_⟩
    change control (L (a i + r • (b.val i - a i) - a i)) < _
    rw [add_sub_cancel_left,map_smul,map_smul_eq_mul,Real.norm_of_nonneg h0.le]
    exact (mul_le_mul_of_nonneg_left (b.property i) h0.le).trans_lt
      (mul_lt_of_lt_one_left (allowance_pos _) h1)
  rintro p ⟨hp,hp'⟩
  have h : allowed L a (replace p) := by
    intro i
    unfold replace
    split
    · next hi => exact (show control (L (p ⟨i,hi⟩ - a i)) < allowance i from
        mem_iInter.mp hp' ⟨i,hi⟩).le
    · exact b.property i
  exact ⟨⟨replace p,h⟩,hsub hp,funext fun i => by simp [replace]⟩

theorem columns_interior {m : Modes} {U : Set (Variations m)} (hU : IsOpen U)
    (hne : U.Nonempty) (g s : ℕ) :
    ∃ V : Set (Columns g s), IsOpen V ∧ V.Nonempty ∧
      ∀ p ∈ V, ∃ b ∈ U, sectionColumns g s b = p := by
  obtain ⟨⟨x,y⟩,hu⟩ := hne
  obtain ⟨S,hS,T,hT,hst⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hu)
  obtain ⟨V,hV,hv,hv'⟩ := finite_interior tensor_slot_continuous hS g
  obtain ⟨W,hW,hw,hw'⟩ := finite_interior scalar_slot_continuous hT s
  refine ⟨V ×ˢ W,hV.prod hW,hv.prod hw,?_⟩
  rintro ⟨p,q⟩ ⟨hp,hq⟩
  obtain ⟨r,hr,rfl⟩ := hv' p hp
  obtain ⟨t,ht,rfl⟩ := hw' q hq
  exact ⟨(r,t),hst ⟨hr,ht⟩,rfl⟩

end QG.Approximation
