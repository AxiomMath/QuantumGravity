import QG.Scalar.Scattering.Trees.Vertices.TreeSmooth
import QG.Scalar.Scattering.SoftLimits.Packets.Singleton
import QG.Scalar.Scattering.PhaseSpace.Conservation
import Mathlib.Topology.UrysohnsLemma

open Filter Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel

/-- The signed sum of external momenta is the incoming minus outgoing total. -/
theorem signedLegs_sum_eq {r s : ℕ} (p : Shell r) (q : Shell s) :
    (∑ i, signedLegs p q i) = total p - total q := by
  simp only [Fintype.sum_sum_type, signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    Finset.sum_neg_distrib, total, sub_eq_add_neg]

/-- Shell pairs with positive shell masses, nonzero external legs, and
nonzero internal virtualities. -/
def treeRegular (r s : ℕ) : Set (Shell r × Shell s) :=
  {z | massShell z.1 ∧ massShell z.2 ∧
    ∀ A ∈ internal (PairIndex r s), squareMass (signedLegs z.1 z.2) A ≠ 0}

theorem isOpen_treeRegular (r s : ℕ) : IsOpen (treeRegular r s) := by
  have hlegs : Continuous (fun z : Shell r × Shell s => signedLegs z.1 z.2) := by
    apply continuous_pi
    rintro (i | j) <;>
      simp only [signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, nullVec] <;>
      fun_prop
  have hblocks : IsOpen (⋂ A ∈ internal (PairIndex r s),
      {z : Shell r × Shell s | squareMass (signedLegs z.1 z.2) A ≠ 0}) :=
    isOpen_biInter_finset fun A _ =>
      isOpen_ne_fun ((smooth_squareMass A).continuous.comp hlegs) continuous_const
  have hp : IsOpen {z : Shell r × Shell s | massShell z.1} := by
    change IsOpen ((Prod.fst : Shell r × Shell s → Shell r) ⁻¹' {p | massShell p})
    exact isOpen_massShell.preimage continuous_fst
  have hq : IsOpen {z : Shell r × Shell s | massShell z.2} := by
    change IsOpen ((Prod.snd : Shell r × Shell s → Shell s) ⁻¹' {q | massShell q})
    exact isOpen_massShell.preimage continuous_snd
  simpa only [treeRegular, Set.ofPred_and, Set.ofPred_forall] using hp.inter (hq.inter hblocks)

theorem hard_subset_treeRegular {r s : ℕ} {P : Set (Shell r)} {Q : Set (Shell s)}
    (h : Hard P Q) : (P ×ˢ Q) ∩ mismatch ⁻¹' {0} ⊆ treeRegular r s := by
  obtain ⟨_, _, δ, hδ, hleft, hright, hblocks⟩ := h
  rintro z ⟨⟨hp, hq⟩, hz⟩
  have hsum : (∑ i, signedLegs z.1 z.2 i) = 0 := by
    rw [signedLegs_sum_eq]
    exact hz
  obtain ⟨hplegs, hpmass⟩ := hleft z.1 hp
  obtain ⟨hqlegs, hqmass⟩ := hright z.2 hq
  refine ⟨⟨fun i => norm_pos_iff.mp (hδ.trans_le (hplegs i)), hδ.trans_le hpmass⟩,
    ⟨fun j => norm_pos_iff.mp (hδ.trans_le (hqlegs j)), hδ.trans_le hqmass⟩,
    fun A hA => abs_pos.mp (hδ.trans_le (hblocks z.1 hp z.2 hq hsum A hA))⟩

/-- On the conserving shell, an ordered contraction of continuous hard packets
has a continuous compactly supported representative on regular shell pairs. -/
theorem ordered_tree_test {r s : ℕ} (c : Constants) {P : Set (Shell r)} {Q : Set (Shell s)}
    (h : Hard P Q) {u : Sector r} {v : Sector s} (hu : supported P u) (hv : supported Q v)
    (hcu : ∀ i, Continuous (fun p => u p i)) (hcv : ∀ j, Continuous (fun q => v q j)) :
    ∃ f : Shell r × Shell s → ℂ, Continuous f ∧ HasCompactSupport f ∧
      (∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) ∧
      (∀ z, total z.1 = total z.2 → f z = contraction (treeEntry c) u v z) := by
  have hP := h.1
  have hQ := h.2.1
  let K : Set (Shell r × Shell s) := (P ×ˢ Q) ∩ mismatch ⁻¹' {0}
  have hK : IsCompact K :=
    (hP.prod hQ).inter_right (isClosed_singleton.preimage continuous_mismatch)
  have hKU : K ⊆ treeRegular r s := hard_subset_treeRegular h
  have hU := isOpen_treeRegular r s
  obtain ⟨χ, hχone, hχcompact, hχsupport, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  let g := contraction (treeEntry c) u v
  have hg : ContinuousOn g (treeRegular r s) := by
    unfold g contraction
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    intro z hz
    have htree := (smooth_treeEntry c i j z hz.1.1 hz.2.1.1 hz.2.2).continuousAt
    have hu' := ((hcu i).comp continuous_fst).continuousAt (x := z)
    have hv' := (Complex.continuous_conj.comp ((hcv j).comp continuous_snd)).continuousAt (x := z)
    exact ((hv'.mul htree).mul hu').continuousWithinAt
  let f : Shell r × Shell s → ℂ := fun z => χ z • g z
  have hsupport : tsupport f ⊆ tsupport χ := tsupport_smul_subset_left _ _
  refine ⟨f, ?_, hχcompact.of_isClosed_subset (isClosed_tsupport f) hsupport, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z ∈ tsupport χ
    · exact χ.continuous.continuousAt.smul
        ((hg z (hχsupport hz)).continuousAt (hU.mem_nhds (hχsupport hz)))
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
      simp [f, hw]
  · intro z hz
    have hzU := hχsupport (hsupport hz)
    exact ⟨hzU.1, hzU.2.1⟩
  · intro z hz
    change χ z • g z = g z
    by_cases hzPQ : z ∈ P ×ˢ Q
    · have hχ : χ z = 1 := hχone ⟨hzPQ, sub_eq_zero.mpr hz⟩
      rw [hχ, one_smul]
    · have hgzero : g z = 0 := by
        by_cases hp : z.1 ∈ P
        · have hq : z.2 ∉ Q := fun hq => hzPQ ⟨hp, hq⟩
          simp [g, contraction, zero_off_compact hQ hv hcv z.2 hq]
        · simp [g, contraction, zero_off_compact hP hu hcu z.1 hp]
      rw [hgzero, smul_zero]

end QG.Scalar.Scattering
