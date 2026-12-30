import QG.Scalar.Scattering.PhaseSpace.Integrated
import QG.Scalar.Scattering.Collision.Occupation.Relabel
import QG.Scalar.Scattering.Trees.Vertices.Reality
import QG.Scalar.Scattering.SoftLimits.Packets.HardTest

/-! Reciprocity of the full tree bracket and its reduction to a continuous
test on hard supports for the same conserving measure. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder
namespace QG.Scalar.Scattering
open ScalarModel

variable {r s : ℕ}

theorem treeEntry_adjoint (c : Constants) (p : Shell r) (q : Shell s) (i : Spins r) (j : Spins s) :
    treeEntry c q p j i = conj (treeEntry c p q i j) := by
  let e := Equiv.sumComm (Fin s) (Fin r)
  have hk : signedLegs q p = -(signedLegs p q ∘ e) := by
    funext a
    cases a <;> simp [e, signedLegs]
  let u := Sum.elim (fun a => basisMode (p a) (i a)) (fun b => basisMode (q b) (j b))
  have hu : Sum.elim (fun b => basisMode (q b) (j b)) (fun a => basisMode (p a) (i a)) =
      u ∘ e := by
    funext a
    cases a <;> rfl
  rw [treeEntry_real, treeEntry, hk, hu, tree_neg]
  exact (tree_relabel e c _ u).symm

variable {c : Constants} {x : Realized c}

/-- Exchange of the two readings, including the packet normalization. -/
theorem bracketTree_adjoint (p : Packets x) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (u : Sector r) (v : Sector s) :
    bracketTree p v u = conj (bracketTree p u v) := by
  have hm := conservation_swap_preserving (p.coarea s r hs hr) (p.coarea r s hr hs)
  have he := hm.integral_comp (Homeomorph.prodComm _ _).measurableEmbedding
    (contraction (treeEntry c) (symmetrize v) (symmetrize u))
  simp_rw [contraction_adjoint (fun p q i j => treeEntry_adjoint c p q i j)
    (symmetrize u) (symmetrize v), integral_conj] at he
  unfold bracketTree
  rw [← he, map_div₀, Complex.conj_ofReal, mul_comm (r.factorial : ℝ)]

theorem bracketTree_test (p : Packets x) (hr : 2 ≤ r) (hs : 2 ≤ s)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q) {u : Sector r} {v : Sector s}
    (hu : supported P u) (hv : supported Q v) (hcu : ∀ i, Continuous (fun q => u q i))
    (hcv : ∀ j, Continuous (fun q => v q j)) :
    ∃ f : Shell r × Shell s → ℂ, Continuous f ∧ HasCompactSupport f ∧
      (∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) ∧
      (∀ z, total z.1 = total z.2 → f z = contraction (treeEntry c) u v z) ∧
      bracketTree p u v = (∫ z, f z ∂p.measure r s) /
        Real.sqrt (s.factorial * r.factorial : ℝ) := by
  obtain ⟨f, hc, hk, ht, hf⟩ := ordered_tree_test c h hu hv hcu hcv
  have hμ := p.coarea r s hr hs
  have he : f =ᵐ[p.measure r s] contraction (treeEntry c) u v :=
    hμ.1.mono fun z hz => hf z hz.2.2
  have hi := (conservation_complex hμ f hc hk ht).congr he
  refine ⟨f, hc, hk, ht, hf, ?_⟩
  rw [bracketTree, (symmetrize_integrable hμ (treeEntry_permutation c r s) u v hi).2,
    integral_congr_ae he]

theorem bracketTree_pos (p : Packets x) (hr : 2 ≤ r) (hs : 2 ≤ s)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q) {u : Sector r} {v : Sector s}
    (hu : supported P u) (hv : supported Q v) (hcu : ∀ i, Continuous (fun q => u q i))
    (hcv : ∀ j, Continuous (fun q => v q j))
    (hn : ∀ z ∈ P ×ˢ Q, 0 ≤ contraction (treeEntry c) u v z)
    (z₀ : Shell r × Shell s) (hz : total z₀.1 = total z₀.2)
    (hp : 0 < contraction (treeEntry c) u v z₀) :
    0 < bracketTree p u v := by
  obtain ⟨f, hc, hk, ht, hf, hb⟩ := bracketTree_test p hr hs h hu hv hcu hcv
  have hnonneg (z : Shell r × Shell s) (he : total z.1 = total z.2) : 0 ≤ f z := by
    rw [hf z he]
    by_cases hP : z.1 ∈ P
    · by_cases hQ : z.2 ∈ Q
      · exact hn z ⟨hP, hQ⟩
      simp [contraction, zero_off_compact h.2.1 hv hcv z.2 hQ]
    simp [contraction, zero_off_compact h.1 hu hcu z.1 hP]
  let g := fun z => (f z).re
  have hμ := p.coarea r s hr hs
  have heq : f =ᵐ[p.measure r s] fun z => (max (g z) 0 : ℝ) := by
    filter_upwards [hμ.1] with z he
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hnonneg z he.2.2)
    apply Complex.ext
    · exact (max_eq_left hre).symm
    · exact him.symm
  let φ := fun w : ℂ => max w.re 0
  have hφ : φ 0 = 0 := max_self _
  have hpos : 0 < ∫ z, φ (f z) ∂p.measure r s := by
    refine conservation_pos hμ (φ ∘ f) ((Complex.continuous_re.max continuous_const).comp hc)
      (hk.comp_left hφ) (fun z h => ht z (tsupport_comp_subset hφ f h)) (fun _ => le_max_right _ _)
      z₀ hz ?_
    rw [Function.comp_apply, hf z₀ hz]
    exact (Complex.pos_iff.mp hp).1.trans_le (le_max_left _ _)
  rw [hb, integral_congr_ae heq, integral_complex_ofReal, ← Complex.ofReal_div]
  exact Complex.pos_iff.mpr ⟨div_pos hpos (Real.sqrt_pos.mpr (by positivity)), rfl⟩

end QG.Scalar.Scattering
