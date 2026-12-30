import QG.Scalar.Scattering.Trees.Vertices.CrossingEntry
import QG.Scalar.Scattering.Trees.Vertices.CrossingBracket
import QG.Scalar.Scattering.Trees.Vertices.FourScalarMandelstam
import QG.Scalar.Scattering.Collision.Occupation.MarkedLorentz
import QG.Scalar.Scattering.Collision.Mixed.MixedLoss
import QG.Scalar.Scattering.RegisteredHard

/-! Mixed scalar–tensor escape from the physical signed generator, before
the end maps or the comparison of dated amplitudes are chosen. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel
open private FullCollisionCoreBounds.comparisonCollision_eq from QG.Scalar.Scattering.RegisteredHard

variable {c : Constants} {x : Realized c} {A : CollisionData}

private theorem signed_injective {k : Shell 2} {l : Shell 3}
    (hr : (k, l) ∈ treeRegular 2 3) : Function.Injective (signedLegs k l) := by
  intro a b hab
  by_contra hne
  have hpair : {a,b} ∈ internal (PairIndex 2 3) := by
    simp only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.card_pair hne, PairIndex, Fintype.card_sum, Fintype.card_fin]
    decide
  apply hr.2.2 _ hpair
  have h := signedLegs_null_on_pairTriple k l
  rw [squareMass_two_null _ hne (h a) (h b), hab, h b, mul_zero]

/-- The mixed bracket and its two normalized hard packets use the
actual measure and injection of any supplied packet system. -/
theorem exists_mixed_bracket (p : Packets x) :
    ∃ (P : Set (Shell 2)) (Q : Set (Shell 3)) (u : Sector 2) (v : Sector 3),
      Hard P Q ∧ supported P u ∧ supported Q v ∧
      (∀ᵐ z ∂volume, ∀ i, ¬ mixedPair i → u z i = 0) ∧
      ‖p.inject 2 u‖ = 1 ∧ ‖p.inject 3 v‖ = 1 ∧ bracketTree p u v ≠ 0 := by
  obtain ⟨k,l,hr,hc,i,j,hi,ht⟩ := Crossing.mixed_entry c
  have hk : Function.Injective k := fun _ _ he =>
    Sum.inl.inj (signed_injective hr (congrArg nullVec he))
  have hl : Function.Injective l := fun _ _ he =>
    Sum.inr.inj (signed_injective hr (congrArg (fun a => -nullVec a) he))
  exact crossing_bracket p k l hk hl hr hc i j hi ht

private theorem higher_price_zero (b : ℕ) :
    Tendsto (fun a : ℝ => a^2 * (1+|Real.log a|)^b) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.range (b+1))
    (fun i _ => (power_mul_log_limit i).mul_const (b.choose i : ℝ))
  simpa only [add_comm (1 : ℝ), add_pow, one_pow, mul_one, Finset.mul_sum, ← mul_assoc,
    Real.rpow_natCast, zero_mul, Finset.sum_const_zero] using h

theorem FullCollisionCoreBounds.mixedEscape {p : Packets x}
    (h : FullCollisionCoreBounds p A) (hr : OrdinaryBandReserve p A)
    (g : GeneratorLaw p A true) : MixedEscape p := by
  obtain ⟨P,Q,u,v,hard,hu,hv,hm,hu1,hv1,hB⟩ := exists_mixed_bracket p
  obtain ⟨huC, hvC⟩ := hard_cartesian c hard hu hv
  refine mixedEscape_of_trial huC hvC hm hu1 hv1 hB ?_
  obtain ⟨b, hb⟩ := h.hard_stationary_higher hr (r := 2) (s := 3)
    (by decide) (by decide) (by decide)
  obtain ⟨B,_,hstat⟩ := hb hard
  let K := B * normSector (cartesian c u) * normSector (cartesian c v)
  have hlim := (higher_price_zero b).const_mul K
  rw [mul_zero] at hlim
  have hpos := half_pos (norm_pos_iff.mpr hB)
  filter_upwards [hstat, hlim.eventually (gt_mem_nhds hpos), eventually_mem_nhdsWithin]
    with a ha hsmall ha₀
  have hle := (ha u v hu hv).2
  rw [Complex.ofReal_pow, ← FullCollisionCoreBounds.comparisonCollision_eq h g]
  refine hle.trans_lt ?_
  calc
    _ = K * (a^2 * (1+|Real.log a|)^b) * a^3 := by unfold K; ring
    _ < _ := mul_lt_mul_of_pos_right hsmall (pow_pos (show 0 < a from ha₀) _)

/-- No dated, pole, or soft input is required for mixed escape. -/
theorem SmoothMixedCollision.mixedEscape {T : ℝ} (D : SmoothMixedCollision c A T)
    {p : Packets x} (g : GeneratorLaw p (adjusted A D.adjustment) true) : MixedEscape p := by
  obtain ⟨_, _, _, hr, _, h, _⟩ := D.installation p
  exact h.mixedEscape hr g

end QG.Scalar.Scattering
