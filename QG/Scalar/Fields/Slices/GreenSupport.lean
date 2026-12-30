import QG.ScalarModel.Causal

/-! The exact support consequence of the two oriented Green equations. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel

/-- The advanced and retarded solutions both pair to zero with a complete
source whose support is causally disjoint from the forcing support. -/
theorem green_sourcePair_sub_eq_zero {c : Constants} {g : Metric4} {φ : Function4}
    {I : Set ℝ} {J K r a : Source} (hJ : CompleteSource g φ I J)
    (hr : Green c g φ I K r true) (ha : Green c g φ I K a false)
    (hsep : ∀ p ∈ locus J, ∀ q ∈ locus K, ¬ Reaches g I p q ∧ ¬ Reaches g I q p) :
    sourcePair g J (r - a) = 0 := by
  unfold sourcePair
  suffices he : (fun p => (contract (J.1 p) ((r - a).1 p) +
      J.2 p * (r - a).2 p) * massElement (g p)) = 0 by rw [he]; exact integral_zero _ _
  funext p
  by_cases hp : p ∈ locus J
  · have hpI := hJ.2.2.2.1 (mem_image_of_mem Prod.fst hp)
    have hret : (r.1 p, r.2 p) = 0 := by
      by_contra hn
      obtain ⟨q, hq, hqp⟩ := (hr.2 p hpI).2.2 hn
      exact (hsep p hp q hq).2 hqp
    have hadv : (a.1 p, a.2 p) = 0 := by
      by_contra hn
      obtain ⟨q, hq, hpq⟩ := (ha.2 p hpI).2.2 hn
      exact (hsep p hp q hq).1 hpq
    have hr₁ := congrArg Prod.fst hret
    have hr₂ := congrArg Prod.snd hret
    have ha₁ := congrArg Prod.fst hadv
    have ha₂ := congrArg Prod.snd hadv
    change r.1 p = 0 at hr₁
    change r.2 p = 0 at hr₂
    change a.1 p = 0 at ha₁
    change a.2 p = 0 at ha₂
    simp [contract, Pi.sub_apply, hr₁, hr₂, ha₁, ha₂]
  · have h₁ : J.1 p = 0 := by
      by_contra hn
      exact hp (Or.inl (subset_tsupport _ hn))
    have h₂ : J.2 p = 0 := by
      by_contra hn
      exact hp (Or.inr (subset_tsupport _ hn))
    simp [contract, h₁, h₂]

end QG.Scalar.Fields
