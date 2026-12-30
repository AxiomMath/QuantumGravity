import QG.Scalar.Geometry.Spacetime.IsometryPropagation
import QG.Scalar.Geometry.Spacetime.GaugeCalculus

/-! Vertical causal segments supply connected traces in open subdevelopments. -/

noncomputable section
open Set Matrix

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

private theorem vertical_causalPiece {A : Wait} (hI : OrdConnected A.times)
    (hV : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) ≤ 0)
    {s t : ℝ} (hs : s ∈ A.times) (ht : t ∈ A.times) (hst : s ≤ t) (r : Space3) :
    causalPiece A.metric A.times (s,r) (t,r) := by
  let f : ℝ → Four := fun a => (s + (t-s) * a,r)
  have hD (a : ℝ) : HasDerivAt f ((t-s),0) a := by
    have he := (hasDerivAt_const a s).fun_add ((hasDerivAt_id a).const_mul (t-s))
    exact (by simpa only [id_eq, mul_one, zero_add] using he :
      HasDerivAt (fun a => s + (t-s) * a) (t-s) a).prodMk (hasDerivAt_const a r)
  refine ⟨f, by simp [f], by simp [f], ?_, fun a ha => ?_⟩
  · exact (contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk contDiff_const
  have hfa : (f a).1 ∈ A.times := hI.out hs ht ⟨by dsimp [f]; nlinarith only [ha.1,hst],
    by dsimp [f]; nlinarith only [mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hst)]⟩
  have hscale : metricPair (A.metric (f a)) ((t-s),0) ((t-s),0) =
      (t-s)^2 * metricPair (A.metric (f a)) (1,0) (1,0) := by
    have he : ((t-s), (0 : Space3)) = (t-s) • ((1,0) : Four) := by simp
    rw [he]
    simp only [metricPair, ← coordinate_apply, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [(hD a).deriv]
  exact ⟨hfa, sub_nonneg.mpr hst, hscale ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hV _ hfa)⟩

/-- In a strip on which coordinate time lines are causal, the vertical trace
from an overlap point to the marked slice stays in both subdevelopments. -/
theorem subdevelopment_vertical_trace {A : Wait} {O : Set Space3} {U V : Set Four}
    (hU : IsSubdevelopment A O U) (hV : IsSubdevelopment A O V)
    (hI : OrdConnected A.times)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) ≤ 0)
    {p : Four} (hp : p ∈ U ∩ V) :
    ∃ r ∈ O, ∃ S : Set Four, IsPreconnected S ∧ S ⊆ U ∩ V ∧
      (A.time,r) ∈ S ∧ p ∈ S := by
  have hdev : p ∈ development A.metric A.times A.time O := interior_subset (hU.inside hp.1)
  have ht : p.1 ∈ A.times := hdev.1
  let a := min A.time p.1
  let b := max A.time p.1
  have ha : a ∈ A.times := by
    rcases min_choice A.time p.1 with h | h
    · simpa only [a, h] using A.time_mem
    · simpa only [a, h] using ht
  have hb : b ∈ A.times := by
    rcases max_choice A.time p.1 with h | h
    · simpa only [b, h] using A.time_mem
    · simpa only [b, h] using ht
  have hreach (s t : ℝ) (hs : s ∈ A.times) (ht : t ∈ A.times) (h : s ≤ t) :
      Reaches A.metric A.times (s,p.2) (t,p.2) :=
    Relation.ReflTransGen.single (vertical_causalPiece hI hVert hs ht h p.2)
  have hr : p.2 ∈ O := by
    apply hdev.2
    rcases le_total A.time p.1 with h|h
    · exact Or.inl (hreach _ _ A.time_mem ht h)
    · exact Or.inr (hreach _ _ ht A.time_mem h)
  let S := (fun t : ℝ => (t,p.2)) '' Icc a b
  have hS : IsPreconnected S := isPreconnected_Icc.image _
    (continuous_id.prodMk continuous_const).continuousOn
  refine ⟨p.2, hr, S, hS, ?_, ⟨A.time, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩,
    ⟨p.1, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s ∈ A.times := hI.out ha hb hs
  have hto : (A.time ≤ s ∧ Reaches A.metric A.times (s,p.2) p) ∨
      (s ≤ A.time ∧ Reaches A.metric A.times p (s,p.2)) := by
    rcases le_total A.time p.1 with h|h
    · have hm : a = A.time := min_eq_left h
      have hM : b = p.1 := max_eq_right h
      exact Or.inl ⟨hm ▸ hs.1, hreach _ _ hs' ht (hM ▸ hs.2)⟩
    · have hm : a = p.1 := min_eq_right h
      have hM : b = A.time := max_eq_left h
      exact Or.inr ⟨hM ▸ hs.2, hreach _ _ ht hs' (hm ▸ hs.1)⟩
  exact ⟨hU.towardsSlice p hp.1 _ hs' hto, hV.towardsSlice p hp.2 _ hs' hto⟩

end QG.Scalar.Geometry
