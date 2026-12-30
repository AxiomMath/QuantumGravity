import QG.Scalar.Scattering.UpperClock.TrialRows.FieldCompletion
import QG.Scalar.Scattering.Clustering.FieldFamilyLimit
import QG.Scalar.Scattering.Transport.FieldSeparable
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhaseRealization
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
import QG.Scalar.Scattering.Radial.RadialTranslateComposition

/-! A single phase space for both signed ends of the fitted trial.
The quotient annihilates exactly the families vanishing in norm. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private times_neBot from QG.Scalar.Scattering.Radial.RadialTranslateComposition

variable {c : Constants} {x : Realized c}

/-- Only the limiting Hilbert space is completed. The physical
representatives of the generators retain their original norm limits. -/
structure FieldRealization (x : Realized c) where
  G : Hilbert
  D : fieldFamilies x →ₗ[ℂ] G.E
  dense : DenseRange D
  phase : PhaseRealization (cocompact ℝ) G x.H
  core : ∀ u : fieldFamilies x,
    Tendsto (fun t => ‖phase.family t (D u) - u.val t‖) (cocompact ℝ) (𝓝 0)

theorem exists_fieldRealization (x : Realized c) : Nonempty (FieldRealization x) := by
  obtain ⟨S,hs,hS⟩ := fieldFamilies_separable x
  have hsep : ∀ u : fieldFamilies x, ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ S, ∀ᶠ t in cocompact ℝ, ‖u.val t - v.val t‖ ≤ ε := by
    intro u ε hε
    obtain ⟨v,hv,h⟩ := hS u ε hε
    exact ⟨v,hv,.of_forall h⟩
  obtain ⟨G,D,hd,hD⟩ := exists_fieldCompletion (H := x.H) (fieldFamilies x)
    (l := cocompact ℝ) (fun u v => fieldFamilies_inner u.property v.property) ⟨S,hs,hsep⟩
  obtain ⟨L,hL⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  have hi (v : D.range) : D (L v) = v.val := congrArg Subtype.val (LinearMap.congr_fun hL v)
  let J (t : ℝ) : D.range →ₗ[ℂ] x.H.E :=
    { toFun := fun v => (L v).val t
      map_add' := fun v w => by rw [map_add]; rfl
      map_smul' := fun a v => by rw [map_smul]; rfl }
  have hnorm (v : D.range) :
      Tendsto (fun t => ‖J t v‖) (cocompact ℝ) (𝓝 ‖v.val‖) := by
    have h := hD (L v)
    rw [hi] at h
    exact h
  have hclock : Tendsto (fun t : ℝ => ⌊‖t‖⌋₊) (cocompact ℝ) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_norm_cocompact_atTop
  obtain ⟨R,hR⟩ := PhaseRealization.exists_of_denseCore (G := G) (H := x.H) J hnorm hd _ hclock
  refine ⟨G,D,hd,R,fun u => ?_⟩
  have he := hD (L (D.rangeRestrict u) - u)
  rw [map_sub, hi, show (D.rangeRestrict u).val = D u from rfl, sub_self, norm_zero] at he
  have h := (tendsto_zero_iff_norm_tendsto_zero.mpr (hR (D.rangeRestrict u))).add
    (tendsto_zero_iff_norm_tendsto_zero.mpr he)
  rw [zero_add] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  refine h.congr fun t => ?_
  exact sub_add_sub_cancel (R.family t (D u)) (J t (D.rangeRestrict u)) (u.val t)

namespace FieldRealization

variable (R : FieldRealization x)

/-- Restrict the same representatives to one of the two time ends. -/
def signed (out : Bool) : PhaseRealization (times out) R.G x.H where
  family := R.phase.family
  inner_tendsto v w := (R.phase.inner_tendsto v w).mono_left (times_le_cocompact out)

theorem signed_core (out : Bool) (u : fieldFamilies x) :
    Tendsto (fun t => ‖(R.signed out).family t (R.D u) - u.val t‖) (times out) (𝓝 0) :=
  (R.core u).mono_left (times_le_cocompact out)

private theorem norm_core (out : Bool) (u : fieldFamilies x) :
    Tendsto (fun t => ‖u.val t‖) (times out) (𝓝 ‖R.D u‖) := by
  have h := (R.signed out).norm_tendsto (R.D u)
  apply h.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) (R.signed_core out u)
  rw [Real.dist_eq]
  exact abs_norm_sub_norm_le _ _

/-- Completion in the asymptotic norm is precisely eventual approximation
by finite families. Both implications hold separately at each time end. -/
theorem close_iff (out : Bool) (u : ℝ → x.H.E) :
    u ∈ fieldClose out (fieldFamilies x) ↔
      ∃ v : R.G.E, Tendsto (fun t => ‖u t - (R.signed out).family t v‖) (times out) (𝓝 0) := by
  let := times_neBot out
  let J := R.signed out
  constructor
  · intro hu
    let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
    have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ha (n : ℕ) : ∃ w : fieldFamilies x, ∀ᶠ t in times out, ‖u t - w.val t‖ ≤ δ n := by
      obtain ⟨w,hw,h⟩ := hu _ (hδ n)
      exact ⟨⟨w,hw⟩,h⟩
    choose w hw using ha
    have hC : CauchySeq (fun n => R.D (w n)) := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const (half_pos hε))
      refine ⟨N,fun n hn m hm => ?_⟩
      have hbound : ‖R.D (w n - w m)‖ ≤ δ n + δ m := by
        apply le_of_tendsto (R.norm_core out _)
        filter_upwards [hw n, hw m] with t h₁ h₂
        refine (norm_sub_le_norm_sub_add_norm_sub ((w n).val t) (u t) ((w m).val t)).trans ?_
        rw [norm_sub_rev _ (u t)]
        exact add_le_add h₁ h₂
      rw [dist_eq_norm, ← map_sub]
      exact hbound.trans_lt ((add_lt_add (hN n hn) (hN m hm)).trans_eq (add_halves ε))
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hC
    refine ⟨v, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    have hsmall : 0 < ε / 3 := by positivity
    obtain ⟨n,hn,hd⟩ := ((ht.eventually_lt_const hsmall).and
      (Metric.tendsto_nhds.mp hv _ hsmall)).exists
    rw [dist_eq_norm] at hd
    filter_upwards [hw n, (R.signed_core out (w n)).eventually_lt_const hsmall,
      (J.norm_tendsto (R.D (w n) - v)).eventually_lt_const hd] with t ha hb hc
    rw [map_sub] at hc
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (u t) ((w n).val t) (J.family t (R.D (w n)))
    rw [norm_sub_rev ((w n).val t)] at h₁
    apply (norm_sub_le_norm_sub_add_norm_sub (u t) (J.family t (R.D (w n))) (J.family t v)).trans_lt
    exact (add_lt_add (h₁.trans_lt (add_lt_add (ha.trans_lt hn) hb)) hc).trans_eq (by ring)
  · rintro ⟨v,hv⟩
    apply fieldClose_of_sub (v := fun t => J.family t v) _ (tendsto_zero_iff_norm_tendsto_zero.mpr hv)
    intro ε hε
    obtain ⟨_,⟨w,rfl⟩,hw⟩ := Metric.mem_closure_iff.mp (R.dense v) _ (half_pos hε)
    rw [dist_eq_norm] at hw
    refine ⟨w.val,w.property,?_⟩
    filter_upwards [(J.norm_tendsto (v - R.D w)).eventually_lt_const hw,
      (R.signed_core out w).eventually_lt_const (half_pos hε)] with t ht hs
    rw [map_sub] at ht
    exact (norm_sub_le_norm_sub_add_norm_sub _ (J.family t (R.D w)) _).trans
      ((add_le_add ht.le hs.le).trans_eq (add_halves ε))

end FieldRealization

end QG.Scalar.Scattering
