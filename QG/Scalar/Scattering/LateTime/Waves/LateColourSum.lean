import QG.Scalar.Scattering.DatedPackets.DatedColourDistribute
import QG.Scalar.Scattering.Trees.Expansion.FastTreeColour

/-! The chronological polynomial applied to a sum of occupation
sectors on one low-energy interval, before the final free inversion. -/

noncomputable section

open Filter Set Finset
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private fastTreeColour_countEnergy from QG.Scalar.Scattering.Trees.Expansion.FastTreeColour

variable {c : Constants} {x : Realized c} {S : Sectors x.H}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}

private theorem late_single_degree (S : Sectors x.H) (m : ℕ) (v : x.H.E) :
    DatedDegree S m 0 (orderedCount S m v) := by
  intro q hq
  have h : q = m := by
    by_contra hne
    exact hq (by rw [orderedCount_count, ite_eq_right hne])
  subst q
  exact ⟨Nat.pos_of_ne_zero, le_rfl, le_rfl, rfl⟩

/-- A general bounded-count input may have both parities. The loss for
the finite decomposition is uniform in the input, time and scale. -/
theorem DatedRotation.late_sum (h : DatedRotation x S Z Γ) (hF : x.F = S.fock c.hbar)
    (n k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ v ∈ orderedLow S n, boundedEnergy x (c.hbar * (1/L)) v →
      let y := datedColourSum c Γ k v
      y ∈ orderedLow S (n+k) ∧ boundedEnergy x (c.hbar * L ^ (-1+ε)) y ∧
      (orderedCount S 0 v = 0 → orderedCount S 0 y = 0) ∧
      ‖Z v - y‖ ≤ ((n : ℝ)+1)*((k : ℝ)+2)*((L ^ (-1+ε))^(k+1)*‖v‖) := by
  let I := range (k+1)
  let J (i : ℕ) := range (k-i+1)
  filter_upwards [eventually_all.mpr (fun m : Fin (n+1) => h.remainder m 0 k hε),
    (eventually_all_finset I).mpr (fun i _ => (eventually_all_finset (J i)).mpr
      fun j _ => (h.distribute n i j).and (eventually_all.mpr
        (fun m : Fin (n+1) => h.pair m 0 i j hε))), eventually_gt_atTop (0 : ℝ)]
    with L hr hterms hL v hv he
  let z := fun m : Fin (n+1) => orderedCount S m v
  have hz : ∑ m, z m = v := by
    dsimp only [z]
    rw [Fin.sum_univ_eq_sum_range (fun m => orderedCount S m v)]
    exact orderedLow_sum S hv
  have hzn (m : Fin (n+1)) : z m ∈ orderedLow S n := by
    refine orderedLow_of_count S (Nat.le_of_lt_succ m.isLt) ?_
    rw [show z m = orderedCount S m v from rfl, orderedCount_count, ite_eq_left rfl]
  have hze (m : Fin (n+1)) := fastTreeColour_countEnergy hF he m
  have hznorm (m : Fin (n+1)) : ‖z m‖ ≤ ‖v‖ :=
    (fromSpectral (S.fock c.hbar).number).toEvents.contract (measurableSet_singleton _) v
  have hpair (i) (hi : i ∈ I) (j) (hj : j ∈ J i) :
      datedColourPair c Γ i j v = ∑ m, datedColourPair c Γ i j (z m) := by
    have hd := (hterms i hi j hj).1 z hzn hze
    rwa [hz] at hd
  have hentry (i) (hi : i ∈ I) (j) (hj : j ∈ J i) (m : Fin (n+1)) :=
    (hterms i hi j hj).2 m (z m) (late_single_degree S m v) (hze m)
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · unfold datedColourSum
    refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun j hj => ?_
    rw [hpair i hi j hj]
    refine Submodule.sum_mem _ fun m _ => orderedLow_mono S ?_ (hentry i hi j hj m).1.low
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    omega
  · rw [datedColourSum, boundedEnergy, map_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [map_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [hpair i hi j hj, map_sum]
    exact sum_congr rfl fun m _ => (hentry i hi j hj m).2.1
  · intro h₀
    rw [datedColourSum, map_sum]
    refine sum_eq_zero fun i hi => ?_
    rw [map_sum]
    refine sum_eq_zero fun j hj => ?_
    rw [hpair i hi j hj, map_sum]
    refine sum_eq_zero fun m _ => ?_
    obtain ⟨hd,_,hn⟩ := hentry i hi j hj m
    by_cases hm : m.val = 0
    · have hzero : z m = 0 := by simp only [z,hm,h₀]
      rw [hzero,norm_zero,mul_zero] at hn
      rw [hzero,norm_le_zero_iff.mp hn,map_zero]
    exact by_contra fun hne => (lt_irrefl 0) ((hd 0 hne).1 hm)
  · have hsum : datedColourSum c Γ k v = ∑ m, datedColourSum c Γ k (z m) := by
      simp only [datedColourSum]
      rw [sum_comm (s := univ)]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm (s := univ)]
      exact sum_congr rfl fun j hj => hpair i hi j hj
    rw [hsum, show Z v = ∑ m, Z (z m) by rw [← map_sum,hz], ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin (n+1), ((k : ℝ)+2)*((L ^ (-1+ε))^(k+1)*‖v‖) := by
        refine sum_le_sum fun m _ => (hr m (z m) (late_single_degree S m v) (hze m)).trans ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hznorm m) (by positivity)) (by positivity)
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,mul_assoc]

end QG.Scalar.Scattering
