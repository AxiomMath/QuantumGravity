import QG.Cutoffs.EndpointCost

/-! Quantitative comparison on the full fixed-site tail. Use the
last completed block strictly before a partial degree. No count
placement or lower bound on the stage demand is required. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel QG.Approximation Oscillator

variable {c : Constants} {L : Bands} {P : WeightedAxes} {t : Counts → Demand} {m : ℕ → ℕ}
    (b : TestedSeries c P L t m) {a : Site} {i d : ℕ}
    (ha : (counts a).index ≤ i) (hb : InBox a (i+1))

include ha hb

theorem bareCost (hl : b.degrees.J i ≤ d) (hd : Even d) :
    Charge c.quantum (coordinates (a.g+a.s)) (largeTest (i+1))
      (outcome (b.bare a d)) (outcome (b.bare a (b.degrees.J i)))
      (dyadic (i+1) - dyadic d / 2) := by
  obtain ⟨hs,hu⟩ := b.degrees.stage_interval
    ((b.degrees.increasing.monotone (Nat.zero_le _)).trans hl)
  let j := b.degrees.stage d
  have hj : i ≤ j := b.degrees.stage_ge hl
  have he := endpointCost b ha hb hj
  have ht : dyadic d ≤ dyadic (j+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((indexBelowDegree b.degrees j).trans_le hs)
  rcases hs.eq_or_lt with hs|hs
  · rw [← hs] at ht ⊢
    exact he.mono (sub_le_sub_left ((half_le_self (dyadic_pos _).le).trans ht) _)
  have hstep := (b.step_charge (ha.trans hj) (hb.mono (Nat.succ_le_succ hj)) hs hu.le hd).2
  have h := chargeRestrict hstep (largerTest (Nat.succ_le_succ hj)) le_rfl
  apply (h.trans he).mono
  linarith only [ht]

theorem wallCost (hl : b.degrees.J i ≤ d) (hd : Even d) (w : Wall) :
    Charge c.quantum (coordinates (a.g+a.s)) (largeTest (i+1))
      (outcome (b.data.regulator.law a (some (d,w))))
      (outcome (b.bare a (b.degrees.J i))) (dyadic (i+1)) := by
  rw [b.data.wallEq a hd w]
  have h := (b.wall_charge hd ((b.degrees.increasing.monotone ha).trans hl)
    (hb.mono (Nat.succ_le_succ (b.degrees.stage_ge hl))) w).2
  have he := chargeRestrict h (largerTest ((indexBelowDegree b.degrees i).trans_le hl)) le_rfl
  exact (he.trans (bareCost b ha hb hl hd)).mono (add_sub_cancel ..).le

theorem anchorCost {l : Level}
    (hl : allowedAt (fun _ _ => b.degrees.J i) a l) :
    Charge c.quantum (coordinates (a.g+a.s)) (largeTest (i+1))
      (outcome (b.data.regulator.law a l))
      (outcome (b.bare a (b.degrees.J i))) (dyadic (i+1)) := by
  rcases hl with rfl | ⟨d,w,hd,hi,rfl⟩
  · exact (testedData b).closedCharge (a := a) (degreeEventually.mpr
      ⟨b.degrees.J i,fun _ h he _ => wallCost b ha hb h he⟩)
  · exact wallCost b ha hb hi hd w

/-- A single estimate from Jᵢ, uniform in the whole shape box i+1,
the two levels and the two wall strengths. -/
theorem degreeCharge {l l' : Level} (hl : allowedAt (fun _ _ => b.degrees.J i) a l)
    (hl' : allowedAt (fun _ _ => b.degrees.J i) a l') :
    Charge c.quantum (coordinates (a.g+a.s)) (largeTest (i+1))
      (outcome (b.data.regulator.law a l)) (outcome (b.data.regulator.law a l')) (dyadic i) := by
  have h := anchorCost b ha hb hl'
  have he := (anchorCost b ha hb hl).trans ⟨(abs_sub_comm ..).trans_le h.bottom,h.products.symm⟩
  rwa [dyadicHalf,add_halves] at he

omit hb in
/-- At a fixed site take i large enough to include both the
count index and the shape bound. The same comparison applies to
all later levels, including infinity, in power i+1. -/
theorem groundCost (hs : InBox a i) {l l' : Level}
    (hl : allowedAt (fun _ _ => b.degrees.J i) a l)
    (hl' : allowedAt (fun _ _ => b.degrees.J i) a l') :
    let X := b.data.regulator.law a l
    let Y := b.data.regulator.law a l'
    |X.bottom - Y.bottom| ≤ dyadic i ∧
    InPower (occupationBasis c.quantum (coordinates (a.g+a.s))) (i+1)
      (X.dyn.S.vacuum - Y.dyn.S.vacuum) (dyadic i) ∧
    dist X.dyn.S.vacuum Y.dyn.S.vacuum ≤ dyadic i ∧
    dist (groundProjection X.dyn) (groundProjection Y.dyn) ≤ 2 * dyadic i := by
  intro X Y
  have simple (q : Level) (hq : allowedAt (fun _ _ => b.degrees.J i) a q) :
      (b.data.regulator.law a q).dyn.simple :=
    ((paddedOfSeries b.toChosenSeries).groundAtLevel a ((counts a).pos.trans_le ha)
      hs q (by rw [max_eq_right ha]; exact hq)).2.1
  have h := degreeCharge b ha (hs.mono (Nat.le_succ _)) hl hl'
  obtain ⟨u,v,hu,hv,hq⟩ := h.products.ground (P.basis a) [] (Nat.zero_le _)
    (by simp [BoundedProduct])
  change X.dyn.S.vacuum = u at hu
  change Y.dyn.S.vacuum = v at hv
  subst u v
  have hd : dist X.dyn.S.vacuum Y.dyn.S.vacuum ≤ dyadic i := by
    rw [dist_eq_norm]
    exact hq.norm
  exact ⟨h.bottom,hq,hd,(projectionDistance (simple l hl) (simple l' hl')).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))⟩

end QG.Cutoffs
