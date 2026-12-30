import QG.Cutoffs.ShapeOutputs

/-! The empty column determines convergence of all columns under the graph estimates. For
the chosen family the normalized projections converge even in the number graphs on each
shape box. -/

noncomputable section
open Filter NormedSpace
open scoped InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Construction Oscillator QG.Geometry QG.Approximation

variable {c : Constants}

/-- With these phases the fixed-site limit is equivalent to the ground comparison, even for
a degenerate ground space. -/
theorem RawConvergence.fixed_iff {r : Regulator c} {a : Site} (h : RawConvergence r a)
    (hc : IsCompactOperator (resolvent (r.law a none))) {X : FiniteValues r}
    (hx : FiniteRuns r X) (hb : ProductBounds r a (X a)) :
    FixedDegreeLimit r a ↔ GroundAt r a := by
  refine ⟨fixedGround a,fun ho => ?_⟩
  obtain ⟨Y,hr,hu⟩ := h.products (hx.eventual a) ho hb
  have hy : AtSite r X a Y := ⟨hr,hu⟩
  exact ⟨hc,h.strong,h.bottom,hy.oriented hx⟩

namespace PaddedData

theorem groundAtLevel {p : Plan c} {q : Degrees} {r : References p} (D : PaddedData p q r)
    (a : Site) {j : ℕ} (hj : 1 ≤ j) (ha : InBox a j) (l : Level)
    (hl : l = none ∨ ∃ d t, Even d ∧ q.J (max (counts a).index j) ≤ d ∧ l = some (d,t)) :
    let L := D.direct.regulator.law a l
    let v := refVector r a
    Trial L v (r a).κ (r a).Δ ∧ L.dyn.simple ∧ 7/8 ≤ ‖groundProjection L.dyn v‖ ^ 2 ∧
      L.dyn.S.vacuum = normalize (groundProjection L.dyn v) ∧
      ∀ x y, Graph L.dyn.energy.operator x y → ⟪x,L.dyn.S.vacuum⟫_ℂ = 0 →
        (7 * (r a).Δ / 8) * ‖x‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re := by
  have h : Trial (D.direct.regulator.law a l) (refVector r a) (r a).κ (r a).Δ ∧
      Oriented (D.direct.regulator.law a l).dyn (refVector r a) := by
    rcases hl with rfl | ⟨d,t,he,hd,rfl⟩
    · exact ⟨(D.direct.limits a).1,D.direct.trials.phase a⟩
    · exact D.direct.trials.finite a j hj ha d he hd t
  obtain ⟨ht,ho⟩ := h
  exact ⟨ht,ht.simple,ht.projectionBound,ho ht.projectionNe,fun _ _ => ht.separated⟩

/-- The common endpoint slack bounds the gap before all shapes, strengths and later levels.
Apply the endpoint estimate to the radial construction. -/
theorem gapOnBox {p : Plan c} {q : Degrees} {r : References p} (D : PaddedData p q r)
    (A : Counts) {j : ℕ} (hj : 1 ≤ j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, counts a = A → InBox a j → δ ≤ 7 * (r a).Δ / 8 ∧
      ∀ l : Level, (l = none ∨ ∃ d t, Even d ∧ q.J (max A.index j) ≤ d ∧ l = some (d,t)) →
      let L := D.direct.regulator.law a l
      ∀ x y, Graph L.dyn.energy.operator x y → ⟪x,L.dyn.S.vacuum⟫_ℂ = 0 →
        δ * ‖x‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re := by
  let m := max A.index j
  have hJ : q.J A.index ≤ q.J m := q.increasing.monotone (le_max_left _ _)
  obtain ⟨_,ε,_,hε,h⟩ := D.stages.bare A (q.even m) hJ
  refine ⟨7 * ε,by positivity,fun a ha hb => ?_⟩
  have hm : j ≤ q.stage (q.J m) := (le_max_right A.index j).trans (q.stage_ge le_rfl)
  obtain ⟨ht,hc⟩ := h a ha (hb.mono (Nat.le_succ_of_le hm))
  have hl := (le_max_right _ _).trans (ht.trial.lower (r a).r)
  rw [(r a).unit,inner_self_eq_norm_sq_to_K,(r a).unit] at hl
  simp only [one_pow,RCLike.ofReal_one,norm_one,sub_self,mul_zero,add_zero,mul_one] at hl
  unfold Reference.limit at hc
  have hd : 7 * ε ≤ 7 * (r a).Δ / 8 := by linarith
  refine ⟨hd,fun l hL x y hg ho => ?_⟩
  have hstep := D.groundAtLevel a hj hb l (by rw [ha]; exact hL)
  exact (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans (hstep.1.separated hg ho)

variable {F : WeightedAxes} {C : Chart c} {b : Series}
    {hp : ∀ a, PlaneBounds C (liftLinear (F.basis a))}
    {q : Degrees} {r : References (F.plan C b hp)}
    (D : PaddedData (F.plan C b hp) q r)
    {g s j : ℕ}

theorem normalizedOnBox (k : ℕ) (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    let R := D.direct.regulator
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ d ≥ N, Even d → ∀ t,
      let P := fun l => groundProjection (R.law a l).dyn (refVector r a)
      let T := numberPower R a k
      7/8 ≤ ‖P (some (d,t))‖ ^ 2 ∧ 7/8 ≤ ‖P none‖ ^ 2 ∧
      ∃ y w, Graph T (normalize (P (some (d,t)))) y ∧ Graph T (normalize (P none)) w ∧
        dist (normalize (P (some (d,t)))) (normalize (P none)) < ε ∧ dist y w < ε := by
  let z : Sample 0 := (fun i => Fin.elim0 i, 0)
  obtain ⟨N,hN⟩ := D.graphsOnBox (g := g) (s := s) k hj (isCompact_singleton (x := z)) [] [] hε
  refine ⟨max N (q.J (max (countIndex g s) j)),fun a hg hs ha d hd he t => ?_⟩
  subst g s
  have hf := D.groundAtLevel a hj ha (some (d,t))
    (Or.inr ⟨d,t,he,le_of_max_le_right hd,rfl⟩)
  have hi := D.groundAtLevel a hj ha none (Or.inl rfl)
  obtain ⟨u,v,y,w,hu,hv,hy,hw,h₁,h₂⟩ :=
    hN a rfl rfl ha d (le_of_max_le_left hd) he t z rfl
  change (D.direct.regulator.law a (some (d,t))).dyn.S.vacuum = u at hu
  change (D.direct.regulator.law a none).dyn.S.vacuum = v at hv
  subst u v
  refine ⟨hf.2.2.1,hi.2.2.1,y,w,?_⟩
  rw [← hf.2.2.2.1,← hi.2.2.2.1]
  exact ⟨hy,hw,h₁,h₂⟩

end PaddedData
end QG.Cutoffs
