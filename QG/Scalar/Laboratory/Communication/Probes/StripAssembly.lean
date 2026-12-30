import QG.Scalar.Laboratory.Communication.Probes.SplitFrame
import QG.Scalar.Measurements.Laboratory.MeasuredHistory
import QG.Scalar.Laboratory.Communication.Probes.CenterCutData

noncomputable section
open Filter Set
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Fields Canonical.AppliedStress

set_option autoImplicit false

theorem strip_assembly {c : Constants} {x : Realized c}
    (Y : fifth x → ℝ → Label → x.H.E) (V : Label → x.H.E)
    (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
    (hVc : Continuous V)
    (hY : ∀ v s z, Graph (x.D.field z).operator (offset x s v.val) (Y v s z))
    (hV : ∀ z, Graph (x.D.field z).operator x.o (V z))
    (hTc : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))
    (hPair : ∀ s z w (v u : fifth x), ⟪v.val, T s z w u⟫_ℂ = ⟪Y v s z, Y u s w⟫_ℂ)
    (R : Smoothing) (B : ℝ) (M K : ℝ → ℝ)
    (hM : ∀ ρ, 0 < ρ → 0 ≤ M ρ) (hK : ∀ ρ, 0 < ρ → 0 ≤ K ρ)
    (row : SplitFrame → Space3 → Index → Index → fifth x →ₗ[ℂ] x.H.E)
    (bounds : ∀ (p : SplitFrame) r i j v,
      Tendsto (fun n => labSplitCut V T hVc hTc R p.positive p.posDef n r i j v)
        atTop (𝓝 (row p r i j v)) ∧
      (∀ n, ‖labSplitCut V T hVc hTc R p.positive p.posDef n r i j v‖ ≤ M p.ρ * weight x v) ∧
      (2 ≤ p.ρ → ‖row p r i j v‖ ≤ B*p.ρ^(-3:ℤ)*(1+Real.log p.ρ)^B*weight x v) ∧
      ∀ y, Graph (x.F.energy.power 3) (x.J.symm v.val) y → ‖row p r i j v‖ ≤ K p.ρ * ‖y‖)
    (smooth : ∀ (p : SplitFrame) i j v, ContDiff ℝ ∞ (fun a => row p a i j v) ∧ ∀ m : ℕ, ∀ r,
      Tendsto (fun n => iteratedFDeriv ℝ m
        (fun a => labSplitCut V T hVc hTc R p.positive p.posDef n a i j v) r)
        atTop (𝓝 (iteratedFDeriv ℝ m (fun a => row p a i j v) r)))
    (cost : ∀ m : ℕ, ∃ A > (0 : ℝ), ∀ p : SplitFrame, 2 ≤ p.ρ → ∀ i j v r,
      p.ρ^m * ‖iteratedFDeriv ℝ m (fun a => row p a i j v) r‖ ≤
        A*p.ρ^(-3:ℤ)*(1+Real.log p.ρ)^A*weight x v) :
    SplitSupply x R B := by
  intro d hd a b _ g hg hmetric
  let I := Icc a b
  have widthPositive (ρ : Width d) : 0 < ρ.val := by
    rcases ρ.property with h | h
    · rw [h]
      exact div_pos hd (by norm_num)
    · exact h.1
  have posDef (u : I) (r : Space3) : (spatialBlock (g (u.val,r))).PosDef :=
    (hmetric (u.val,r) u.property).1
  have flatEntry (k l : Axis) : flat4 k.succ l.succ = (1 : Mat3) k l := rfl
  let frame (u : I) (r : Space3) (ρ : Width d) : SplitFrame :=
    { ρ := ρ.val
      positive := widthPositive ρ
      h := spatialBlock (g (u.val,r))
      posDef := posDef u r
      margin := fun k l => by
        change |g (u.val,r) k.succ l.succ - (1 : Mat3) k l| ≤ 3/16
        rw [← flatEntry]
        exact (hmetric (u.val,r) u.property).2 k.succ l.succ }
  let table : Table x R B d I g := fun u r ρ =>
    let p := frame u r ρ
    measuredSplitRows Y V T hVc hY hV hTc hPair R p.positive p.posDef (row p)
      (fun hρ a i j v => (bounds p a i j v).2.2.1 hρ)
      (fun a i j v => (bounds p a i j v).1)
  choose A hA derivativeBound using cost
  refine ⟨{ table := table, cuts := ?_, cutBound := ?_, energy := ?_, centers := ?_ }⟩
  · intro r ρ n i j v
    exact labSplitCut_measurable V T hVc hTc R (widthPositive ρ) hg posDef r n i j v
  · intro ρ
    exact ⟨M ρ.val, hM ρ.val (widthPositive ρ),
      fun u r i j v n => (bounds (frame u r ρ) r i j v).2.1 n⟩
  · intro ρ r i j
    exact ⟨K ρ.val, hK ρ.val (widthPositive ρ),
      fun u v y hy => (bounds (frame u r ρ) r i j v).2.2.2 y hy⟩
  · intro ρ
    refine ⟨A, hA, fun u r => ?_⟩
    let p := frame u r ρ
    refine ⟨labSplitCut_smooth V T hVc hTc R p.positive p.posDef,
      fun i j v => (smooth p i j v).1, fun m => ?_⟩
    exact ⟨fun a i j v => (smooth p i j v).2 m a,
      fun hρ a i j v => derivativeBound m p hρ i j v a⟩

end QG.Scalar.Measurements.Laboratory
