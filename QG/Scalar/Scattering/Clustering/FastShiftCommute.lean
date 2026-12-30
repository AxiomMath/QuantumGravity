import QG.Scalar.Scattering.Clustering.FastShiftSpin
import QG.Scalar.Scattering.Shifts.HardShiftGatedFlow

/-! The two-scalar spectator mask commutes with the full gated shift. -/

noncomputable section
open Filter MeasureTheory NormedSpace ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private spinTensorCount from QG.Scalar.Scattering.PairComparison.PairShiftProject
open private hardShiftGatedRaising_series gatedShiftBlock
  from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator

private theorem fastShift_shiftPair_mask {c : Constants} {B : ℝ} (d : HardShift.Data c B)
    {n : ℕ} (b : Spins n) (t : ℕ) (u : Sector 2) (v : Sector 3) :
    LowerClock.shiftPair d
        (fun p i => if spinTensorCount (Fin.append i b) = t then u p i else 0) v =
      LowerClock.shiftPair d u
        (fun q j => if spinTensorCount (Fin.append j b) = t + 1 then v q j else 0) := by
  unfold LowerClock.shiftPair sectorInner
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  apply Finset.sum_congr rfl
  intro j _
  simp only [cartesian, fastShift_raise_mask]
  split_ifs <;> simp

/-- An operator that selects exactly two scalar slots in every gated spectator
section commutes with the sum of the gated raising blocks. -/
theorem fastShift_raise_commute {c : Constants} {x : Realized c} {B : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass/2) (P : Op x.H) (hp : IsSelfAdjoint P)
    (h : ∀ (N r n : ℕ) (b : Spins n) (v : x.H.E), ∀ᵐ k : Shell n ∂volume,
      spectator (r := r) x (LowerClock.cut x B N (P v)) k b =ᵐ[volume]
        fun q s => if spinTensorCount (Fin.append s b) + 2 = r+n then
          spectator x (LowerClock.cut x B N v) k b q s else 0) :
    Commute P (hardShiftGatedRaising hB hb) := by
  have hBlock (n : ℕ) (u v : x.H.E) :
      gatedShiftBlock hB hb n (P u) v = gatedShiftBlock hB hb n u (P v) := by
    unfold gatedShiftBlock RadialForms.lifted
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    apply integral_congr_ae
    filter_upwards [h (n+3) 2 n b u, h (n+3) 3 n b v] with k hu hv
    have h₂ (i : Spins 2) : spinTensorCount (Fin.append i b) + 2 = 2+n ↔
        spinTensorCount (Fin.append i b) = n := by omega
    have h₃ (j : Spins 3) : spinTensorCount (Fin.append j b) + 2 = 3+n ↔
        spinTensorCount (Fin.append j b) = n+1 := by omega
    simp only [h₂] at hu
    simp only [h₃] at hv
    calc
      _ = LowerClock.shiftPair (hardShiftData c hB hb)
          (fun q i => if spinTensorCount (Fin.append i b) = n then
            spectator x (LowerClock.cut x B (n+3) u) k b q i else 0)
          (spectator x (LowerClock.cut x B (n+3) v) k b) :=
        lowerClock_shiftPair_congr _ hu EventuallyEq.rfl
      _ = LowerClock.shiftPair (hardShiftData c hB hb)
          (spectator x (LowerClock.cut x B (n+3) u) k b)
          (fun q j => if spinTensorCount (Fin.append j b) = n+1 then
            spectator x (LowerClock.cut x B (n+3) v) k b q j else 0) :=
        fastShift_shiftPair_mask _ b n _ _
      _ = _ := lowerClock_shiftPair_congr _ EventuallyEq.rfl hv.symm
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  change ⟪v, P (hardShiftGatedRaising hB hb u)⟫_ℂ =
    ⟪v, hardShiftGatedRaising hB hb (P u)⟫_ℂ
  rw [← P.adjoint_inner_left, hp.adjoint_eq, hardShiftGatedRaising_series,
    hardShiftGatedRaising_series]
  exact tsum_congr fun n => (hBlock n u v).symm

/-- A self-adjoint operator commuting with gated raising also commutes with
every time of the gated shift flow. -/
theorem fastShift_flow_commute {c : Constants} {x : Realized c} {B : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass/2) (P : Op x.H) (hp : IsSelfAdjoint P)
    (hc : Commute P (hardShiftGatedRaising hB hb)) (t : ℝ) :
    Commute P (unitaryOp ((hardShiftGatedFlow hB hb).run t)) := by
  have he : unitaryOp ((hardShiftGatedFlow (x := x) hB hb).run t) =
      exp (t • hardShiftGatedSkew hB hb) :=
    ContinuousLinearMap.ext (hardShiftGatedFlow_apply hB hb t)
  have ha : Commute P (hardShiftGatedRaising (x := x) hB hb).adjoint := by
    simpa only [hp.star_eq, ContinuousLinearMap.star_eq_adjoint] using hc.star_star
  rw [he, hardShiftGatedSkew]
  exact ((hc.sub_right ha).smul_right t).exp_right

end QG.Scalar.Scattering
