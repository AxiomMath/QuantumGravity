import QG.Scalar.Scattering.LowerClock.LateProjectedSplice
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialAdjustedLocal
import QG.Scalar.Scattering.LowerClock.LowerClockBandCompression
import QG.Scalar.Scattering.PairComparison.PairCompression

/-! Finite angular compressions at an arbitrary smaller lab threshold.
The count projection of the actual derivative agrees exactly with each
of them on the required low-energy subspace. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass Fields

open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private lowerClock_cut_count lowerClock_cut_idempotent
  from QG.Scalar.Scattering.LowerClock.LowerClockBandCompression
open private number_preserves_energy from QG.Scalar.Scattering.PairComparison.PairCompression

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {d : ActiveBands.Data} {ϑ : Cutoff} {B b : ℝ} {w : ℕ → Option ℝ}

def lateCompression (G : LowerClockGatedOperator p A ϑ d B) (N : ℕ) : Op x.H :=
  let P := LowerClock.cut x B N
  P * G.op * P

theorem lateCompression_apply (G : LowerClockGatedOperator p A ϑ d B)
    {N : ℕ} {u : x.H.E} (hu : finiteCount x N u) :
    lateCompression G N u = x.F.number.P (Iic (N:ℝ)) (G.op u) := by
  let P := LowerClock.cut x B N
  let Q := x.F.number.P (Iic (N:ℝ))
  let R := LowerClock.gate x B
  have hP : P = R * Q := ContinuousLinearMap.ext (LowerClock.cut_apply_eq_gate x B N)
  have hP' : P = Q * R := by
    calc
      P = star P := (lowerClock_cut_adjoint B N).symm
      _ = Q * R := by
        rw [hP,star_mul,(x.F.number.symm _ measurableSet_Iic).star_eq,
          (LowerClock.gate_isSelfAdjoint x B).star_eq]
  have he : P * G.op * P = Q * G.op * Q := calc
    _ = (Q*R) * G.op * (R*Q) := by nth_rw 1 [hP']; rw [hP]
    _ = Q * (R * G.op * R) * Q := by simp only [mul_assoc]
    _ = Q * G.op * Q := by rw [G.compressed]
  change (P * G.op * P) u = Q (G.op u)
  rw [he,mul_apply_eq_comp,mul_apply_eq_comp,show Q u = u from hu]

theorem lateCompression_bands (G : LowerClockGatedOperator p A ϑ d B) (N : ℕ) (u v : x.H.E) :
    let P := LowerClock.cut x B N
    HasSum (fun j => LowerClock.band p A ϑ d j N (P u) (P v)) ⟪v, lateCompression G N u⟫_ℂ := by
  intro P
  let q (z : x.H.E) : collisionCoreSubmodule x :=
    ⟨P z, N, B, LowerClock.cut_boundedEnergy x B N z,lowerClock_cut_count B N z⟩
  have he := G.entry N (q u) (q v) (lowerClock_cut_count B N u) (lowerClock_cut_count B N v)
  change HasSum (fun j => LowerClock.band p A ϑ d j N (P (P u)) (P (P v)))
    ⟪P v,G.op (P u)⟫_ℂ at he
  rw [lowerClock_cut_idempotent,lowerClock_cut_idempotent] at he
  change HasSum _ ⟪v,P (G.op (P u))⟫_ℂ
  rw [← P.adjoint_inner_left,show P.adjoint = P from lowerClock_cut_adjoint B N]
  exact he

theorem lateCompression_count (G : LowerClockGatedOperator p A ϑ d B) (N : ℕ) (u : x.H.E) :
    finiteCount x N (lateCompression G N u) := lowerClock_cut_count B N _

theorem lateCompression_energy (G : LowerClockGatedOperator p A ϑ d B)
    {N : ℕ} {h : ℝ} {u : x.H.E} (hu : boundedEnergy x h u) (hc : finiteCount x N u) :
    boundedEnergy x (Real.exp 1 * h) (lateCompression G N u) := by
  rw [lateCompression_apply G hc]
  exact number_preserves_energy N (rareReturn_adjusted_boundedEnergy_all G hu)

theorem lateCompression_derivative (g : GeneratorLaw p A true) (T : Carrier x ϑ w)
    (G : LowerClockGatedOperator p A ϑ d B) (G' : LowerClockGatedOperator p A ϑ d b)
    {h : ℝ} {N : ℕ} (hh : 0 < h) (hB : Real.exp 1 * h < B) (hb : Real.exp 1 * h < b)
    (hcap : Real.exp 1 * h ≤ c.mass * Real.exp (-((N:ℝ)^2)))
    (u : collisionCoreSubmodule x) (hu : boundedEnergy x h u) (hN : finiteCount x N u) :
    x.F.number.P (Iic (N:ℝ)) (lowerClock_spliceAction g T G u) = lateCompression G' N u := by
  refine (late_projected_splice g T G hh hB hcap u hu hN).trans ?_
  change lateCompression G N u = _
  rw [lateCompression_apply G hN,lateCompression_apply G' hN,
    rareReturn_adjusted_eq_lowerThreshold G G' hh.le hB hb u hu]

end QG.Scalar.Scattering
