import QG.Scalar.Scattering.LowerClock.LateTotalTail
import QG.Scalar.Scattering.Collision.Angular.FullMixedCrossing
import QG.Scalar.Scattering.LowerClock.LowerClockSpliceAction

/-! Number-projection error of the exact lower splice. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical LogMass

open private countCut_compl from QG.Scalar.Scattering.Collision.Angular.FullMixedCrossing
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private rareReturn_gate_preservesEnergy from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalColumn

/-- Each total column contributes its finite-count approximation error.
A dual bound against core vectors above the same count cutoff controls
the remaining angular column. -/
theorem late_splice_cut {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ} {w : ℕ → Option ℝ}
    (core : FullCollisionCoreBounds p A) (hr : OrdinaryBandReserve p A)
    (g : GeneratorLaw p A true) (T : Carrier x ϑ w)
    (G : LowerClockGatedOperator p A ϑ d B) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → c.vertex * (Real.exp 1 * h) ≤ 1 →
      ∀ (N : ℕ) (u : collisionCoreSubmodule x), boundedEnergy x h u → finiteCount x N u →
        ∀ K : ℝ, 0 ≤ K →
          (∀ v : collisionCoreSubmodule x, x.F.number.P (Iic ((N + (k + 2) : ℕ) : ℝ)) v = 0 →
            ‖⟪(v : x.H.E), G.op u⟫_ℂ‖ ≤ K * h ^ k * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖) →
          let y := lowerClock_spliceAction g T G u
          ‖y - x.F.number.P (Iic ((N + (k + 2) : ℕ) : ℝ)) y‖ ≤
            (C + K) * h ^ k * ‖(u : x.H.E)‖ := by
  obtain ⟨M, hM, htail⟩ := late_total_tail core hr g T B k
  refine ⟨2 * M, by positivity, ?_⟩
  intro h hh hsmall N u hu hN K hK hdual y
  let m := N + (k + 2)
  let P := x.F.number.P (Iic (m : ℝ))
  let Q := x.F.number.P (Ioi (m : ℝ))
  let J := K * h ^ k * ‖(u : x.H.E)‖
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hres (v : x.H.E) : v - P v = Q v :=
    DFunLike.congr_fun (countCut_compl (x := x) m) v
  have hcontract (v : x.H.E) : ‖Q v‖ ≤ ‖v‖ :=
    (fromSpectral x.F.number).toEvents.contract measurableSet_Ioi v
  have hPQ (v : x.H.E) : P (Q v) = 0 := by
    have hPP : P * P = P := by
      change x.F.number.P (Iic (m : ℝ)) * x.F.number.P (Iic (m : ℝ)) = _
      rw [← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    rw [← hres v, map_sub, show P (P v) = P v from DFunLike.congr_fun hPP v, sub_self]
  have hnorm {a b : x.H.E} (hb : finiteCount x m b) : ‖Q a‖ ≤ ‖a - b‖ := by
    have hQb : Q b = 0 := by rw [← hres b, show P b = b from hb, sub_self]
    simpa only [map_sub, hQb, sub_zero] using hcontract (a - b)
  have htest (v : x.H.E) (hv : v ∈ collisionCore x) :
      ‖⟪v, Q (G.op u)⟫_ℂ‖ ≤ J * ‖v‖ := by
    let v' : collisionCoreSubmodule x := ⟨Q v, numberCutCore_mem (m : ℝ) ⟨v, hv⟩⟩
    have hQ : Q.adjoint = Q := (x.F.number.symm _ measurableSet_Ioi).adjoint_eq
    calc
      _ = ‖⟪(v' : x.H.E), G.op u⟫_ℂ‖ := by
        change ‖⟪v, Q (G.op u)⟫_ℂ‖ = ‖⟪Q v, G.op u⟫_ℂ‖
        rw [← ContinuousLinearMap.adjoint_inner_right, hQ]
      _ ≤ J * ‖Q v‖ := hdual v' (hPQ v)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcontract v) hJ
  have hall (v : x.H.E) : ‖⟪v, Q (G.op u)⟫_ℂ‖ ≤ J * ‖v‖ :=
    (dense_collisionCore x).induction (fun v hv => htest v hv)
      (isClosed_le (by fun_prop) (by fun_prop)) v
  have hG : ‖Q (G.op u)‖ ≤ J := by
    have hb := hall (Q (G.op u))
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), pow_two] at hb
    by_cases hz : ‖Q (G.op u)‖ = 0
    · simpa only [hz] using hJ
    · exact le_of_mul_le_mul_right hb (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  obtain ⟨v₁, hv₁, he₁⟩ := htail hh hsmall N u hu hN
  let u' := LowerClock.gateCore B u
  obtain ⟨v₂, hv₂, he₂⟩ := htail hh hsmall N u'
    (rareReturn_gate_preservesEnergy B hu) (LowerClock.gate_finiteCount x B hN)
  have h₁ : ‖Q (LowerClock.totalAction g T B u)‖ ≤ M * h ^ k * ‖(u : x.H.E)‖ :=
    (hnorm hv₁).trans he₁
  have h₂ : ‖Q (LowerClock.gate x B (LowerClock.totalAction g T B u'))‖ ≤
      M * h ^ k * ‖(u : x.H.E)‖ := by
    refine (hnorm (LowerClock.gate_finiteCount x B hv₂)).trans ?_
    rw [← map_sub]
    exact (lowerClock_gate_contract B _).trans
      (he₂.trans (mul_le_mul_of_nonneg_left (lowerClock_gate_contract B _) (by positivity)))
  change ‖y - P y‖ ≤ _
  rw [hres]
  change ‖Q (LowerClock.totalAction g T B u +
    (G.op u - LowerClock.gate x B (LowerClock.totalAction g T B u')))‖ ≤ _
  rw [map_add, map_sub]
  calc
    _ ≤ ‖Q (LowerClock.totalAction g T B u)‖ +
        (‖Q (G.op u)‖ + ‖Q (LowerClock.gate x B (LowerClock.totalAction g T B u'))‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ M * h ^ k * ‖(u : x.H.E)‖ + (J + M * h ^ k * ‖(u : x.H.E)‖) :=
      add_le_add h₁ (add_le_add hG h₂)
    _ = _ := by dsimp only [J]; ring

end QG.Scalar.Scattering
