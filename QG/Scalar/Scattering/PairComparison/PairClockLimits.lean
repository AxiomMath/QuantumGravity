import QG.Scalar.Scattering.PairComparison.PairClockSeries
import QG.Scalar.Scattering.PairComparison.PairClockBare
import QG.Scalar.Scattering.Products.FieldClockBand
import QG.Scalar.Scattering.Collision.Generators.FieldOrdinary

/-! The odd bands have the original pair generator as their common bare
limit. The same next-count cut suffices at every date of a split family. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open Canonical.LowerClock (gate cut gate_finiteCount gate_boundedEnergy cut_eq_gate_of_finiteCount)
open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private lowerClock_cut_count from QG.Scalar.Scattering.LowerClock.LowerClockBandCompression
open private lowerClock_free_finiteCount from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

variable {c : Constants} {x : Realized c}

theorem pairClock_field (p : Packets x) (A : CollisionData) (d : ActiveBands.Data)
    (ϑ : Cutoff) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ (G : PairClockBands p A ϑ d B) (out : Bool),
      FieldAction out (fieldFamilies x) (fieldFamilies x) G.op := by
  obtain ⟨E,hE,h⟩ := fieldForm_band p A d hA hS hrows ϑ
  refine ⟨E,hE,fun B hB G out => ?_⟩
  refine fieldFamilies_hasSum G.hasSum fun b u hu => ?_
  obtain ⟨N,hn⟩ := fieldFamilies_count hu
  have he := (h B hB (2*b+1) (N+1) out).action (G.cut_entry b (N+1)) u hu
  rwa [show (fun t => (cut x B (N+1) * G.R b * cut x B (N+1)) (u t)) =
    (fun t => G.R b (u t)) from funext fun t => G.through b N (u t) (hn t)] at he

variable {p : Packets x} {A : CollisionData} {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

/-- The two signs refer to the physical signed time limits, on the
same gated column of the realized generator. -/
def PairClockBands.HasFreeEnds (G : PairClockBands p A ϑ d B) : Prop :=
  ∀ out (u : collisionCoreSubmodule x) y, Graph x.K.operator (gate x B u) y →
    Tendsto (fun t => delayFreeConjugate x G.op t u) (times out)
      (𝓝 ((if out then -Complex.I/2 else Complex.I/2) • gate x B y))

set_option maxHeartbeats 750000 in
theorem pairClock_free (p : Packets x) (A : CollisionData) (d : ActiveBands.Data)
    (ϑ : Cutoff) (h0 : A.adjust = 0) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) (g : GeneratorLaw p A false) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ G : PairClockBands p A ϑ d B, G.HasFreeEnds := by
  obtain ⟨E, hE, hBand⟩ := lowerClock_cutBand_free_operators p A d hA hS hrows ϑ
  obtain ⟨F, hF, hSum⟩ := pairClock_bareEntries_hasSum p A d h0 hA hS hrows
  refine ⟨min E F, lt_min hE hF, fun B hB G out u y hy => ?_⟩
  obtain ⟨n, _, _, hn⟩ := u.property
  let N := n+1
  let P := cut x B N
  choose X Y hX hY hlim using fun b : ℕ =>
    hBand B ⟨hB.1, hB.2.trans (min_le_left _ _)⟩ (2*b+1) N
  have he (b : ℕ) : X b = P * G.R b * P :=
    ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v =>
      (hX b w v).trans (G.cut_entry b N w v).symm
  have h (b : ℕ) (o : Bool) :
      Tendsto (fun t => delayFreeConjugate x (G.R b) t u) (times o)
        (𝓝 ((if o then -Complex.I/2 else Complex.I/2) • Y b u)) := by
    refine (hlim b o u).congr fun t => ?_
    rw [delayFreeConjugate_apply, delayFreeConjugate_apply, he,
      G.through b n _ (lowerClock_free_finiteCount t hn)]
  have hb (b : ℕ) : ‖Y b u‖ ≤ ‖G.R b‖ * (2 * ‖(u : x.H.E)‖) := by
    have ht := h b true
    change Tendsto _ atTop (𝓝 ((-Complex.I/2) • Y b u)) at ht
    have hbound (t : ℝ) :
        ‖delayFreeConjugate x (G.R b) t u‖ ≤ ‖G.R b‖ * ‖(u : x.H.E)‖ := by
      rw [delayFreeConjugate_apply, free_norm, ← free_norm t (u : x.H.E)]
      exact (G.R b).le_opNorm _
    have hw := le_of_tendsto' ht.norm hbound
    rw [norm_smul, show ‖(-Complex.I/2 : ℂ)‖ = 1/2 by norm_num [norm_div]] at hw
    linarith
  have hs : Summable (fun b => Y b u) := Summable.of_norm
    ((G.summable.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _) hb)
  have hid : ∑' b, Y b u = gate x B y := by
    apply ext_inner_left ℂ
    intro v
    have hm := (innerSL ℂ v).hasSum hs.hasSum
    change HasSum (fun b => ⟪v,Y b u⟫_ℂ) ⟪v,∑' b, Y b u⟫_ℂ at hm
    simp_rw [hY] at hm
    rw [hm.unique (hSum B ⟨hB.1,hB.2.trans (min_le_right _ _)⟩ N u v),
      cut_eq_gate_of_finiteCount x B (finiteCount_mono (Nat.le_succ n) hn)]
    have hg := gate_finiteCount x B hn
    have hcount := signed_graph_finiteCount_succ g (gate_boundedEnergy x B u) hg hy
    rw [← cut_eq_gate_of_finiteCount x B hcount, ← (cut x B N).adjoint_inner_left,
      lowerClock_cut_adjoint]
    exact (g.2.1 N B _ _ _ (gate_boundedEnergy x B u) (LowerClock.cut_boundedEnergy x B N v)
      (finiteCount_mono (Nat.le_succ n) hg) (lowerClock_cut_count B N v) hy).symm
  let a : ℂ := if out then -Complex.I/2 else Complex.I/2
  have ht := lowerClock_bandOperator_sum_free_tendsto G.R G.op G.summable G.hasSum u
    (fun b => a • Y b u) (fun b => h b out)
  rwa [(hs.hasSum.const_smul a).tsum_eq, hid] at ht

end QG.Scalar.Scattering
