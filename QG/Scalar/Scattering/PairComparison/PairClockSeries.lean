import QG.Scalar.Scattering.PairComparison.PairClockBand

/-! Restrict the represented angular series to the original scalar bands.
The other bands enter the majorant only. The one-step count bound makes
the finite occupation test exact. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open Canonical.LowerClock (gate cut)

variable {c : Constants} {x : Realized c}

structure PairClockBands (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (B : ℝ) where
  R : ℕ → Op x.H
  summable : Summable (fun b => ‖R b‖)
  energy : B ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹)
  entry : ∀ b N (u v : collisionCoreSubmodule x), finiteCount x N u → finiteCount x N v →
    ⟪(v : x.H.E), R b u⟫_ℂ =
      LowerClock.band p A ϑ d (2*b+1) N (cut x B N u) (cut x B N v)
  skew : ∀ b, (R b).adjoint = -R b
  gated : ∀ b, gate x B * R b * gate x B = R b
  through : ∀ b N u, finiteCount x N u →
    (cut x B (N+1) * R b * cut x B (N+1)) u = R b u

theorem exists_pairClockBands (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, Nonempty (PairClockBands p A ϑ d B) := by
  obtain ⟨E, hE, he⟩ := exists_lowerClockGatedOperator p A ϑ d hA hS hrows
  obtain ⟨F, hF, hf⟩ := lowerClock_bandOperators p A ϑ d hA hS hrows
  refine ⟨min E F, lt_min hE hF, fun B hB => ?_⟩
  obtain ⟨G⟩ := he B ⟨hB.1, hB.2.trans (min_le_left _ _)⟩
  obtain ⟨R, hR, _, h⟩ := hf B ⟨hB.1, hB.2.trans (min_le_right _ _)⟩ G
  let e (b : ℕ) := 2*b+1
  have hi : Function.Injective e := by
    intro b b' hb
    dsimp only [e] at hb
    omega
  have hb (b : ℕ) := pairClock_band p A ϑ d hA hS hrows G.energy b (R (e b)) (h (e b))
  exact ⟨⟨R ∘ e, hR.comp_injective hi, G.energy, fun b => h (e b), fun b => (hb b).1,
    fun b => (hb b).2.1, fun b => (hb b).2.2⟩⟩

namespace PairClockBands

variable {p : Packets x} {A : CollisionData} {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}
    (G : PairClockBands p A ϑ d B)

def op : Op x.H := ∑' b, G.R b

theorem hasSum : HasSum G.R G.op := G.summable.of_norm.hasSum

theorem op_skew : G.op.adjoint = -G.op := by
  exact G.hasSum.star.unique (G.hasSum.neg.congr_fun G.skew)

theorem op_gated : gate x B * G.op * gate x B = G.op := by
  let C := ContinuousLinearMap.mulLeftRight ℂ (Op x.H) (gate x B) (gate x B)
  exact (C.hasSum G.hasSum).unique (G.hasSum.congr_fun G.gated)

open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private lowerClock_cut_count lowerClock_cut_idempotent
  from QG.Scalar.Scattering.LowerClock.LowerClockBandCompression

theorem cut_entry (b N : ℕ) (u v : x.H.E) :
    ⟪v, (cut x B N * G.R b * cut x B N) u⟫_ℂ =
      LowerClock.band p A ϑ d (2*b+1) N (cut x B N u) (cut x B N v) := by
  let P := cut x B N
  have hP : P.adjoint = P := lowerClock_cut_adjoint B N
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← P.adjoint_inner_left, hP]
  let q (w : x.H.E) : collisionCoreSubmodule x :=
    ⟨P w, N, B, LowerClock.cut_boundedEnergy x B N w, lowerClock_cut_count B N w⟩
  have h := G.entry b N (q u) (q v) (lowerClock_cut_count B N u) (lowerClock_cut_count B N v)
  change ⟪P v, G.R b (P u)⟫_ℂ =
    LowerClock.band p A ϑ d (2*b+1) N (P (P u)) (P (P v)) at h
  rwa [lowerClock_cut_idempotent, lowerClock_cut_idempotent] at h

end PairClockBands

end QG.Scalar.Scattering
