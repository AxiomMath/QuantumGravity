import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialBandRate
import QG.Scalar.Scattering.LowerClock.LowerClockBandCore

/-! The positive angular bands vanish across an occupation gap greater than one. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands LogMass

open private rareReturn_cut_preservesCount from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialBandRate
open private lowerClock_band_lift_zero_right from QG.Scalar.Scattering.LowerClock.LowerClockBandCore
open private lowerClock_originalHigh lowerClock_otherHigh from QG.Scalar.Scattering.LowerClock.LowerClockBandDomain
open private lowerClock_zeroLift from QG.Scalar.Scattering.LowerClock.LowerClockGatedSum

/-- The finite lower cut preserves the absence of waves in low occupations. -/
theorem late_high_wave {c : Constants} {x : Realized c} {B : ℝ} {M N : ℕ}
    {v : x.H.E} (hv : x.F.number.P (Set.Iic (N : ℝ)) v = 0) (n : ℕ) (hn : n ≤ N) :
    x.F.wave n (LowerClock.cut x B M v) =ᵐ[volume] 0 := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hzero : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa only [zero_smul, S] using S.wave_smul n 0 (0 : x.H.E)
  have hcount : x.F.wave n (0 : x.H.E) =ᵐ[volume] x.F.wave n v := by
    change ∀ᵐ k ∂volume, x.F.wave n (0 : x.H.E) k = x.F.wave n v k
    simpa only [hv, Set.mem_Iic, Nat.cast_le, ite_eq_left hn] using
      x.F.count (Set.Iic (N : ℝ)) measurableSet_Iic n v
  filter_upwards [LowerClock.cut_wave x B M n v, hcount.symm.trans hzero] with k hk hk₀
  simpa only [hk₀, Pi.zero_apply, ite_self] using hk

/-- A positive band changes the active arity by at most one. -/
theorem late_high_band {c : Constants} {x : Realized c}
    (p : Packets x) (d : ActiveBands.Data) (A : CollisionData) (ϑ : LogMass.Cutoff)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {B : ℝ} (hB : B ∈ Set.Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹))
    {N L : ℕ} (hL : N+1 ≤ L) (M : ℕ) {u v : x.H.E}
    (hu : finiteCount x N u) (hv : x.F.number.P (Set.Iic (L : ℝ)) v = 0)
    (j : ℕ) (hj : j ≠ 0) :
    LowerClock.band p A ϑ d j M (LowerClock.cut x B M u) (LowerClock.cut x B M v) = 0 := by
  let U := LowerClock.cut x B M u
  let V := LowerClock.cut x B M v
  have hU := (finiteCount_iff N U).mp (rareReturn_cut_preservesCount B M hu)
  have huv := lowerClock_allBandDomain p d A hA hS hrows ϑ hB j M u v
  have hvu := lowerClock_allBandDomain p d A hA hS hrows ϑ hB j M v u
  unfold LowerClock.band
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
    Finset.sum_eq_zero fun n hn => ?_
  have hn' := Finset.mem_range.mp hn
  have hr : 2 ≤ a-n := by omega
  have hs : 2 ≤ b-n := by omega
  by_cases haN : N < a
  · have hz : x.F.wave (a-n+n) U =ᵐ[volume] 0 := by
      rw [show a-n+n = a by omega]
      exact hU a haN
    exact lowerClock_lifted_zero_left p hr hs ϑ (w := some (width d j)) (width_bounds d j)
      (block d A c j (a-n) (b-n)) n U V hz (huv a ha b hb n hn)
  by_cases hbL : b ≤ L
  · have hz : x.F.wave (b-n+n) V =ᵐ[volume] 0 :=
      late_high_wave hv _ (by omega)
    exact lowerClock_band_lift_zero_right p A ϑ d j hr hs n U V hz
      (hvu b hb a ha n (by simpa only [min_comm b a] using hn))
  have hhigh : 4 ≤ b-n := by omega
  apply lowerClock_zeroLift p ϑ
  rcases j with _ | j
  · exact (hj rfl).elim
  · rcases Nat.mod_two_eq_zero_or_one j with heven | hodd
    · obtain ⟨k, rfl⟩ : ∃ k, j = 2*k := ⟨j / 2, by omega⟩
      rw [block_original]
      exact lowerClock_originalHigh A c _ hr hs (Or.inr hhigh)
    · obtain ⟨k, rfl⟩ : ∃ k, j = 2*k+1 := ⟨j / 2, by omega⟩
      rw [block_other]
      exact lowerClock_otherHigh A c _ hr hs (Or.inr hhigh)

end QG.Scalar.Scattering
