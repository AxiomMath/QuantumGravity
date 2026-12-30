import QG.Scalar.Scattering.LowerClock.LowerClockLiftLinearity
import QG.Scalar.Scattering.LowerClock.LowerClockSpliceEntry
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic

/-! The canonical finite-band entries agree on overlapping occupation cutoffs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open Canonical.LowerClock (gate cut cut_eq_gate_of_finiteCount gate_finiteCount)

variable {c : Constants} {x : Realized c}

private theorem lowerClock_band_lift_zero_right (p : Packets x) (A : CollisionData)
    (ϑ : Cutoff) (d : ActiveBands.Data) (j : ℕ) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (n : ℕ) (u v : x.H.E)
    (h0 : x.F.wave (s+n) v =ᵐ[volume] 0)
    (hsec : RadialForms.Sections x
      (RadialForms.active p ϑ (some (ActiveBands.width d j)) (ActiveBands.block d A c j s r))
      (RadialForms.activeDomain p ϑ (some (ActiveBands.width d j)) (ActiveBands.block d A c j s r)) n v u) :
    RadialForms.lifted x
      (RadialForms.active p ϑ (some (ActiveBands.width d j)) (ActiveBands.block d A c j r s)) n u v = 0 := by
  have hsym := ((p.coarea s r hs hr).1).mono fun z hz i l =>
    lowerClock_block_symmetric d A c j s r z.1 z.2 i l hz.2.2
  rw [lowerClock_activeLift_swapped p hs hr ϑ _ _ _ hsym,
    lowerClock_lifted_zero_left p hs hr ϑ (w := some (ActiveBands.width d j)) (ActiveBands.width_bounds d j) _ n v u h0 hsec,
    map_zero, neg_zero]

theorem lowerClock_gatedBand_stable (p : Packets x) (A : CollisionData)
    (ϑ : Cutoff) (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) {B : ℝ} (hB : B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹))
    (j : ℕ) {N L : ℕ} (hNL : N ≤ L) {u v : x.H.E}
    (hu : finiteCount x N u) (hv : finiteCount x N v) :
    LowerClock.band p A ϑ d j N (gate x B u) (gate x B v) =
      LowerClock.band p A ϑ d j L (gate x B u) (gate x B v) := by
  let U := gate x B u
  let V := gate x B v
  have huL := finiteCount_mono hNL hu
  have hvL := finiteCount_mono hNL hv
  have hsec := lowerClock_allBandDomain p d A hA hS hrows ϑ hB j L u v
  have hsec' := lowerClock_allBandDomain p d A hA hS hrows ϑ hB j L v u
  rw [cut_eq_gate_of_finiteCount x B huL, cut_eq_gate_of_finiteCount x B hvL] at hsec
  rw [cut_eq_gate_of_finiteCount x B huL, cut_eq_gate_of_finiteCount x B hvL] at hsec'
  let f (a b : ℕ) := ∑ n ∈ Finset.range (min a b-1),
    RadialForms.lifted x (RadialForms.active p ϑ (some (ActiveBands.width d j))
      (ActiveBands.block d A c j (a-n) (b-n))) n U V
  have hsub : Finset.Icc 2 N ⊆ Finset.Icc 2 L :=
    fun _ h => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2.trans hNL⟩
  change (∑ a ∈ Finset.Icc 2 N, ∑ b ∈ Finset.Icc 2 N, f a b) =
    ∑ a ∈ Finset.Icc 2 L, ∑ b ∈ Finset.Icc 2 L, f a b
  calc
    _ = ∑ a ∈ Finset.Icc 2 N, ∑ b ∈ Finset.Icc 2 L, f a b := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_subset hsub fun b hb hbN => ?_
      refine Finset.sum_eq_zero fun n hn => ?_
      have hb' : N < b := lt_of_not_ge fun h => hbN (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1, h⟩)
      have hn' := Finset.mem_range.mp hn
      have hs0 : x.F.wave ((b-n)+n) V =ᵐ[volume] 0 :=
        (finiteCount_iff N V).mp (gate_finiteCount x B hv) _ (by omega)
      exact lowerClock_band_lift_zero_right p A ϑ d j (by omega) (by omega) n U V hs0
        (hsec' b hb a (hsub ha) n (by rwa [min_comm]))
    _ = _ := by
      refine Finset.sum_subset hsub fun a ha haN => Finset.sum_eq_zero fun b hb => ?_
      refine Finset.sum_eq_zero fun n hn => ?_
      have ha' : N < a := lt_of_not_ge fun h => haN (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, h⟩)
      have hn' := Finset.mem_range.mp hn
      have hr0 : x.F.wave ((a-n)+n) U =ᵐ[volume] 0 :=
        (finiteCount_iff N U).mp (gate_finiteCount x B hu) _ (by omega)
      exact lowerClock_lifted_zero_left p (by omega) (by omega) ϑ (w := some (ActiveBands.width d j)) (ActiveBands.width_bounds d j)
        _ n U V hr0 (hsec a ha b hb n hn)

theorem lowerClock_cutBand_add_left (p : Packets x) (A : CollisionData)
    (ϑ : Cutoff) (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) {B : ℝ} (hB : B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹))
    (j N : ℕ) (u v q : x.H.E) :
    LowerClock.band p A ϑ d j N (cut x B N (u+v)) (cut x B N q) =
      LowerClock.band p A ϑ d j N (cut x B N u) (cut x B N q) +
      LowerClock.band p A ϑ d j N (cut x B N v) (cut x B N q) := by
  have hu := lowerClock_allBandDomain p d A hA hS hrows ϑ hB j N u q
  have hv := lowerClock_allBandDomain p d A hA hS hrows ϑ hB j N v q
  rw [map_add]
  unfold LowerClock.band
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.mp hn
  exact lowerClock_lifted_add_left p (by omega) (by omega) ϑ (w := some (ActiveBands.width d j)) (ActiveBands.width_bounds d j)
    _ n _ _ _ (hu a ha b hb n hn) (hv a ha b hb n hn)

theorem lowerClock_cutBand_smul_left (p : Packets x) (A : CollisionData)
    (ϑ : Cutoff) (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) {B : ℝ} (hB : B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹))
    (j N : ℕ) (a : ℂ) (u q : x.H.E) :
    LowerClock.band p A ϑ d j N (cut x B N (a • u)) (cut x B N q) =
      a * LowerClock.band p A ϑ d j N (cut x B N u) (cut x B N q) := by
  have hu := lowerClock_allBandDomain p d A hA hS hrows ϑ hB j N u q
  rw [map_smul]
  unfold LowerClock.band
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.mp hn
  exact lowerClock_lifted_smul_left p (by omega) (by omega) ϑ (w := some (ActiveBands.width d j)) (ActiveBands.width_bounds d j)
    _ n _ _ _ (hu a ha b hb n hn)

end QG.Scalar.Scattering
