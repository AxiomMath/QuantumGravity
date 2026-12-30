import QG.Scalar.Scattering.Radial.SoftRadialTail
import QG.Scalar.Scattering.Trees.Vertices.FourScalarHardBound
import QG.Scalar.Scattering.PairComparison.PairBandSupport

/-! Compact hard pair supports give a finite angular range even after one
radial step on each side of the quartic contraction. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel hiding block
open Canonical.ActiveBands

open private softRadial_widths from QG.Scalar.Scattering.Radial.SoftRadialTail

/-- The quartic contraction vanishes on the ordinary band, the positive
even bands, and a common tail of the positive odd bands. The cutoff is
independent of the positive dilation. -/
theorem softQuartic_tail {c : Constants} {x : Realized c} {U V : Set (Shell 2)}
    (p : Packets x) (A : CollisionData) (d : Canonical.ActiveBands.Data) (h : Hard U V) :
    ∃ N : ℕ, ∀ a > (0 : ℝ), ∀ n, n = 0 ∨ N ≤ n ∨ Even n →
      ∀ {u v : Sector 2}, (∀ k ∉ U, ∀ i, u k i = 0) → (∀ k ∉ V, ∀ j, v k j = 0) →
      ∀ {u' v' : Sector 2}, SoftRadialFrom (width d n) (rescalePacket a u) u' →
        SoftRadialFrom (width d n) (rescalePacket a v) v' →
        contraction (block d A c n 2 2) u' v' =ᵐ[p.measure 2 2] fun _ => 0 := by
  obtain ⟨w, hw, _, P, W, hPW, hP, hW⟩ := softRadial_hard h (r := 1) one_pos 1
  have hRight (t : ℝ) (ht : |t| ≤ w) (y : Shell 2) (hy : y ∈ V) :
      softRadialPair t y ∈ W := by
    let k : Shell 3 := Fin.snoc y (axis 0)
    have hPair : firstTwo k = y := by
      funext i
      fin_cases i <;> rfl
    have hLast : k 2 = axis 0 := Fin.snoc_last _ _
    have hMark : ‖k 2‖ ∈ Icc (1 : ℝ) 1 := by rw [hLast]; simp [axis]
    simpa only [firstTwo_softRadialImage_zero, hPair] using
      hW 0 ⟨le_rfl, zero_le_one⟩ t ht k (hPair.symm ▸ hy) hMark
  obtain ⟨_, _, e, _, _, he, _, hControl⟩ := scalar_hard_controls c hPW
  have hGap {a : ℝ} (ha : 0 < a) {q k : Shell 2} (hq : q ∈ P) (hk : k ∈ W)
      (hTotal : total q = total k) (i j : Spins 2) :
      4 * e ≤ pairDistance (a • q) (a • k) i j := by
    have hCtl := hControl q hq k hk (by rw [signedLegs_sum_eq, hTotal, sub_self])
    have hFuture : total q ∈ futureCone := hCtl.1
    have hDist : pairDistance q k i j = pairDistance q k (fun _ => sc) (fun _ => sc) := by
      obtain ⟨b, hb⟩ := pair_has_restAngle q hFuture
      obtain ⟨b', hb'⟩ := pair_has_restAngle k (hTotal ▸ hFuture)
      have hk' : k = boostedRestPair (total q) b' :=
        hb'.trans (congrArg (fun T => boostedRestPair T b') hTotal.symm)
      have hq' : q = boostedRestPair (total q) b := hb
      conv_lhs => rw [hq', hk', pairDistance_boostedRestPair _ hFuture]
      conv_rhs => rw [hq', hk', pairDistance_boostedRestPair _ hFuture]
    unfold pairDistance
    rw [pairCos_hard_dilate hFuture hTotal.symm i j ha]
    change 4 * e ≤ pairDistance q k i j
    rw [hDist]
    let r := (1 - pairCos q k (fun _ => sc) (fun _ => sc)) / 2
    calc
      4 * e ≤ 4 * (r * (1 - r)) := mul_le_mul_of_nonneg_left hCtl.2.2.2 (by norm_num)
      _ = pairDistance q k (fun _ => sc) (fun _ => sc) := by unfold r pairDistance; ring
  obtain ⟨_, L, _, _, hSupp⟩ := d.support
  have hDyad : Tendsto dyad atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLDyad : Tendsto (fun j => L * dyad j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hDyad.const_mul L
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hLDyad.eventually_lt_const (show 0 < 4 * e by positivity))
  obtain ⟨l, hl⟩ := softRadial_widths d hw
  refine ⟨max (2 * (m + 1)) l + 1, ?_⟩
  intro a ha n hn u v hu hv u' v' hu' hv'
  cases n with
  | zero =>
    refine Eventually.of_forall fun z => ?_
    change contraction (block d A c 0 2 2) u' v' z = 0
    simp [block, ordinary, contraction]
  | succ n =>
    by_cases hParity : n % 2 = 0
    · have hLarge : max (2 * (m + 1)) l + 1 ≤ n + 1 := by
        rcases hn with hZero | hLarge | hEven
        · omega
        · exact hLarge
        · obtain ⟨b, hb⟩ := hEven
          omega
      have hN : max (2 * (m + 1)) l ≤ n := by omega
      have hIdx : 2 * (m + 1) ≤ n := (le_max_left _ _).trans hN
      have hWidth := hl n ((le_max_right _ _).trans hN)
      filter_upwards [(p.coarea 2 2 le_rfl le_rfl).1] with z hz
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      by_cases hi : u' z.1 i = 0
      · rw [hi, mul_zero]
      by_cases hj : v' z.2 j = 0
      · rw [hj, map_zero, zero_mul, zero_mul]
      obtain ⟨q, hq, s, hs, hs'⟩ := hu'.pair ha hu hz.1 hi
      obtain ⟨k, hk, t, ht, ht'⟩ := hv'.pair ha hv hz.2.1 hj
      have hTotal : total (softRadialPair s q) = total (softRadialPair t k) := by
        have heq := hz.2.2
        simp only [hs', ht', total_smul a ha.le] at heq
        exact (smul_right_injective Four ha.ne') heq
      have hLower : 4 * e ≤ pairDistance z.1 z.2 i j := by
        rw [hs', ht']
        exact hGap ha (hP s (hs.trans hWidth) q hq) (hRight t (ht.trans hWidth) k hk) hTotal i j
      have hAngular : d.angular (n / 2) (pairDistance z.1 z.2 i j) = 0 := by
        by_contra hne
        have hUpper := ((hSupp (n / 2) _ hne).2.resolve_left (by omega))
        exact (not_lt_of_ge (hLower.trans hUpper)) (hm (n / 2) (by omega))
      have hZero : block d A c (n + 1) 2 2 z.1 z.2 i j = 0 := by
        rw [block, ite_eq_left hParity]
        change (d.angular (n / 2) (pairDistance z.1 z.2 i j) : ℂ) * _ = 0
        rw [hAngular, Complex.ofReal_zero, zero_mul]
      rw [hZero, mul_zero, zero_mul]
    · refine Eventually.of_forall fun z => ?_
      change contraction (block d A c (n + 1) 2 2) u' v' z = 0
      simp [block, hParity, otherLaw, contraction]

end QG.Scalar.Scattering
