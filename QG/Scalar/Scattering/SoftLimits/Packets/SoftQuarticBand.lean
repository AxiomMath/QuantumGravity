import QG.Scalar.Scattering.Collision.Generators.FullHardLeading
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalPairInvariantAngle
import QG.Scalar.Scattering.LowerClock.LowerClockBandSections
import QG.Scalar.Scattering.PairComparison.PairBandSupport
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandLimit
import QG.Scalar.Scattering.Trees.Vertices.TreeScale

/-! Uniform limits of fixed quartic angular bands on matched compact timelike supports. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.ActiveBands

open private total_snoc_zero direction_snoc_zero originalCos_last_eq
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftBandLimit

/-- The angular cutoff times the half-tree coefficient on two-body momenta. -/
def softQuarticBand (d : Data) (c : Constants) (k : ℕ) : KernelRS 2 2 :=
  fun p q i j => (d.angular k (pairDistance p q i j) : ℂ) * (treeEntry c p q i j / 2)

theorem softQuarticBand_measurable (d : Data) (c : Constants) (k : ℕ) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => softQuarticBand d c k z.1 z.2 i j) := by
  have hd : Measurable (fun z : Shell 2 × Shell 2 => pairDistance z.1 z.2 i j) :=
    measurable_const.sub ((measurable_pairCos i j).pow_const 2)
  exact (Complex.continuous_ofReal.measurable.comp
    ((d.smooth k 0).continuous.measurable.comp hd)).mul ((measurable_treeEntry c i j).div_const _)

private theorem pairDistance_eq_scalar {p q : Shell 2} (hp : total p ∈ futureCone)
    (he : total p = total q) (i j : Spins 2) :
    pairDistance p q i j = pairDistance p q (fun _ => sc) (fun _ => sc) := by
  obtain ⟨u, hu⟩ := pair_has_restAngle p hp
  obtain ⟨v, hv⟩ := pair_has_restAngle q (he ▸ hp)
  have hv' : q = boostedRestPair (total p) v := by simpa only [← he] using hv
  rw [hu, hv']
  exact (pairDistance_boostedRestPair _ hp u v i j).trans
    (pairDistance_boostedRestPair _ hp u v _ _).symm

private theorem softQuartic_hard {p q : Shell 2} (hp : total p ∈ futureCone)
    (hq : total q ∈ futureCone) (he : total p = total q)
    (hd : 0 < pairDistance p q (fun _ => sc) (fun _ => sc)) : Hard {p} {q} := by
  apply softBandDistance_hard he hp true
  have hs : total p = total (Fin.snoc q (0 : Space3)) := by rw [total_snoc_zero, he]
  change 0 < 1 - originalCos p (Fin.snoc q (0 : Space3)) 2 ^ 2
  rw [originalCos_last_eq hs, direction_snoc_zero q hq, ← he]
  simpa only [pairDistance, pairCos, lead, ne_eq, not_true_eq_false, and_false, ite_false,
    commonDirection] using hd

private theorem softQuartic_rate :
    Tendsto (fun a : ℝ => a ^ 2 * (1 + |Real.log a|) ^ (2 : ℕ)) (𝓝[>] 0) (𝓝 0) := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h0 : Tendsto (fun a : ℝ => a ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using ha.pow 2
  have h1 : Tendsto (fun a : ℝ => a ^ 2 * |Real.log a|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using power_mul_log_limit 1
  have h2 : Tendsto (fun a : ℝ => a ^ 2 * |Real.log a| ^ (2 : ℕ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_two] using power_mul_log_limit 2
  have hs := (h0.add (h1.const_mul 2)).add h2
  simp only [mul_zero, add_zero] at hs
  refine hs.congr fun a => ?_
  ring

private theorem softQuartic_divided_error (d : Data) (A : CollisionData) (c : Constants)
    (k : ℕ) {a : ℝ} (ha : 0 < a) {p q : Shell 2} (hp : total p ∈ futureCone)
    (he : total p = total q) (i j : Spins 2) :
    ‖block d A c (2*k+1) 2 2 (a • p) (a • q) i j / ((a : ℂ)^2) -
      softQuarticBand d c k p q i j‖ =
    d.angular k (pairDistance p q i j) *
      (‖pairKernel A c true (a • p) (a • q) i j - treeEntry c (a • p) (a • q) i j / 2‖ / a^2) := by
  have hcos : pairCos (a • p) (a • q) i j = pairCos p q i j :=
    pairCos_momentumMap_smul identityBoost ha p q hp he i j
  have hd : pairDistance (a • p) (a • q) i j = pairDistance p q i j := by
    rw [pairDistance, pairDistance, hcos]
  have haC : (a : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')
  have htree : treeEntry c (a • p) (a • q) i j / 2 =
      (a : ℂ)^2 * (treeEntry c p q i j / 2) := by
    rw [treeEntry_dilate c a ha, Complex.real_smul, Complex.ofReal_pow, mul_div_assoc]
  rw [block_original]
  simp only [originalLaw, hd, softQuarticBand, mul_div_assoc, ← mul_sub,
    div_sub' haC, ← htree, norm_mul, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (d.nonneg _ _)]

/-- On matched compact timelike supports, each fixed odd quartic block
converges uniformly after division by the squared dilation. -/
theorem softQuartic_band (d : Data) (A : CollisionData) (c : Constants)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    (k : ℕ) {U V : Set (Shell 2)} (hU : IsCompact U) (hV : IsCompact V)
    (hUf : ∀ p ∈ U, total p ∈ futureCone) (hVf : ∀ q ∈ V, total q ∈ futureCone) :
    ∃ C ≥ (0 : ℝ),
      (∀ p ∈ U, ∀ q ∈ V, total p = total q → ∀ i j, ‖softQuarticBand d c k p q i j‖ ≤ C) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ (a : ℝ) in 𝓝[>] (0 : ℝ), ∀ p ∈ U, ∀ q ∈ V, total p = total q → ∀ i j,
        ‖block d A c (2*k+1) 2 2 (a • p) (a • q) i j / ((a : ℂ)^2) -
          softQuarticBand d c k p q i j‖ ≤ ε := by
  classical
  obtain ⟨l, L, hl, _, hsupp⟩ := d.support
  let δ := l * dyad k
  have hδ : 0 < δ := mul_pos hl (pow_pos (by norm_num) _)
  let D : Set (Shell 2 × Shell 2) := (U ×ˢ V) ∩ mismatch ⁻¹' {0}
  let dist (z : Shell 2 × Shell 2) := pairDistance z.1 z.2 (fun _ => sc) (fun _ => sc)
  let K : Set (Shell 2 × Shell 2) := D ∩ dist ⁻¹' Ici δ
  have hD : IsCompact D := (hU.prod hV).inter_right
    (isClosed_singleton.preimage continuous_mismatch)
  have hmatch (z : D) : total z.val.1 = total z.val.2 := sub_eq_zero.mp z.property.2
  have hd : ContinuousOn dist D := by
    let N (z : Shell 2 × Shell 2) := 4 * minkowski (nullVec (z.1 0)) (nullVec (z.2 0))
    let m (z : Shell 2 × Shell 2) := invariantMass (total z.1)
    have hN : Continuous N := by unfold N minkowski nullVec; fun_prop
    have hm : Continuous m := by unfold m invariantMass minkowski total nullVec; fun_prop
    have heq (z : Shell 2 × Shell 2) (hz : z ∈ D) : dist z = 1 - (1 + N z / m z ^ 2)^2 := by
      dsimp only [dist, N, m]
      rw [pairDistance, pairCos_eq_invariant_transfer _ _
        (hUf z.1 hz.1.1) (hmatch ⟨z, hz⟩)]
      rfl
    refine (show ContinuousOn (fun z => 1 - (1 + N z / m z ^ 2)^2) D from ?_).congr heq
    intro z hz
    have hm0 : m z ≠ 0 := (invariantMass_pos_of_future _ (hUf z.1 hz.1.1)).ne'
    exact (continuousAt_const.sub
      ((continuousAt_const.add (hN.continuousAt.div (hm.continuousAt.pow 2)
        (pow_ne_zero _ hm0))).pow 2)).continuousWithinAt
  have hK : IsCompact K := hD.of_isClosed_subset
    (hd.preimage_isClosed_of_isClosed hD.isClosed isClosed_Ici) inter_subset_left
  have hlocal (z : K) :
      ∃ r > (0 : ℝ), ∃ P Q : Set (Shell 2), Hard P Q ∧
        Metric.ball z.val.1 r ⊆ P ∧ Metric.ball z.val.2 r ⊆ Q := by
    have hp := hUf z.val.1 z.property.1.1.1
    have hq := hVf z.val.2 z.property.1.1.2
    have hpos : 0 < dist z.val := hδ.trans_le z.property.2
    obtain ⟨r, hr, P, Q, hPQ, hP, hQ, _⟩ := softHardMargins
      (softQuartic_hard hp hq (hmatch ⟨z.val, z.property.1⟩) hpos)
    exact ⟨r, hr, P, Q, hPQ,
      fun p hp => hP z.val.1 rfl p (Metric.mem_ball.mp hp).le,
      fun q hq => hQ z.val.2 rfl q (Metric.mem_ball.mp hq).le⟩
  choose r hr P Q hHard hP hQ using hlocal
  let O (z : K) : Set (Shell 2 × Shell 2) := Metric.ball z.val.1 (r z) ×ˢ Metric.ball z.val.2 (r z)
  have hcov : K ⊆ ⋃ z, O z := by
    intro z hz
    let w : K := ⟨z, hz⟩
    exact mem_iUnion.mpr ⟨w, Metric.mem_ball_self (hr w), Metric.mem_ball_self (hr w)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O (fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball) hcov
  have hcover {p q : Shell 2} (hp : p ∈ U) (hq : q ∈ V) (he : total p = total q)
      {i j : Spins 2} (hw : d.angular k (pairDistance p q i j) ≠ 0) :
      ∃ z ∈ s, p ∈ P z ∧ q ∈ Q z := by
    have hfloor := (hsupp k _ hw).1
    rw [pairDistance_eq_scalar (hUf p hp) he] at hfloor
    have hz : (p, q) ∈ K := ⟨⟨⟨hp, hq⟩, sub_eq_zero.mpr he⟩, hfloor⟩
    obtain ⟨z, hzS, hzO⟩ := mem_iUnion₂.mp (hs hz)
    exact ⟨z, hzS, hP z hzO.1, hQ z hzO.2⟩
  choose T hT htree using fun z => pairHard_tree_bound c (hHard z)
  refine ⟨∑ z ∈ s, T z, Finset.sum_nonneg (fun z _ => hT z), ?_, ?_⟩
  · intro p hp q hq he i j
    rw [softQuarticBand, norm_mul, Complex.norm_real, Real.norm_of_nonneg (d.nonneg _ _)]
    by_cases hw : d.angular k (pairDistance p q i j) = 0
    · rw [hw, zero_mul]
      exact Finset.sum_nonneg (fun z _ => hT z)
    obtain ⟨z, hzs, hp', hq'⟩ := hcover hp hq he hw
    have hz : ∑ b, signedLegs p q b = 0 := by rw [signedLegs_sum_eq, he, sub_self]
    exact (mul_le_of_le_one_left (norm_nonneg _) (lowerClock_angular_le_one d _ _)).trans
      ((htree z p hp' q hq' hz i j).trans (Finset.single_le_sum (fun z _ => hT z) hzs))
  · intro ε hε
    choose B hB hbound using fun z => full_pairKernel_hard A c hcharge (hHard z)
    have hsmall (z : K) : ∀ᶠ a in 𝓝[>] (0 : ℝ),
        B z * (a ^ 2 * (1 + |Real.log a|)^ (2 : ℕ)) ≤ ε := by
      have ht : Tendsto (fun a : ℝ => B z * (a ^ 2 * (1 + |Real.log a|)^ (2 : ℕ)))
          (𝓝[>] 0) (𝓝 0) := by simpa only [mul_zero] using softQuartic_rate.const_mul (B z)
      exact ht.eventually (Iic_mem_nhds hε)
    have hbound' := (eventually_all_finset s).mpr (fun z _ => hbound z)
    have hsmall' := (eventually_all_finset s).mpr (fun z _ => hsmall z)
    filter_upwards [self_mem_nhdsWithin, hbound', hsmall'] with a ha hB' hS' p hp q hq he i j
    have ha' : 0 < a := ha
    rw [softQuartic_divided_error d A c k ha' (hUf p hp) he i j]
    by_cases hw : d.angular k (pairDistance p q i j) = 0
    · rw [hw, zero_mul]
      exact hε.le
    obtain ⟨z, hzs, hp', hq'⟩ := hcover hp hq he hw
    have hz : ∑ b, signedLegs p q b = 0 := by rw [signedLegs_sum_eq, he, sub_self]
    calc
      _ ≤ ‖pairKernel A c true (a • p) (a • q) i j - treeEntry c (a • p) (a • q) i j / 2‖ / a^2 :=
        mul_le_of_le_one_left (by positivity) (lowerClock_angular_le_one d _ _)
      _ ≤ (B z * a^4 * (1 + |Real.log a|)^ (2 : ℕ)) / a^2 :=
        div_le_div_of_nonneg_right (hB' z hzs p hp' q hq' hz i j) (sq_nonneg a)
      _ = B z * (a ^ 2 * (1 + |Real.log a|)^ (2 : ℕ)) := by field_simp [ha'.ne']
      _ ≤ ε := hS' z hzs

end QG.Scalar.Scattering
