import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceBracket
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian
import QG.Scalar.Scattering.Products.OrderedPacketLinear
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandTriangle
import QG.Scalar.Scattering.SoftLimits.Packets.SoftIncidentCompact

/-! Compactness of fixed-mark complementary formation profiles. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private softBand_sub softBand_triangle from QG.Scalar.Scattering.SoftLimits.Packets.SoftBandTriangle
open private softIncident_trace_tendsto softIncident_limitTrace
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftIncidentCompact
open private softSliceBracket_profile_apply softSliceBracket_factor from QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceBracket

private theorem softSlice_cauchy_subseq {c : Constants} {x : Realized c}
    (p : Packets x) {U V : Set (Shell 2)} (h : Hard U V)
    {F : Set (Sector 2)} (hF : SmoothPackets c F U)
    {u : ℕ → Sector 2} (hu : ∀ n, u n ∈ F) {a t : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝[>] 0)) {w : ℝ}
    (ht : Tendsto (fun n => a n ^ 6 * t n) atTop (𝓝 w))
    (k : Shell 1) (j : Spins 1) (hk : k 0 ≠ 0) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ CauchySeq (fun n =>
      p.inject 2 (softSlice (softShiftProfile c (a (s n)) (t (s n)) (symmetrize (u (s n)))) k j)) := by
  obtain ⟨s, hs, g, hg, _, hUniform⟩ := fastCubic_compact h.1 hF u hu
  let P := permutedShellSet U
  let f (n : ℕ) := softSlice (softShiftProfile c (a (s n)) (t (s n)) (symmetrize (u (s n)))) k j
  let b : ℂ := ((-c.vertex / (2 * ‖k 0‖) : ℝ) : ℂ)
  let v : Sector 2 := fun q i =>
    b * softIncident_limitTrace c w q (k 0) (j 0) * symmetrize g q i
  have hSymmLim (q : Shell 2) (i : Spins 2) :
      Tendsto (fun n => symmetrize (u (s n)) q i) atTop (𝓝 (symmetrize g q i)) := by
    unfold symmetrize
    refine (tendsto_finsetSum _ fun σ _ => ?_).div_const _
    exact fastCubic_compact_moving hg hUniform
      (tendsto_const_nhds (x := q ∘ σ)) (i ∘ σ)
  have hScale : Tendsto (a ∘ s) atTop (𝓝[>] 0) := ha.comp hs.tendsto_atTop
  have hDate : Tendsto (fun n => (a ∘ s) n ^ 6 * (t ∘ s) n) atTop (𝓝 w) :=
    ht.comp hs.tendsto_atTop
  have hPoint (q : Shell 2) (i : Spins 2) :
      Tendsto (fun n => f n q i) atTop (𝓝 (v q i)) := by
    have hTrace := softIncident_trace_tendsto c hScale hDate q (k 0) (j 0)
    simpa only [f, v, softSliceBracket_profile_apply, softSliceBracket_factor, Function.comp_apply, b]
      using (hTrace.const_mul b).mul (hSymmLim q i)
  obtain ⟨M, hM, hInput⟩ := softAngularInput_smooth h.1 hF
  have hJoin : Measurable (fun q : Shell 2 => Fin.append q k) :=
    (fin_append_volume_preserving (V := Space3) 2 1).measurable.comp
      (measurable_prodMk_right (y := k))
  have hMeas (n : ℕ) (i : Spins 2) : Measurable (fun q => f n q i) :=
    ((softShift_measurable c 0 0 (a (s n)) (t (s n))
      (hInput _ (hu (s n))).1 (Fin.append i j)).2).comp hJoin
  have hLimitMeas (i : Spins 2) : Measurable (fun q => v q i) :=
    measurable_of_tendsto_metrizable (fun n => hMeas n i)
      (tendsto_pi_nhds.mpr fun q => hPoint q i)
  have hHard := hard_permutedShellSet h
  have hP : IsCompact P := hHard.1
  obtain ⟨δ, hδ, hLegs, _, _⟩ := hHard.2.2
  have hFloor (q : Shell 2) (hq : q ∈ P) (i : Fin 2) : δ ≤ ‖q i‖ := (hLegs q hq).1 i
  have hTotal : Continuous (fun q : Shell 2 => (total q).1) := by
    unfold total nullVec
    fun_prop
  obtain ⟨E, hE⟩ := hP.bddAbove_image hTotal.continuousOn
  let B := ‖b‖ * (8 * max E 0)
  let C := B * M
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (le_max_right _ _))
  have hC : 0 ≤ C := mul_nonneg hB hM
  have hPrice (n : ℕ) (q : Shell 2) (hq : q ∈ P) (i : Spins 2) : ‖f n q i‖ ≤ C := by
    have hEnergy : (total q).1 ≤ max E 0 :=
      (hE (mem_image_of_mem _ hq)).trans (le_max_left _ _)
    have hTrace (d : Option ℝ) : ‖softTrace c (a (s n)) d q (k 0) (j 0)‖ ≤ 4 * max E 0 :=
      (norm_softTrace_le c (a (s n)) d q hk (j 0)).trans
        (mul_le_mul_of_nonneg_left hEnergy (by norm_num))
    have hDifference := (norm_sub_le _ _).trans (add_le_add (hTrace none) (hTrace (some (t (s n)))))
    have hFactor : ‖softSliceBracket_factor c (a (s n)) (t (s n)) k j q‖ ≤ B := by
      unfold softSliceBracket_factor B b
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    unfold f
    rw [softSliceBracket_profile_apply, norm_mul]
    exact mul_le_mul hFactor ((hInput _ (hu (s n))).2.1 q i) (norm_nonneg _) hB
  have hCut (n : ℕ) : P.indicator (f n) = f n := by
    funext q i
    by_cases hq : q ∈ P
    · rw [indicator_of_mem hq]
    · rw [indicator_of_notMem hq]
      unfold f
      rw [softSliceBracket_profile_apply,
        (hInput _ (hu (s n))).2.2 q hq i, mul_zero, Pi.zero_apply]
  let e (n : ℕ) := f n - v
  have hErrorMeas (n : ℕ) (i : Spins 2) : Measurable (fun q => e n q i) :=
    (hMeas n i).sub (hLimitMeas i)
  have hErrorPrice (n : ℕ) (q : Shell 2) (hq : q ∈ P) (i : Spins 2) : ‖e n q i‖ ≤ C + C :=
    (norm_sub_le _ _).trans (add_le_add (hPrice n q hq i)
      (le_of_tendsto (hPoint q i).norm (.of_forall fun m => hPrice m q hq i)))
  obtain ⟨hMem, hNorm⟩ := softBand_norm c hP hδ hFloor (w := e)
    (.of_forall hErrorMeas) (add_nonneg hC hC) (.of_forall hErrorPrice)
  have hNear : Tendsto (fun n => normSector (cartesian c (P.indicator (e n)))) atTop (𝓝 0) :=
    hNorm (ae_of_all _ fun q i => by
      simpa only [e, Pi.sub_apply, sub_self] using
        (hPoint q i).sub (tendsto_const_nhds (x := v q i)))
  have hOrd (n : ℕ) : Ordered (cartesian c (f n)) :=
    ordered_cartesian_supported c hP
      (fun q hq i => norm_pos_iff.mp (hδ.trans_le (hFloor q hq i)))
      (softSlice_profile h.1 hF (hu (s n)) (a (s n)) (t (s n)) k j hk).1
  have hZeroMem (i : Spins 2) : MemLp (fun q => (0 : Sector 2) q i) 2 volume := MemLp.zero
  have hZero : normSector (0 : Sector 2) = 0 := by simp [normSector, sectorInner]
  refine ⟨s, hs, Metric.cauchySeq_iff.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hMem.and (hNear.eventually_lt_const (half_pos hε)))
  refine ⟨N, fun m hm n hn => ?_⟩
  have hOrdSub : Ordered (cartesian c (f m - f n)) := by
    simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
      ordered_packet_linear c (hOrd n) (hOrd m) (-1)
  have hInject : p.inject 2 (f m - f n) = p.inject 2 (f m) - p.inject 2 (f n) := by
    simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
      ordered_inject_linear p (hOrd n) (hOrd m) (-1)
  have hCancel : e m - e n = f m - f n := sub_sub_sub_cancel_right _ _ _
  have hDiff : cartesian c (f m - f n) =
      cartesian c (P.indicator (e m)) - cartesian c (P.indicator (e n)) := by
    rw [← softBand_sub, hCancel, softBand_sub, hCut, hCut]
    funext q i
    simp only [cartesian, Pi.sub_apply, sub_div]
  change dist (p.inject 2 (f m)) (p.inject 2 (f n)) < ε
  rw [dist_eq_norm, ← hInject]
  refine (inject_norm_le_normSector p hOrdSub).trans_lt ?_
  rw [hDiff]
  have hTriangle := softBand_triangle (hN m hm).1 (hN n hn).1 hZeroMem
  rw [add_zero, hZero, add_zero] at hTriangle
  exact hTriangle.trans_lt (by linarith [(hN m hm).2, (hN n hn).2])

/-- The fixed nonzero spectator slices at a finite scaled date form a
totally bounded set in the injected physical Hilbert norm. -/
theorem softSlice_compact {c : Constants} {x : Realized c}
    (p : Packets x) {U V : Set (Shell 2)} (h : Hard U V)
    {F : Set (Sector 2)} (hF : SmoothPackets c F U)
    {u : ℕ → Sector 2} (hu : ∀ n, u n ∈ F) {a t : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝[>] 0)) {w : ℝ}
    (ht : Tendsto (fun n => a n ^ 6 * t n) atTop (𝓝 w))
    (k : Shell 1) (j : Spins 1) (hk : k 0 ≠ 0) :
    TotallyBounded (Set.range (fun n =>
      p.inject 2 (softSlice (softShiftProfile c (a n) (t n) (symmetrize (u n))) k j))) := by
  let f (n : ℕ) := p.inject 2 (softSlice (softShiftProfile c (a n) (t n) (symmetrize (u n))) k j)
  change TotallyBounded (Set.range f)
  intro W hW
  by_contra! hNo
  obtain ⟨v, hv, hSep⟩ : ∃ v : ℕ → x.H.E, (∀ n, v n ∈ Set.range f) ∧
      ∀ n m, m < n → v m ∉ UniformSpace.ball (v n) W := by
    simp only [not_subset, mem_iUnion₂, not_exists, exists_prop] at hNo
    simpa only [forall_and, forall_mem_image, not_and] using! seq_of_forall_finite_exists hNo
  choose r hr using hv
  have hDistinct (m n : ℕ) (hmn : m < n) : r m ≠ r n := by
    intro he
    have hvEq : v m = v n := (hr m).symm.trans ((congrArg f he).trans (hr n))
    exact hSep n m hmn (hvEq ▸ UniformSpace.mem_ball_self _ hW)
  have hAtTop : Tendsto r atTop atTop :=
    (show Function.Injective r from fun m n he => by
      rcases lt_trichotomy m n with hmn | hmn | hnm
      · exact False.elim (hDistinct m n hmn he)
      · exact hmn
      · exact False.elim (hDistinct n m hnm he.symm)).nat_tendsto_atTop
  obtain ⟨s, hs, hCauchy⟩ := softSlice_cauchy_subseq p h hF (u := u ∘ r) (fun n => hu (r n))
    (a := a ∘ r) (t := t ∘ r) (ha.comp hAtTop) (ht.comp hAtTop) k j hk
  have hEq : (fun n => f (r (s n))) = v ∘ s := funext fun n => hr (s n)
  change CauchySeq (fun n => f (r (s n))) at hCauchy
  rw [hEq] at hCauchy
  obtain ⟨N, hN⟩ := hCauchy.mem_entourage hW
  exact hSep (s (N + 1)) (s N) (hs (Nat.lt_add_one N)) (hN (N + 1) N N.le_succ le_rfl)

end QG.Scalar.Scattering
