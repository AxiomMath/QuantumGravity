import QG.Scalar.Scattering.Radial.SoftPoleImage
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandWindows
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandLimit
import QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable

/-! Fixed-band bounds and limits before the radial transforms. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.ActiveBands

open private measurable_lowerClock_weightedMark from QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable
open private total_snoc_zero from QG.Scalar.Scattering.SoftLimits.Packets.SoftBandLimit

/-- The residue of an individual marked angular band in the zero-mark chart. -/
def softFixedBandResidue (c : Constants) (d : Data) (o : Bool) (n : ℕ) : KernelRS 2 3 :=
  fun p k i j => if softOriginal i j = o then
    (d.angular n (markDistance o p (Fin.snoc (firstTwo k) 0) 2) : ℂ) *
      softResidueBlock c p k i j else 0

theorem softFixedBandResidue_measurable (c : Constants) (d : Data) (o : Bool) (n : ℕ)
    (i : Spins 2) (j : Spins 3) :
    Measurable (fun z : Shell 2 × Shell 3 => softFixedBandResidue c d o n z.1 z.2 i j) := by
  by_cases h : softOriginal i j = o
  · simp only [softFixedBandResidue, h, ↓reduceIte]
    have hd : Measurable (fun z : Shell 2 × Shell 3 => markDistance o z.1 z.2 2) := by
      cases o
      · exact measurable_lowerClock_hardDistance 2
      · exact measurable_lowerClock_originalDistance 2
    have hq : Measurable (fun z : Shell 2 × Shell 3 =>
        (Fin.snoc (firstTwo z.2) (0 : Space3) : Shell 3)) := by
      exact (measurable_shell_snoc 2).comp
        ((softFirstTwo_measurable.comp measurable_snd).prodMk
          (measurable_const (a := (0 : Space3))))
    exact (Complex.continuous_ofReal.measurable.comp
      ((d.smooth n 0).continuous.measurable.comp (hd.comp (measurable_fst.prodMk hq)))).mul
        (softResidueBlock_measurable c i j)
  · simp only [softFixedBandResidue, h, ↓reduceIte]
    exact measurable_const

private theorem fixedBand_window (A : CollisionData) (c : Constants)
    {V : Set (Shell 2)} (hV : IsCompact V) (hfuture : ∀ y ∈ V, total y ∈ futureCone)
    {r R : ℝ} (hr : 0 < r) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ k : Shell 3, firstTwo k ∈ V → ‖k 2‖ ∈ Icc r R →
      ∀ p : Shell 2, total p = total (softRecoilShell a k) →
      ∀ (o : Bool) (w : ℝ → ℝ) i j,
        softScaledBlock (weightedMark A c o w) a p k i j =
          if softOriginal i j = o then
            (w (markDistance o (a • p) (a • softRecoilShell a k) 2) : ℂ) *
              softScaledBlock (prescribedBlock A c true 2 3) a p k i j else 0 := by
  filter_upwards [self_mem_nhdsWithin, softBandWindows A c hV hfuture hr R] with a ha hw
  intro k hk hrad p hp o w i j
  have ha' : 0 < a := ha
  have ht : total (a • p) = total ![a • k 0, a • k 1, a ^ 6 • k 2] := by
    rw [← softRecoilShell_scale, total_smul _ ha'.le, total_smul _ ha'.le, hp]
  have h := (hw k hk hrad (a • p) ht).2 o w i j
  rw [← softRecoilShell_scale] at h
  unfold softScaledBlock
  rw [h]
  split_ifs <;> simp [mul_left_comm]

private theorem fixedBand_recoil {ι : Type*} {l : Filter ι} {a : ι → ℝ} {k : ι → Shell 3}
    {y : Shell 3} (ha : Tendsto a l (𝓝 0)) (hk : Tendsto k l (𝓝 y)) :
    Tendsto (fun b => softRecoilShell (a b) (k b)) l (𝓝 (Fin.snoc (firstTwo y) 0)) := by
  have hlast : Tendsto (fun b => a b ^ 5 • k b 2) l (𝓝 0) := by
    simpa using (ha.pow 5).smul (softShift_coords hk).2
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [softRecoilShell, Fin.snoc_last] using hlast
  · simpa only [softRecoilShell, Fin.snoc_castSucc] using
      (tendsto_pi_nhds.mp (softShift_coords hk).1 i)

private theorem fixedBand_closedRight {f : ℝ → Prop} (h₀ : f 0)
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), f a) : ∀ᶠ a in 𝓝[≥] (0 : ℝ), f a := by
  rw [← nhdsGT_sup_nhdsWithin_singleton, nhdsWithin_singleton, eventually_sup]
  exact ⟨h, by simpa using h₀⟩

/-- Pointwise convergence of a fixed band in the moving angular chart. -/
theorem softFixedBand_limit {A : CollisionData} {c : Constants}
    (hA : A.Rs ≤ 1/2) (d : Data) (o : Bool) (n : ℕ)
    {k : Shell 3} (hP : total (firstTwo k) ∈ futureCone) (hl : k 2 ≠ 0) {θ : Angle}
    (hg : ∀ i, let t := signedLegs (boostedRestPair (total (firstTwo k)) θ) (firstTwo k) i
      t.1 - ⟪t.2, unitDirection (k 2)⟫_ℝ ≠ 0)
    (i : Spins 2) (j : Spins 3) :
    Tendsto (fun a => softScaledBlock (weightedMark A c o (d.angular n)) a
      (softPolePair a k θ) k i j) (𝓝[>] 0)
      (𝓝 (softFixedBandResidue c d o n (softPolePair 0 k θ) k i j)) := by
  let p := softPolePair 0 k θ
  let y := firstTwo k
  let x := markDistance o p (Fin.snoc y 0) 2
  have htotal : total p = total y := by
    simp only [p, softPolePair_zero, total_boostedRestPair _ hP, y]
  have hF : total p ∈ futureCone := htotal ▸ hP
  have ht : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_id
  have hpair : Tendsto (fun a => softPolePair a k θ) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa only [p, softPolePair_zero, id_eq] using softPolePair_limit ht tendsto_const_nhds hP θ
  have hDist : Tendsto (fun a => markDistance o (a • softPolePair a k θ)
      (a • softRecoilShell a k) 2) (𝓝[>] (0 : ℝ)) (𝓝 x) :=
    softBandDistance_limit htotal hF o hpair (softRecoilShell_limit ht tendsto_const_nhds)
      (Eventually.of_forall fun a => softPolePair_total hP a θ) self_mem_nhdsWithin
  have hr : 0 < ‖k 2‖ := norm_pos_iff.mpr hl
  have hw := fixedBand_window A c (V := {y}) isCompact_singleton
    (fun z hz => (mem_singleton_iff.mp hz).symm ▸ hP) (R := ‖k 2‖) hr
  have hWin : (fun a =>
      softScaledBlock (weightedMark A c o (d.angular n)) a (softPolePair a k θ) k i j) =ᶠ[𝓝[>] (0 : ℝ)]
        fun a => if softOriginal i j = o then
          (d.angular n (markDistance o (a • softPolePair a k θ) (a • softRecoilShell a k) 2) : ℂ) *
            softScaledBlock (prescribedBlock A c true 2 3) a (softPolePair a k θ) k i j else 0 := by
    filter_upwards [hw] with a ha
    exact ha k (by simp [y]) ⟨le_rfl, le_rfl⟩ _ (softPolePair_total hP a θ) o (d.angular n) i j
  apply Tendsto.congr' hWin.symm
  by_cases hs : softOriginal i j = o
  · simp only [hs, ↓reduceIte, softFixedBandResidue]
    by_cases hx : 0 < x
    · have hHard := softBandDistance_hard htotal hF o hx
      have hWeight := ((Complex.continuous_ofReal.comp (d.smooth n 0).continuous).continuousAt
        (x := x)).tendsto.comp hDist
      exact hWeight.mul (softPoleImage_limit hA hHard (by simp [y]) hP hl (by simp [p]) hg i j)
    · obtain ⟨L, H, hL, _, hsupport⟩ := d.support
      have hδ : 0 < L * dyad n := mul_pos hL (pow_pos (by norm_num) n)
      have hzero (s : ℝ) (hs' : s < L * dyad n) : d.angular n s = 0 := by
        by_contra hne
        exact (not_lt_of_ge (hsupport n s hne).1) hs'
      have hzx : d.angular n x = 0 := hzero x ((le_of_not_gt hx).trans_lt hδ)
      change Tendsto _ _ (𝓝 ((d.angular n x : ℂ) * softResidueBlock c p k i j))
      rw [hzx, Complex.ofReal_zero, zero_mul]
      apply tendsto_const_nhds.congr'
      filter_upwards [hDist.eventually_lt_const ((le_of_not_gt hx).trans_lt hδ)] with a ha
      simp only [hzero _ ha, Complex.ofReal_zero, zero_mul]
  · simp only [hs, ↓reduceIte, softFixedBandResidue]
    exact tendsto_const_nhds

/-- A fixed band is uniformly bounded on the compact angular supports,
including its limiting residue. -/
theorem softFixedBand_bound (A : CollisionData) (c : Constants) (hA : A.Rs ≤ 1/2)
    (d : Data) (o : Bool) (n : ℕ) {P V : Set (Shell 2)} (hP : IsCompact P)
    (hV : IsCompact V) (hfuture : ∀ y ∈ V, total y ∈ futureCone)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    let Q := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∃ C ≥ (0 : ℝ), SoftAngularBound P Q C 0 (softFixedBandResidue c d o n) ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), SoftAngularBound P Q C a
        (softScaledBlock (weightedMark A c o (d.angular n)) a) := by
  intro Q
  have hQ : IsCompact Q := (softBand_data (R := R) (softHard_empty hV hfuture) hr).1
  let B := weightedMark A c o (d.angular n)
  let D := softFixedBandResidue c d o n
  let E (a : ℝ) : KernelRS 2 3 := if a = 0 then D else softScaledBlock B a
  let G (a : ℝ) : KernelRS 2 3 := if a = 0 then softResidueBlock c
    else softScaledBlock (prescribedBlock A c true 2 3) a
  let scale (a : ℝ) : ℝ := if a = 0 then 1 else a
  let W (a : ℝ) (p : Shell 2) (k : Shell 3) :=
    d.angular n (markDistance o (scale a • p) (scale a • softRecoilShell a k) 2)
  let Good (C a : ℝ) := ∀ k ∈ Q, ∀ θ : Angle, softPolePair a k θ ∈ P →
    ∀ i j, ‖E a (softPolePair a k θ) k i j‖ ≤ C
  have hW : ∀ᶠ a in 𝓝[≥] (0 : ℝ), ∀ k ∈ Q, ∀ θ i j,
      E a (softPolePair a k θ) k i j =
        if softOriginal i j = o then (W a (softPolePair a k θ) k : ℂ) *
          G a (softPolePair a k θ) k i j else 0 := by
    apply fixedBand_closedRight
    · intro k _ θ i j
      simp [E, G, W, D, scale, softFixedBandResidue, softRecoilShell]
    · filter_upwards [fixedBand_window A c hV hfuture (R := R) hr, self_mem_nhdsWithin]
        with a hw ha k hk θ i j
      have ha' : 0 < a := ha
      simpa only [E, G, W, scale, ite_eq_right ha'.ne', B] using
        hw k hk.1 hk.2 (softPolePair a k θ) (softPolePair_total (hfuture _ hk.1) a θ) o (d.angular n) i j
  have hUniform : ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[≥] (0 : ℝ), Good C a := by
    by_contra hfail
    have hseq (m : ℕ) : ∃ (a : ℝ) (k : Shell 3) (θ : Angle) (i : Spins 2) (j : Spins 3),
        0 ≤ a ∧ a < 1 / ((m : ℝ) + 1) ∧ k ∈ Q ∧ softPolePair a k θ ∈ P ∧
          (m : ℝ) < ‖E a (softPolePair a k θ) k i j‖ := by
      have hbad : ∃ᶠ a in 𝓝[≥] (0 : ℝ), ¬Good (m : ℝ) a :=
        not_eventually.mp fun h => hfail ⟨m, Nat.cast_nonneg m, h⟩
      have hsmall : ∀ᶠ a in 𝓝[≥] (0 : ℝ), a < 1 / ((m : ℝ) + 1) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
      have hnonneg : ∀ᶠ a in 𝓝[≥] (0 : ℝ), 0 ≤ a := self_mem_nhdsWithin
      obtain ⟨a, hbad', ha, hsmall'⟩ := (hbad.and_eventually (hnonneg.and hsmall)).exists
      dsimp only [Good] at hbad'
      push Not at hbad'
      obtain ⟨k, hk, θ, hθ, i, j, hLarge⟩ := hbad'
      exact ⟨a, k, θ, i, j, ha, hsmall', hk, hθ, hLarge⟩
    choose a k θ i j ha hsmall hk hp hLarge using hseq
    have ha0 : Tendsto a atTop (𝓝 0) :=
      squeeze_zero ha (fun m => (hsmall m).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have haRight : Tendsto a atTop (𝓝[≥] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha0, Eventually.of_forall ha⟩
    let p (m : ℕ) := softPolePair (a m) (k m) (θ m)
    obtain ⟨z, hz, τ, hτ, ht⟩ := (hP.prod hQ).tendsto_subseq
      (x := fun m => (p m, k m)) (fun m => ⟨hp m, hk m⟩)
    change Tendsto (fun m => (p (τ m), k (τ m))) atTop (𝓝 (z.1, z.2)) at ht
    have hpt : Tendsto (fun m => p (τ m)) atTop (𝓝 z.1) := ht.fst_nhds
    have hkt : Tendsto (fun m => k (τ m)) atTop (𝓝 z.2) := ht.snd_nhds
    have haτ : Tendsto (fun m => a (τ m)) atTop (𝓝 0) := ha0.comp hτ.tendsto_atTop
    have haRτ : Tendsto (fun m => a (τ m)) atTop (𝓝[≥] (0 : ℝ)) :=
      haRight.comp hτ.tendsto_atTop
    have hqt := fixedBand_recoil haτ hkt
    have hcon (m : ℕ) : total (p (τ m)) = total (softRecoilShell (a (τ m)) (k (τ m))) :=
      softPolePair_total (hfuture _ (hk (τ m)).1) _ _
    have htc (l : ℕ) : Continuous (total (n := l)) := by unfold total nullVec; fun_prop
    have htot : total z.1 = total (firstTwo z.2) := by
      calc
        total z.1 = total (Fin.snoc (firstTwo z.2) (0 : Space3)) :=
          tendsto_nhds_unique_of_forall ((htc 2).continuousAt.tendsto.comp hpt)
            ((htc 3).continuousAt.tendsto.comp hqt) hcon
        _ = _ := total_snoc_zero _
    have hfz : total z.1 ∈ futureCone := htot ▸ hfuture _ hz.2.1
    have hspos (m : ℕ) : 0 < scale (a (τ m)) := by
      by_cases h : a (τ m) = 0
      · simp [scale, h]
      · simpa only [scale, ite_eq_right h] using lt_of_le_of_ne (ha (τ m)) (Ne.symm h)
    let δ₀ := markDistance o z.1 (Fin.snoc (firstTwo z.2) 0) 2
    have hd := softBandDistance_limit htot hfz o hpt hqt (Eventually.of_forall hcon)
      (Eventually.of_forall hspos)
    have hWt : Tendsto (fun m => W (a (τ m)) (p (τ m)) (k (τ m))) atTop (𝓝 (d.angular n δ₀)) :=
      (d.smooth n 0).continuous.continuousAt.tendsto.comp hd
    have hWne : ∀ᶠ m in atTop, W (a (τ m)) (p (τ m)) (k (τ m)) ≠ 0 := by
      filter_upwards [haRτ.eventually hW] with m hm
      intro he
      have hw₀ : W (a (τ m)) (p (τ m)) (k (τ m)) = 0 := he
      have heq : E (a (τ m)) (p (τ m)) (k (τ m)) (i (τ m)) (j (τ m)) =
          if softOriginal (i (τ m)) (j (τ m)) = o then
            (W (a (τ m)) (p (τ m)) (k (τ m)) : ℂ) *
              G (a (τ m)) (p (τ m)) (k (τ m)) (i (τ m)) (j (τ m)) else 0 :=
        hm (k (τ m)) (hk (τ m)) (θ (τ m)) (i (τ m)) (j (τ m))
      have hL := hLarge (τ m)
      change (τ m : ℝ) < ‖E (a (τ m)) (p (τ m)) (k (τ m)) (i (τ m)) (j (τ m))‖ at hL
      rw [heq, hw₀, Complex.ofReal_zero, zero_mul, ite_self, norm_zero] at hL
      exact (not_lt_of_ge (Nat.cast_nonneg _)) hL
    obtain ⟨L, H, hL, _, hsupport⟩ := d.support
    have hlow : L * dyad n ≤ δ₀ := ge_of_tendsto hd (hWne.mono fun m hm => (hsupport n _ hm).1)
    have hHard : Hard {z.1} {firstTwo z.2} :=
      softBandDistance_hard htot hfz o ((mul_pos hL (pow_pos (by norm_num) n)).trans_le hlow)
    obtain ⟨δ, hδ, P', V', hHard', hp', hv', _⟩ := softHardMargins hHard
    obtain ⟨C, _, hC₀, hCa⟩ := softPoleImage_bound A c hA hHard' hr hR
    have hG : ∀ᶠ a in 𝓝[≥] (0 : ℝ),
        SoftAngularBound P' {k : Shell 3 | firstTwo k ∈ V' ∧ ‖k 2‖ ∈ Icc r R} C a (G a) := by
      apply fixedBand_closedRight
      · simpa only [G, ↓reduceIte] using hC₀
      · filter_upwards [hCa, self_mem_nhdsWithin] with a ha ha₀
        have ha' : 0 < a := ha₀
        simpa only [G, ite_eq_right ha'.ne'] using ha
    have hpNear : ∀ᶠ m in atTop, p (τ m) ∈ P' :=
      (Metric.tendsto_nhds.mp hpt δ hδ).mono fun m hm =>
        hp' z.1 (mem_singleton _) _ hm.le
    have hkNear : ∀ᶠ m in atTop, firstTwo (k (τ m)) ∈ V' :=
      (Metric.tendsto_nhds.mp (softShift_coords hkt).1 δ hδ).mono fun m hm =>
        hv' (firstTwo z.2) (mem_singleton _) _ hm.le
    let M := ‖d.angular n δ₀‖ + 1
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hWb := hWt.norm.eventually_le_const (lt_add_one ‖d.angular n δ₀‖)
    obtain ⟨N, hN⟩ := exists_nat_ge (M * C)
    have hLate := hτ.tendsto_atTop.eventually (eventually_ge_atTop N)
    obtain ⟨m, hw, hg, hp'', hk'', hwBound, hLate'⟩ :=
      ((haRτ.eventually hW).and ((haRτ.eventually hG).and
        (hpNear.and (hkNear.and (hWb.and hLate))))).exists
    have hBound : ‖E (a (τ m)) (p (τ m)) (k (τ m)) (i (τ m)) (j (τ m))‖ ≤ M * C := by
      have hGF := hg.2 (k (τ m)) ⟨hk'', (hk (τ m)).2⟩ (θ (τ m)) hp'' (i (τ m)) (j (τ m))
      rw [show p (τ m) = softPolePair (a (τ m)) (k (τ m)) (θ (τ m)) from rfl,
        hw (k (τ m)) (hk (τ m)) (θ (τ m)) (i (τ m)) (j (τ m))]
      split_ifs
      · rw [norm_mul, Complex.norm_real]
        exact mul_le_mul hwBound hGF (norm_nonneg _) hM
      · rw [norm_zero]
        exact mul_nonneg hM (le_trans (norm_nonneg _) hGF)
    exact (not_lt_of_ge (hBound.trans (hN.trans (Nat.cast_le.mpr hLate')))) (hLarge (τ m))
  obtain ⟨C,hC,hGood⟩ := hUniform
  rw [← nhdsGT_sup_nhdsWithin_singleton, nhdsWithin_singleton, eventually_sup] at hGood
  refine ⟨C,hC,⟨softFixedBandResidue_measurable c d o n, ?_⟩,?_⟩
  · have h₀ : Good C 0 := by simpa using hGood.2
    simpa only [Good, E, ↓reduceIte, D] using h₀
  · filter_upwards [hGood.1, self_mem_nhdsWithin] with a ha hpos
    have hpos' : 0 < a := hpos
    exact ⟨softScaledBlock_measurable (measurable_lowerClock_weightedMark d A c o n) a,
      by simpa only [Good, E, ite_eq_right hpos'.ne', B] using ha⟩

end QG.Scalar.Scattering
