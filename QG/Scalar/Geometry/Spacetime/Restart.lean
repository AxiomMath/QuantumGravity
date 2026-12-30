import QG.Canonical.Evolution

/-! Signed time translation and return on the actual closed developments. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical

namespace QG.Scalar.Geometry

open ScalarModel QG.Canonical
variable {c : Constants} {C : Chart c}

private theorem amplitude_congr {y z : Amp} (h : y =ᵐ[volume] z) :
    Amplitude y ↔ Amplitude z := by
  refine and_congr (forall_congr' fun a => memLp_congr_ae (h.fun_comp (fun u => u a))) ?_
  refine Filter.eventually_congr ?_
  filter_upwards [h] with k hk
  rw [hk]

private theorem normAmp_congr {y z : Amp} (h : y =ᵐ[volume] z) :
    normAmp y = normAmp z := by
  have hp : pairAmp y y = pairAmp z z := by
    apply integral_congr_ae
    filter_upwards [h] with k hk
    rw [hk]
  simp only [normAmp, hp]

private theorem xWeight_congr {m : ℕ} {y z : Amp} (h : y =ᵐ[volume] z) :
    xWeight m y =ᵐ[volume] xWeight m z := by
  filter_upwards [h] with k hk
  simp only [xWeight, weightedAmp, hk]

private theorem smoothEnergy_congr {y z : Amp} (h : y =ᵐ[volume] z) :
    SmoothEnergy y ↔ SmoothEnergy z :=
  forall_congr' fun _ => amplitude_congr (xWeight_congr h)

private theorem xNorm_congr {m : ℕ} {y z : Amp} (h : y =ᵐ[volume] z) :
    xNorm m y = xNorm m z :=
  normAmp_congr (xWeight_congr h)

private theorem L2Limit_congr {α : Type} {l : Filter α} {f g : α → Amp} {u v : Amp}
    (hfg : ∀ᶠ a in l, f a =ᵐ[volume] g a) (huv : u =ᵐ[volume] v)
    (h : L2Limit l f u) : L2Limit l g v := by
  refine ⟨(amplitude_congr huv).mp h.1, ?_, ?_⟩
  · filter_upwards [hfg, h.2.1] with a ha ham
    exact (amplitude_congr ha).mp ham
  · apply h.2.2.congr'
    filter_upwards [hfg] with a ha
    apply normAmp_congr
    filter_upwards [ha, huv] with k hk hl
    simp only [Pi.sub_apply, hk, hl]

private theorem L2Limit_if {α : Type} {l : Filter α} {f g : α → Amp} {v : Amp}
    {p : α → Prop} [DecidablePred p] (hf : L2Limit l f v) (hg : L2Limit l g v) :
    L2Limit l (fun a => if p a then f a else g a) v := by
  refine ⟨hf.1, ?_, ?_⟩
  · filter_upwards [hf.2.1, hg.2.1] with a ha hb
    by_cases hp : p a <;> simp [hp, ha, hb]
  · have ht := Tendsto.if (p := p) (hf.2.2.mono_left inf_le_left) (hg.2.2.mono_left inf_le_left)
    apply ht.congr'
    exact Filter.Eventually.of_forall fun a => by by_cases hp : p a <;> simp [hp]

private def SolvesAt (r : ℝ) (grad : Amp → Amp) (f : ℝ → Amp) (t : ℝ) : Prop :=
  inBall r (f t) ∧ SmoothEnergy (f t) ∧
    ∀ m, L2Limit (𝓝[≠] (0 : ℝ)) (fun h => xWeight m (h⁻¹ • (f (t+h) - f t)))
      (xWeight m (vectorField (grad (f t))))

private theorem solvesAt_shift {r : ℝ} {grad : Amp → Amp} {f : ℝ → Amp} {a t : ℝ}
    (h : SolvesAt r grad f (a+t)) : SolvesAt r grad (fun u => f (a+u)) t := by
  simpa only [SolvesAt, add_assoc] using h

private theorem solvesAt_congr (e : Canonical.Evolution C) {f g : ℝ → Amp} {t : ℝ}
    (h : SolvesAt e.radius e.grad f t) (hzero : f t =ᵐ[volume] g t)
    (hnear : ∀ᶠ s in 𝓝[≠] (0 : ℝ), f (t+s) =ᵐ[volume] g (t+s)) :
    SolvesAt e.radius e.grad g t := by
  have hb := (RegularSlices.inBall_congr hzero).mp h.1
  refine ⟨hb, (smoothEnergy_congr hzero).mp h.2.1, fun m => ?_⟩
  apply L2Limit_congr _ _ (h.2.2 m)
  · filter_upwards [hnear] with s hs
    apply xWeight_congr
    filter_upwards [hzero, hs] with k hk hl
    simp only [Pi.smul_apply, Pi.sub_apply, hk, hl]
  · apply xWeight_congr
    filter_upwards [(e.strongAnalytic.descent h.1 hb hzero).2] with k hk
    funext i
    simp only [vectorField, hk]

private def splice (f g : ℝ → Amp) (a : ℝ) (t : ℝ) : Amp :=
  if t ≤ a then f t else g t

private theorem solvesAt_splice (e : Canonical.Evolution C) {f g : ℝ → Amp} {a t : ℝ}
    (hleft : t ≤ a → SolvesAt e.radius e.grad f t)
    (hright : a ≤ t → SolvesAt e.radius e.grad g t)
    (hcut : t = a → f t =ᵐ[volume] g t) :
    SolvesAt e.radius e.grad (splice f g a) t := by
  rcases lt_trichotomy t a with hlt | he | hgt
  · apply solvesAt_congr e (hleft hlt.le) (by simp [splice, hlt.le])
    have h : ∀ᶠ s in 𝓝 (0 : ℝ), s < a - t := gt_mem_nhds (by linarith)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
    have hs' : t+s ≤ a := by linarith
    simp [splice, hs']
  · subst t
    have hf := hleft le_rfl
    have hg := hright le_rfl
    have hfg := hcut rfl
    refine ⟨by simpa [splice] using hf.1, by simpa [splice] using hf.2.1, fun m => ?_⟩
    have hg' : L2Limit (𝓝[≠] (0 : ℝ))
        (fun s => xWeight m (s⁻¹ • (g (a+s) - f a)))
        (xWeight m (vectorField (e.grad (f a)))) := by
      apply L2Limit_congr _ _ (hg.2.2 m)
      · exact Eventually.of_forall fun s => xWeight_congr (by
          filter_upwards [hfg] with k hk
          simp only [Pi.smul_apply, Pi.sub_apply, hk])
      · apply xWeight_congr
        filter_upwards [(e.strongAnalytic.descent hf.1 hg.1 hfg).2] with k hk
        funext i
        simp only [vectorField, hk]
    have h := L2Limit_if (p := fun s : ℝ => a+s ≤ a) (hf.2.2 m) hg'
    have hcentre : splice f g a a = f a := by simp [splice]
    rw [hcentre]
    refine L2Limit_congr (Eventually.of_forall fun s => ?_) EventuallyEq.rfl h
    by_cases hs : a+s ≤ a <;> simp [splice, hs]
  · apply solvesAt_congr e (hright hgt.le) (by simp [splice, not_le.mpr hgt])
    have h : ∀ᶠ s in 𝓝 (0 : ℝ), a - t < s := lt_mem_nhds (by linarith)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
    have hs' : ¬ t+s ≤ a := by linarith
    simp [splice, hs']

/-- The actual time origin and the closed interval on which a trajectory can
be tested against any other solution on the full interval. -/
private structure Development (e : Canonical.Evolution C) (f : ℝ → Amp) (a T : ℝ) : Prop where
  equation : ∀ t ∈ Set.Icc (a-T) (a+T), SolvesAt e.radius e.grad f t
  unique : ∀ g : ℝ → Amp, (∀ t ∈ Set.Icc (a-T) (a+T), SolvesAt e.radius e.grad g t) →
    g a =ᵐ[volume] f a → ∀ t ∈ Set.Icc (a-T) (a+T), g t =ᵐ[volume] f t

private theorem flowDevelopment (e : Canonical.Evolution C) {y : Amp} {δ : ℝ}
    (hy : SmoothEnergy y) (hδ : δ ∈ Set.Ioc 0 e.small) (hsize : xNorm 6 y ≤ δ) (a : ℝ) :
    Development e (fun t => e.flow y (t-a)) a (e.time/δ) := by
  have he := e.evolution y δ hy hsize hδ
  constructor
  · intro t ht
    have hdate : t-a ∈ Set.Icc (-(e.time/δ)) (e.time/δ) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ha : -a + t = t-a := by ring
    have hlocal : SolvesAt e.radius e.grad (e.flow y) (-a+t) := by
      rw [ha]
      exact he.1.2 (t-a) hdate
    have hf : (fun t : ℝ => e.flow y (t-a)) = fun t => e.flow y (-a+t) := by
      funext u
      congr 1
      ring
    rw [hf]
    exact solvesAt_shift hlocal
  · intro g hg hstart t ht
    have hsol : solves e.radius e.grad y (fun s => g (a+s)) (e.time/δ) := by
      refine ⟨?_, fun s hs => ?_⟩
      · simpa only [add_zero, sub_self] using hstart.trans (by simpa only [sub_self] using he.1.1)
      · apply solvesAt_shift
        exact hg (a+s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdate : |t-a| ≤ e.time/δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [add_sub_cancel] using he.2.1 _ hsol (t-a) hdate

private theorem Development.right (e : Canonical.Evolution C) {f g : ℝ → Amp} {a T b : ℝ}
    (D : Development e f a T) (hab : a ≤ b) (hb : b ∈ Set.Icc (a-T) (a+T))
    (hg : ∀ t ∈ Set.Icc b (a+T), SolvesAt e.radius e.grad g t)
    (hmatch : g b =ᵐ[volume] f b) (t : ℝ) (ht : t ∈ Set.Icc b (a+T)) :
    g t =ᵐ[volume] f t := by
  have hsol : ∀ s ∈ Set.Icc (a-T) (a+T), SolvesAt e.radius e.grad (splice f g b) s := by
    intro s hs
    exact solvesAt_splice e (fun _ => D.equation s hs) (fun h => hg s ⟨h, hs.2⟩)
      (fun h => by simpa only [h] using hmatch.symm)
  have he := D.unique _ hsol (by simp [splice, hab]) t ⟨hb.1.trans ht.1, ht.2⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · exact hmatch
  · simpa [splice, not_le.mpr hlt] using he

private theorem Development.left (e : Canonical.Evolution C) {f g : ℝ → Amp} {a T b : ℝ}
    (D : Development e f a T) (hba : b ≤ a) (hb : b ∈ Set.Icc (a-T) (a+T))
    (hg : ∀ t ∈ Set.Icc (a-T) b, SolvesAt e.radius e.grad g t)
    (hmatch : g b =ᵐ[volume] f b) (t : ℝ) (ht : t ∈ Set.Icc (a-T) b) :
    g t =ᵐ[volume] f t := by
  have hsol : ∀ s ∈ Set.Icc (a-T) (a+T), SolvesAt e.radius e.grad (splice g f b) s := by
    intro s hs
    exact solvesAt_splice e (fun h => hg s ⟨hs.1, h⟩) (fun _ => D.equation s hs)
      (fun h => by simpa only [h] using hmatch)
  have hstart : splice g f b a =ᵐ[volume] f a := by
    rcases eq_or_lt_of_le hba with rfl | hlt
    · simpa [splice] using hmatch
    · simp [splice, not_le.mpr hlt]
  simpa [splice, ht.2] using D.unique _ hsol hstart t ⟨ht.1, ht.2.trans hb.2⟩

private theorem Development.overlap (e : Canonical.Evolution C) {f g : ℝ → Amp} {a T U : ℝ}
    (Df : Development e f 0 T) (Dg : Development e g a U)
    (Ds : Development e g a (min T U)) (ha : a ∈ Set.Icc (-T) T)
    (hmatch : g a =ᵐ[volume] f a) {t : ℝ} (hft : t ∈ Set.Icc (-T) T)
    (hgt : t ∈ Set.Icc (a-U) (a+U)) : g t =ᵐ[volume] f t := by
  have hT : 0 ≤ T := by linarith [ha.1, ha.2]
  have hU : 0 ≤ U := by linarith [hgt.1, hgt.2]
  by_cases hat : a ≤ t
  · by_cases hend : a+U ≤ T
    · exact (Dg.right e le_rfl ⟨by linarith, by linarith⟩ (fun s hs =>
        Df.equation s ⟨by linarith [ha.1, hs.1], by linarith [hs.2]⟩)
        hmatch.symm t ⟨hat, hgt.2⟩).symm
    · by_cases ha0 : 0 ≤ a
      · exact Df.right e ha0 ⟨by linarith [ha.1], by linarith [ha.2]⟩ (fun s hs =>
          Dg.equation s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          hmatch t ⟨hat, by linarith [hft.2]⟩
      · have hnear : ∀ s ∈ Set.Icc a 0, g s =ᵐ[volume] f s := by
          intro s hs
          have hmin : 0 ≤ min T U := le_min hT hU
          have hcut : a ∈ Set.Icc (a - min T U) (a + min T U) :=
            ⟨by linarith, by linarith⟩
          have hright : 0 ≤ a + min T U := by
            have hm : -a ≤ min T U := le_min (by linarith [ha.1]) (by linarith)
            linarith
          exact (Ds.right e le_rfl hcut (fun r hr =>
            Df.equation r ⟨by linarith [ha.1, hr.1],
              by linarith [hr.2, min_le_left T U]⟩)
            hmatch.symm s ⟨hs.1, hs.2.trans hright⟩).symm
        by_cases ht0 : t ≤ 0
        · exact hnear t ⟨hat, ht0⟩
        · exact Df.right e le_rfl ⟨by linarith, by linarith⟩ (fun s hs =>
            Dg.equation s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
            (hnear 0 ⟨by linarith, le_rfl⟩) t ⟨by linarith, by linarith [hft.2]⟩
  · by_cases hend : -T ≤ a-U
    · exact (Dg.left e le_rfl ⟨by linarith, by linarith⟩ (fun s hs =>
        Df.equation s ⟨by linarith [hs.1], by linarith [ha.2, hs.2]⟩)
        hmatch.symm t ⟨hgt.1, by linarith⟩).symm
    · by_cases ha0 : a ≤ 0
      · exact Df.left e ha0 ⟨by linarith [ha.1], by linarith [ha.2]⟩ (fun s hs =>
          Dg.equation s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          hmatch t ⟨by linarith [hft.1], by linarith⟩
      · have hnear : ∀ s ∈ Set.Icc 0 a, g s =ᵐ[volume] f s := by
          intro s hs
          have hmin : 0 ≤ min T U := le_min hT hU
          have hcut : a ∈ Set.Icc (a - min T U) (a + min T U) :=
            ⟨by linarith, by linarith⟩
          have hleft : a - min T U ≤ 0 := by
            have hm : a ≤ min T U := le_min ha.2 (by linarith)
            linarith
          exact (Ds.left e le_rfl hcut (fun r hr =>
            Df.equation r ⟨by linarith [hr.1, min_le_left T U],
              by linarith [ha.2, hr.2]⟩)
            hmatch.symm s ⟨hleft.trans hs.1, hs.2⟩).symm
        by_cases ht0 : 0 ≤ t
        · exact hnear t ⟨ht0, by linarith⟩
        · exact Df.left e le_rfl ⟨by linarith, by linarith⟩ (fun s hs =>
            Dg.equation s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
            (hnear 0 ⟨le_rfl, by linarith⟩) t ⟨by linarith [hft.1], by linarith⟩

/-- Restart from any representative of a slice in the first closed development.
At every date belonging to both qualified intervals, the two actual flows
agree almost everywhere in the Lebesgue energy coordinates. -/
theorem signedRestart (e : Canonical.Evolution C) {y z : Amp} {δ ε a s : ℝ}
    (hy : SmoothEnergy y) (hδ : δ ∈ Set.Ioc 0 e.small) (hsize : xNorm 6 y ≤ δ)
    (ha : |a| ≤ e.time/δ) (hz : z =ᵐ[volume] e.flow y a)
    (hε : ε ∈ Set.Ioc 0 e.small) (hsize' : xNorm 6 z ≤ ε)
    (hs : |s| ≤ e.time/ε) (has : |a+s| ≤ e.time/δ) :
    e.flow z s =ᵐ[volume] e.flow y (a+s) := by
  have hye := e.evolution y δ hy hsize hδ
  have hzsm := (smoothEnergy_congr hz).mpr (hye.1.2 a (abs_le.mp ha)).2.1
  have Df : Development e (e.flow y) 0 (e.time/δ) := by
    simpa only [sub_zero] using flowDevelopment e hy hδ hsize 0
  have Dg := flowDevelopment e hzsm hε hsize' a
  have hmax : max δ ε ∈ Set.Ioc 0 e.small :=
    ⟨hε.1.trans_le (le_max_right _ _), max_le hδ.2 hε.2⟩
  have hmin : e.time / max δ ε = min (e.time/δ) (e.time/ε) := by
    rcases le_total δ ε with h | h
    · rw [max_eq_right h, min_eq_right (div_le_div_of_nonneg_left e.positive.2.2.1.le hδ.1 h)]
    · rw [max_eq_left h, min_eq_left (div_le_div_of_nonneg_left e.positive.2.2.1.le hε.1 h)]
  have Ds := flowDevelopment e hzsm hmax (hsize'.trans (le_max_right _ _)) a
  rw [hmin] at Ds
  have hmatch : (fun t => e.flow z (t-a)) a =ᵐ[volume] e.flow y a := by
    simpa only [sub_self] using (e.evolution z ε hzsm hsize' hε).1.1.trans hz
  have hdate : a+s ∈ Set.Icc (a - e.time/ε) (a + e.time/ε) :=
    ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
  have he := Df.overlap e Dg Ds (abs_le.mp ha) hmatch (abs_le.mp has) hdate
  simpa only [add_sub_cancel_left] using he

/-- The reconstructed Cauchy data at corresponding dates agree, including the
auxiliary solution selected on the same stationary branch. -/
theorem signedRestartCauchyData (e : Canonical.Evolution C) {y z : Amp} {δ ε a s : ℝ}
    (hy : SmoothEnergy y) (hδ : δ ∈ Set.Ioc 0 e.small) (hsize : xNorm 6 y ≤ δ)
    (ha : |a| ≤ e.time/δ) (hz : z =ᵐ[volume] e.flow y a)
    (hε : ε ∈ Set.Ioc 0 e.small) (hsize' : xNorm 6 z ≤ ε)
    (hs : |s| ≤ e.time/ε) (has : |a+s| ≤ e.time/δ) :
    CommonDevelopment.cauchyData c (e.lift (e.flow z s)) (e.flow z s) =
      CommonDevelopment.cauchyData c (e.lift (e.flow y (a+s))) (e.flow y (a+s)) := by
  have hye := (e.evolution y δ hy hsize hδ).1
  have hzsm := (smoothEnergy_congr hz).mpr (hye.2 a (abs_le.mp ha)).2.1
  have hze := (e.evolution z ε hzsm hsize' hε).1
  have ⟨hby, hsy, _⟩ := hye.2 (a+s) (abs_le.mp has)
  have ⟨hbz, hsz, _⟩ := hze.2 s (abs_le.mp hs)
  have h := signedRestart e hy hδ hsize ha hz hε hsize' hs has
  exact RegularSlices.cauchyData_congr c h (e.liftDescends _ _ hbz hby hsz hsy h)

/-- The opposite signed wait returns to the starting a.e. class and its
complete Cauchy data when the reverse wait is qualified at the endpoint. -/
theorem signedRestartReturn (e : Canonical.Evolution C) {y z : Amp} {δ ε a : ℝ}
    (hy : SmoothEnergy y) (hδ : δ ∈ Set.Ioc 0 e.small) (hsize : xNorm 6 y ≤ δ)
    (ha : |a| ≤ e.time/δ) (hz : z =ᵐ[volume] e.flow y a)
    (hε : ε ∈ Set.Ioc 0 e.small) (hsize' : xNorm 6 z ≤ ε) (ha' : |a| ≤ e.time/ε) :
    e.flow z (-a) =ᵐ[volume] y ∧
      CommonDevelopment.cauchyData c (e.lift (e.flow z (-a))) (e.flow z (-a)) =
        CommonDevelopment.cauchyData c (e.lift y) y := by
  have hneg : |-a| ≤ e.time/ε := by simpa only [abs_neg] using ha'
  have hzero : |a + -a| ≤ e.time/δ := by
    simpa only [add_neg_cancel, abs_zero] using (div_pos e.positive.2.2.1 hδ.1).le
  have hae := signedRestart e hy hδ hsize ha hz hε hsize' hneg hzero
  have hd := signedRestartCauchyData e hy hδ hsize ha hz hε hsize' hneg hzero
  rw [add_neg_cancel] at hae hd
  exact ⟨hae.trans (e.evolution y δ hy hsize hδ).1.1,
    hd.trans (e.actualCauchyAtStart hy hsize hδ)⟩

/-- The evolution bound supplies a qualification for the inverse wait on the
smaller size and time window. This applies uniformly at every signed date in it. -/
theorem signedRestartReturn_of_bound (e : Canonical.Evolution C) {y : Amp} {δ a : ℝ}
    (hy : SmoothEnergy y) (hδ : δ ∈ Set.Ioc 0 e.small) (hsize : xNorm 6 y ≤ δ)
    (hsmall : e.bound * δ ≤ e.small) (ha : |a| ≤ e.time/(e.bound*δ)) :
    e.flow (e.flow y a) (-a) =ᵐ[volume] y ∧
      CommonDevelopment.cauchyData c (e.lift (e.flow (e.flow y a) (-a)))
        (e.flow (e.flow y a) (-a)) = CommonDevelopment.cauchyData c (e.lift y) y := by
  have hb : 1 ≤ e.bound := e.positive.2.2.2.1
  have hδε : δ ≤ e.bound*δ := by
    calc
      δ = 1 * δ := (one_mul _).symm
      _ ≤ e.bound*δ := mul_le_mul_of_nonneg_right hb hδ.1.le
  have hε : e.bound * δ ∈ Set.Ioc 0 e.small := ⟨hδ.1.trans_le hδε, hsmall⟩
  have ha' := ha.trans (div_le_div_of_nonneg_left e.positive.2.2.1.le hδ.1 hδε)
  exact signedRestartReturn e hy hδ hsize ha' EventuallyEq.rfl hε
    ((e.evolution y δ hy hsize hδ).2.2 a ha').1 ha

/-- A nonnegative stored margin implies the closed signed wait bound. -/
theorem validWaitBounds (e : Canonical.Evolution C) {d : History} {i : ℕ} {η : ℝ}
    (hd : Canonical.validStarts e d η) (hη : 0 ≤ η) (hi : i < d.length) :
    SmoothEnergy (Canonical.restart e d i) ∧
      ∃ δ ∈ Set.Ioc 0 e.small, xNorm 6 (Canonical.restart e d i) ≤ δ ∧
        |waitTime d i| ≤ e.time/δ := by
  obtain ⟨hsm, δ, hδ, hsize, hsmall, hwait⟩ := hd ⟨i, hi⟩
  refine ⟨hsm, δ, ⟨hδ, by linarith⟩, hsize, (le_div_iff₀ hδ).mpr ?_⟩
  change |d[i].2| * δ + η ≤ e.time at hwait
  have h : |d[i].2| * δ ≤ e.time := by linarith
  simpa [waitTime, hi] using h

private theorem prefixAt_eq (d : History) {i : ℕ} (hi : i < d.length) (s : ℝ) :
    prefixAt d i s = d.take i ++ [(d[i].1, s*d[i].2)] := by
  simp [prefixAt, List.take_one_drop_eq_of_lt_length hi]

/-- The folded history reaches exactly the stored segment at an affine date. -/
theorem followPrefixAt (e : Canonical.Evolution C) {d : History} {i : ℕ}
    (hi : i < d.length) (s : ℝ) :
    Canonical.follow e (prefixAt d i s) = Canonical.segment e d i (s * waitTime d i) := by
  simp [prefixAt_eq d hi, Canonical.follow, Canonical.segment, Canonical.restart, waitTime, hi]

/-- The closing face of the stored wait is the next prefix, including zero waits. -/
theorem followTakeSucc (e : Canonical.Evolution C) {d : History} {i : ℕ}
    (hi : i < d.length) :
    Canonical.follow e (d.take (i+1)) = Canonical.segment e d i (waitTime d i) := by
  have hprefix : prefixAt d i 1 = d.take (i+1) := by
    rw [prefixAt_eq d hi, List.take_succ_eq_append_getElem hi]
    simp only [one_mul, Prod.mk.eta]
  simpa only [hprefix, one_mul] using followPrefixAt e hi 1

/-- The actual observation date follows the same segment, even when the stored wait is zero. -/
theorem followAtDate (e : Canonical.Evolution C) {d : History} {i : ℕ} {t : ℝ}
    (hi : i < d.length) (ht : t ∈ Set.uIcc 0 (waitTime d i)) :
    Canonical.follow e (atDate d i t) = Canonical.segment e d i t := by
  rw [atDate, followPrefixAt e hi]
  rcases eq_or_ne (waitTime d i) 0 with hw | hw
  · have ht0 : t = 0 := by simpa [hw] using ht
    simp [hw, ht0]
  · rw [div_mul_cancel₀ _ hw]

/-- Every date in the closed oriented stored interval uses the same solved
fields, conserved charges and Hamiltonian velocities as its development. -/
theorem regularWaitSolved (e : Canonical.Evolution C) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length) :
    ∃ δ ∈ Set.Ioc 0 e.small, xNorm 6 (Canonical.restart e d i) ≤ δ ∧
      Set.uIcc 0 (waitTime d i) ⊆ Set.Icc (-(e.time/δ)) (e.time/δ) ∧
      solves e.radius e.grad (Canonical.restart e d i) (Canonical.segment e d i) (e.time/δ) ∧
      RegularSlices.Reconstructs c e.lift (Canonical.segment e d i) (e.time/δ) ∧
      ∀ t ∈ Set.uIcc 0 (waitTime d i),
        xNorm 6 (Canonical.segment e d i t) ≤ e.bound * δ ∧
        e.E (Canonical.segment e d i t) = e.E (Canonical.restart e d i) ∧
        flux (Canonical.segment e d i t) = flux (Canonical.restart e d i) ∧
        ∀ r, fieldEq c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (t,r) = 0 ∧
          RegularSlices.Velocities c e.lift (Canonical.segment e d i) t r := by
  obtain ⟨hsm, δ, hδ, hsize, hwait⟩ := validWaitBounds e hd le_rfl hi
  have hT : 0 ≤ e.time/δ := (div_pos e.positive.2.2.1 hδ.1).le
  have hsub : Set.uIcc 0 (waitTime d i) ⊆ Set.Icc (-(e.time/δ)) (e.time/δ) := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := abs_le.mp hwait
    change min 0 (waitTime d i) ≤ t ∧ t ≤ max 0 (waitTime d i) at ht
    exact ⟨(le_min (neg_nonpos.mpr hT) hlo).trans ht.1, ht.2.trans (max_le hT hhi)⟩
  have hsol := e.evolution _ δ hsm hsize hδ
  have hrec := e.regularSlices _ δ hsm hsize hδ
  refine ⟨δ, hδ, hsize, hsub, hsol.1, hrec, fun t ht => ?_⟩
  obtain ⟨hs, hE, hf, heq⟩ := hsol.2.2 t (abs_le.mpr (hsub ht))
  exact ⟨hs, hE, hf, fun r => ⟨heq r, hrec.velocity t (hsub ht) r⟩⟩

/-- Invert the actual signed wait starting from its closing prefix, as soon as
that prefix qualifies for the opposite duration. -/
theorem regularWaitReturn (e : Canonical.Evolution C) {d : History} {i : ℕ} {ε : ℝ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    (hε : ε ∈ Set.Ioc 0 e.small) (hsize : xNorm 6 (Canonical.follow e (d.take (i+1))) ≤ ε)
    (hwait : |waitTime d i| ≤ e.time/ε) :
    e.flow (Canonical.follow e (d.take (i+1))) (-waitTime d i) =ᵐ[volume]
      Canonical.restart e d i ∧
    CommonDevelopment.cauchyData c
        (e.lift (e.flow (Canonical.follow e (d.take (i+1))) (-waitTime d i)))
        (e.flow (Canonical.follow e (d.take (i+1))) (-waitTime d i)) =
      CommonDevelopment.cauchyData c (e.lift (Canonical.restart e d i)) (Canonical.restart e d i) := by
  obtain ⟨hsm, δ, hδ, hy, hduration⟩ := validWaitBounds e hd le_rfl hi
  have h : Canonical.follow e (d.take (i+1)) =ᵐ[volume]
      e.flow (Canonical.restart e d i) (waitTime d i) :=
    Eventually.of_forall fun _ => congrFun (followTakeSucc e hi) _
  exact signedRestartReturn e hsm hδ hy hduration h hε hsize hwait

/-- A marked prefix inherits the margin at every earlier addition and at its
last, shortened wait. The opening kick is retained even when the wait is zero. -/
theorem validStartsPrefixAt (e : Canonical.Evolution C) {d : History} {i : ℕ} {η s : ℝ}
    (hd : Canonical.validStarts e d η) (hi : i < d.length) (hs : |s| ≤ 1) :
    Canonical.validStarts e (prefixAt d i s) η := by
  let p := prefixAt d i s
  change Canonical.validStarts e p η
  have hp : p = d.take i ++ [(d[i].1, s*d[i].2)] := prefixAt_eq d hi s
  have hlen : (d.take i).length = i := List.length_take_of_le hi.le
  have hplen : p.length = i+1 := by rw [hp, List.length_append, hlen]; rfl
  intro j
  let k : ℕ := j
  have hk : k < p.length := j.isLt
  have hki : k ≤ i := Nat.lt_succ_iff.mp (by simpa only [hplen] using hk)
  have hkd : k < d.length := hki.trans_lt hi
  have htake : p.take k = d.take k := by
    rw [hp, List.take_append_of_le_length (hlen.symm ▸ hki), List.take_take, min_eq_left hki]
  have hget : p[k]? = some (d[k].1, if k < i then d[k].2 else s*d[k].2) := by
    by_cases hlt : k < i
    · rw [hp, List.getElem?_append_left (hlen.symm ▸ hlt), List.getElem?_take_of_lt hlt,
        List.getElem?_eq_getElem hkd, ite_eq_left hlt]
    · have heq : k = i := by omega
      simp only [heq, hp, List.getElem?_append_right hlen.le, hlen, Nat.sub_self,
        List.getElem?_cons_zero, lt_irrefl, ite_false]
  have hrestart : Canonical.restart e p k = Canonical.restart e d k := by
    unfold Canonical.restart
    rw [htake, hget, List.getElem?_eq_getElem hkd]
    rfl
  have htime : |p[k].2| ≤ |d[k].2| := by
    have hget' : p[k] = (d[k].1, if k < i then d[k].2 else s*d[k].2) :=
      Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hget)
    rw [hget']
    split
    · exact le_rfl
    · rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (abs_nonneg d[k].2)
  obtain ⟨hsm, δ, hδ, hsize, hsmall, hwait⟩ := hd ⟨k,hkd⟩
  change |d[k].2| * δ + η ≤ e.time at hwait
  change SmoothEnergy (Canonical.restart e p k) ∧ ∃ δ : ℝ,
    0 < δ ∧ xNorm 6 (Canonical.restart e p k) ≤ δ ∧ δ + η ≤ e.small ∧
      |p[k].2| * δ + η ≤ e.time
  rw [hrestart]
  have hscaled := mul_le_mul_of_nonneg_right htime hδ.le
  exact ⟨hsm, δ, hδ, hsize, hsmall, by linarith⟩

/-- All marks in the canonical definition are regular histories, including the
empty mark and both faces of a signed wait. -/
theorem regularMark (e : Canonical.Evolution C) {d h : History}
    (hd : Canonical.Regular e d) (hh : Mark d h) : Canonical.Regular e h := by
  rcases hh with rfl | ⟨i, hi, s, hs, rfl⟩
  · exact Canonical.emptyRegular e
  · exact validStartsPrefixAt e hd hi (by simpa only [abs_of_nonneg hs.1] using hs.2)

/-- At the next addition the stored closing value and the new prescribed data
are combined in the free coordinates before reconstruction. -/
theorem restartSucc (e : Canonical.Evolution C) {d : History} {i : ℕ}
    (hi : i+1 < d.length) :
    Canonical.restart e d (i+1) =
      Canonical.segment e d i (waitTime d i) + energyData c d[i+1].1 := by
  simp only [Canonical.restart, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [followTakeSucc e (show i < d.length by omega)]

/-- A restart from one marked date reaches the other marked date of the same
actual wait whenever the signed duration qualifies at its own start. -/
theorem signedRestart_atDate (e : Canonical.Evolution C) {d : History} {i : ℕ} {a b ε : ℝ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    (ha : a ∈ Set.uIcc 0 (waitTime d i)) (hb : b ∈ Set.uIcc 0 (waitTime d i))
    (hε : ε ∈ Set.Ioc 0 e.small) (hsize : xNorm 6 (Canonical.follow e (atDate d i a)) ≤ ε)
    (hwait : |b-a| ≤ e.time/ε) :
    e.flow (Canonical.follow e (atDate d i a)) (b-a) =ᵐ[volume]
      Canonical.follow e (atDate d i b) ∧
    CommonDevelopment.cauchyData c
        (e.lift (e.flow (Canonical.follow e (atDate d i a)) (b-a)))
        (e.flow (Canonical.follow e (atDate d i a)) (b-a)) =
      CommonDevelopment.cauchyData c
        (e.lift (Canonical.follow e (atDate d i b))) (Canonical.follow e (atDate d i b)) := by
  obtain ⟨hsm, δ, hδ, hy, ht⟩ := validWaitBounds e hd le_rfl hi
  have hT : 0 ≤ e.time/δ := (div_pos e.positive.2.2.1 hδ.1).le
  have hdate : ∀ t ∈ Set.uIcc 0 (waitTime d i), |t| ≤ e.time/δ := by
    intro t ht'
    obtain ⟨hlo, hhi⟩ := abs_le.mp ht
    change min 0 (waitTime d i) ≤ t ∧ t ≤ max 0 (waitTime d i) at ht'
    exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr hT) hlo).trans ht'.1, ht'.2.trans (max_le hT hhi)⟩
  have hstart : Canonical.follow e (atDate d i a) =ᵐ[volume] e.flow (Canonical.restart e d i) a :=
    Eventually.of_forall fun _ => congrFun (followAtDate e hi ha) _
  have hsum : a + (b-a) = b := by ring
  have htarget : |a+(b-a)| ≤ e.time/δ := by simpa only [hsum] using hdate b hb
  have hae := signedRestart e hsm hδ hy (hdate a ha) hstart hε hsize hwait htarget
  have hc := signedRestartCauchyData e hsm hδ hy (hdate a ha) hstart hε hsize hwait htarget
  rw [followAtDate e hi hb]
  exact ⟨by simpa only [hsum, Canonical.segment] using hae,
    by simpa only [hsum, Canonical.segment] using hc⟩

/-- Qualified evolution descends to the Lebesgue a.e. class of its initial data. -/
theorem flowCongr (e : Canonical.Evolution C) {y z : Amp} {δ t : ℝ}
    (hy : SmoothEnergy y) (hδ : δ ∈ Set.Ioc 0 e.small) (hsize : xNorm 6 y ≤ δ)
    (he : y =ᵐ[volume] z) (ht : |t| ≤ e.time/δ) : e.flow y t =ᵐ[volume] e.flow z t := by
  have hz := (smoothEnergy_congr he).mp hy
  have hs : xNorm 6 z ≤ δ := by rwa [← xNorm_congr he]
  have h := (e.evolution y δ hy hsize hδ).1
  exact (e.evolution z δ hz hs hδ).2.1 _ ⟨h.1.trans he, h.2⟩ _ ht

end QG.Scalar.Geometry
