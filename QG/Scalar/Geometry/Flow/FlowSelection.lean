import QG.Scalar.Geometry.Dirichlet.HamiltonianBranch

/-! Time translation and overlap for solved paths on a Hamiltonian branch. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Classical

namespace QG.Scalar.Geometry

open ScalarModel QG.Canonical
variable {c : Constants}

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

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

private theorem solvesAt_congr (H : HamiltonianBranch c) {f g : ℝ → Amp} {t : ℝ}
    (h : SolvesAt H.radius H.gradient.grad f t) (hzero : f t =ᵐ[volume] g t)
    (hnear : ∀ᶠ s in 𝓝[≠] (0 : ℝ), f (t+s) =ᵐ[volume] g (t+s)) :
    SolvesAt H.radius H.gradient.grad g t := by
  have hb := (RegularSlices.inBall_congr hzero).mp h.1
  refine ⟨hb, (smoothEnergy_congr hzero).mp h.2.1, fun m => ?_⟩
  apply L2Limit_congr _ _ (h.2.2 m)
  · filter_upwards [hnear] with s hs
    apply xWeight_congr
    filter_upwards [hzero, hs] with k hk hl
    simp only [Pi.smul_apply, Pi.sub_apply, hk, hl]
  · apply xWeight_congr
    filter_upwards [(H.strongAnalytic.descent h.1 hb hzero).2] with k hk
    funext i
    simp only [vectorField, hk]

private def splice (f g : ℝ → Amp) (a : ℝ) (t : ℝ) : Amp :=
  if t ≤ a then f t else g t

private theorem solvesAt_splice (H : HamiltonianBranch c) {f g : ℝ → Amp} {a t : ℝ}
    (hleft : t ≤ a → SolvesAt H.radius H.gradient.grad f t)
    (hright : a ≤ t → SolvesAt H.radius H.gradient.grad g t)
    (hcut : t = a → f t =ᵐ[volume] g t) :
    SolvesAt H.radius H.gradient.grad (splice f g a) t := by
  rcases lt_trichotomy t a with hlt | he | hgt
  · apply solvesAt_congr H (hleft hlt.le) (by simp [splice, hlt.le])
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
        (xWeight m (vectorField (H.gradient.grad (f a)))) := by
      apply L2Limit_congr _ _ (hg.2.2 m)
      · exact Eventually.of_forall fun s => xWeight_congr (by
          filter_upwards [hfg] with k hk
          simp only [Pi.smul_apply, Pi.sub_apply, hk])
      · apply xWeight_congr
        filter_upwards [(H.strongAnalytic.descent hf.1 hg.1 hfg).2] with k hk
        funext i
        simp only [vectorField, hk]
    have h := L2Limit_if (p := fun s : ℝ => a+s ≤ a) (hf.2.2 m) hg'
    have hcentre : splice f g a a = f a := by simp [splice]
    rw [hcentre]
    refine L2Limit_congr (Eventually.of_forall fun s => ?_) EventuallyEq.rfl h
    by_cases hs : a+s ≤ a <;> simp [splice, hs]
  · apply solvesAt_congr H (hright hgt.le) (by simp [splice, not_le.mpr hgt])
    have h : ∀ᶠ s in 𝓝 (0 : ℝ), a - t < s := lt_mem_nhds (by linarith)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
    have hs' : ¬ t+s ≤ a := by linarith
    simp [splice, hs']

namespace HamiltonianBranch
variable (H : HamiltonianBranch c)

/-- Canonical solved trajectories agree on the common signed interval
after matching their amplitudes at the new time origin. -/
theorem solves_autonomy {T S a b : ℝ} {y z : Amp} {u v : ℝ → Amp}
    (hu : solves H.radius H.gradient.grad y u T)
    (hv : solves H.radius H.gradient.grad z v S)
    (ha : |a| ≤ T) (hmatch : u a =ᵐ[volume] v 0)
    (hab : |a + b| ≤ T) (hb : |b| ≤ S) : u (a + b) =ᵐ[volume] v b := by
  let w (s : ℝ) := u (a + s)
  have hw0 : w 0 =ᵐ[volume] v 0 := by simpa only [w, add_zero] using hmatch
  have hshort : solves H.radius H.gradient.grad z v |b| :=
    ⟨hv.1, fun s hs => hv.2 s (Icc_subset_Icc (neg_le_neg hb) hb hs)⟩
  have hU (s : ℝ) (hs : a + s ∈ Icc (-T) T) : SolvesAt H.radius H.gradient.grad w s :=
    solvesAt_shift (hu.2 (a + s) hs)
  have ha' := abs_le.mp ha
  have hab' := abs_le.mp hab
  change w b =ᵐ[volume] v b
  by_cases hneg : b ≤ 0
  · let f := splice w v 0
    have hf : solves H.radius H.gradient.grad z f |b| := by
      refine ⟨?_, fun s hs => ?_⟩
      · have hf0 : f 0 = w 0 := by simp [f, splice]
        rw [hf0]
        exact hw0.trans hv.1
      · apply solvesAt_splice H (t := s) (a := 0)
        · intro h
          have hbs : b ≤ s := by simpa only [abs_of_nonpos hneg, neg_neg] using hs.1
          exact hU s ⟨by linarith only [hab'.1, hbs], by linarith only [ha'.2, h]⟩
        · intro _
          exact hshort.2 s hs
        · intro h
          simpa only [h] using hw0
    simpa only [f, splice, ite_eq_left hneg] using H.unique le_rfl hf hshort (t := b) le_rfl
  · have hpos : 0 < b := lt_of_not_ge hneg
    let f := splice v w 0
    have hf : solves H.radius H.gradient.grad z f |b| := by
      refine ⟨?_, fun s hs => ?_⟩
      · have hf0 : f 0 = v 0 := by simp [f, splice]
        rw [hf0]
        exact hv.1
      · apply solvesAt_splice H (t := s) (a := 0)
        · intro _
          exact hshort.2 s hs
        · intro h
          have hsb : s ≤ b := by simpa only [abs_of_nonneg hpos.le] using hs.2
          exact hU s ⟨by linarith only [ha'.1, h], by linarith only [hab'.2, hsb]⟩
        · intro h
          simpa only [h] using hw0.symm
    simpa only [f, splice, ite_eq_right hneg] using H.unique le_rfl hf hshort (t := b) le_rfl

/-- Almost-everywhere equality of initial amplitudes gives equality
throughout the common interval, even for different solution horizons. -/
theorem solves_quotient {T S b : ℝ} {y z : Amp} {u v : ℝ → Amp}
    (hu : solves H.radius H.gradient.grad y u T)
    (hv : solves H.radius H.gradient.grad z v S) (h : y =ᵐ[volume] z)
    (hT : |b| ≤ T) (hS : |b| ≤ S) : u b =ᵐ[volume] v b := by
  have h0 : |(0 : ℝ)| ≤ T := by simpa only [abs_zero] using (abs_nonneg b).trans hT
  simpa only [zero_add] using H.solves_autonomy (a := 0) hu hv h0
    (hu.1.trans (h.trans hv.1.symm)) (by simpa only [zero_add] using hT) hS

end HamiltonianBranch
end QG.Scalar.Geometry
