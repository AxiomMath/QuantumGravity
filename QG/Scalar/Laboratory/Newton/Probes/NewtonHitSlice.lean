import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFibre
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLadder

/-! Threshold expansions of spectral tests across a physical annihilator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Removal

open private countContract_ae countContract_rows from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private countAnnihilation_other from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev thresholdEvent (A : ShellObservable ℝ) (s : ℝ) : Op completedHilbert :=
  (A.spectral completedSectors).P (Iic s)

private abbrev thresholdLeg (k : ℕ) {f : Amp} (hf : Amplitude f) : Op completedHilbert :=
  relativeEntry_countAnnihilation completedSectors k (relativeEntry_countProbe_memLp hf 0)

private def thresholdKernel (h : Space3 → ℝ) {d : ℕ} (f : Amp)
    (u : Fin d → Amp) (a : Fin d → ℝ) (t : ℝ) (x : Modes 1) : ℂ :=
  (if h (x.1 0) ≤ t then relativeEntry_countProbe f 0 x else 0) -
    ∑ i, if a i ≤ t then relativeEntry_countProbe (u i) 0 x else 0

private theorem thresholdKernel_measurable (A : ShellObservable ℝ)
    (h : Space3 → ℝ) (hh : Measurable h) {d : ℕ} {f : Amp} (hf : Amplitude f)
    {u : Fin d → Amp} (hu : ∀ i, Amplitude (u i)) (a : Fin d → ℝ) (k : ℕ) (s : ℝ) :
    AEStronglyMeasurable
      (fun z : Modes k × Modes 1 => thresholdKernel h f u a (s - A.value k z.1.1) z.2)
      ((dm k).prod (dm 1)) := by
  have hOne : Measurable (fun z : Modes k × Modes 1 => h (z.2.1 0)) :=
    hh.comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))
  have hRest : Measurable (fun z : Modes k × Modes 1 => s - A.value k z.1.1) :=
    measurable_const.sub ((A.measurable k).comp (measurable_fst.comp measurable_fst))
  have hOn (g : Amp) (hg : Amplitude g) (b : Modes k × Modes 1 → ℝ) (hb : Measurable b) :
      AEStronglyMeasurable
        (fun z : Modes k × Modes 1 =>
          if b z ≤ s - A.value k z.1.1 then relativeEntry_countProbe g 0 z.2 else 0)
        ((dm k).prod (dm 1)) := by
    have hm :=
      ((relativeEntry_countProbe_memLp hg 0).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := dm k) (ν := dm 1))).indicator
        (measurableSet_le hb hRest)
    refine hm.congr (ae_of_all _ fun z => ?_)
    by_cases hz : b z ≤ s - A.value k z.1.1 <;> simp [Set.indicator, hz]
  exact (hOn f hf _ hOne).sub
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ => hOn (u i) (hu i) _ measurable_const)

private theorem threshold_wave_left (A : ShellObservable ℝ) (h : Space3 → ℝ)
    (hA : ∀ k (p : Shell 1) (q : Shell k),
      A.value (1+k) (Fin.append p q) = h (p 0) + A.value k q)
    {f : Amp} (hf : Amplitude f) (k : ℕ) (s : ℝ) (v : completedHilbert.E) :
    ∀ᵐ q : Shell k ∂volume, ∀ p : Spins k,
      completedSectors.wave k (thresholdLeg k hf (thresholdEvent A s v)) q p =
        ∫ x, (if h (x.1 0) ≤ s - A.value k q then relativeEntry_countProbe f 0 x else 0) *
          raw (completedSectors.wave (1+k) v) x (q,p) ∂dm 1 := by
  let masked := thresholdEvent A s v
  have hJoin := countContract_ae (P := fun (x : Modes 1) (z : Modes k) =>
    completedSectors.wave (1+k) masked (join x z).1 (join x z).2 =
      (if A.value (1+k) (join x z).1 ∈ Iic s
        then completedSectors.wave (1+k) v (join x z).1 else 0) (join x z).2)
    (ae_join (d := 1) (n := k) (A.spectral_event completedSectors (Iic s) measurableSet_Iic (1+k) v))
  filter_upwards [hJoin, relativeEntry_countAnnihilation_wave completedSectors k
    (relativeEntry_countProbe_memLp hf 0) masked] with q hJoined hWave
  intro p
  rw [hWave, relativeEntry_countContract]
  apply integral_congr_ae
  filter_upwards [hJoined p] with x hx
  have hMask : A.value (1+k) (join x (q,p)).1 ∈ Iic s ↔ h (x.1 0) ≤ s - A.value k q := by
    change A.value (1+k) (Fin.append x.1 q) ≤ s ↔ _
    rw [hA, le_sub_iff_add_le]
  simp only [hMask] at hx
  by_cases ht : h (x.1 0) ≤ s - A.value k q
  · simp only [raw, hx, ite_eq_left ht]
  · simp only [raw, hx, ite_eq_right ht, Pi.zero_apply, mul_zero, zero_mul]

private theorem threshold_wave_right (A : ShellObservable ℝ) {g : Amp} (hg : Amplitude g)
    (k : ℕ) (s a : ℝ) (v : completedHilbert.E) :
    ∀ᵐ q : Shell k ∂volume, ∀ p : Spins k,
      completedSectors.wave k (thresholdEvent A (s-a) (thresholdLeg k hg v)) q p =
        ∫ x, (if a ≤ s - A.value k q then relativeEntry_countProbe g 0 x else 0) *
          raw (completedSectors.wave (1+k) v) x (q,p) ∂dm 1 := by
  filter_upwards [A.spectral_event completedSectors (Iic (s-a)) measurableSet_Iic k
      (thresholdLeg k hg v), relativeEntry_countAnnihilation_wave completedSectors k
        (relativeEntry_countProbe_memLp hg 0) v] with q hEvent hWave
  intro p
  have hMask : A.value k q ∈ Iic (s-a) ↔ a ≤ s - A.value k q := by
    rw [mem_Iic, le_sub_iff_add_le, le_sub_iff_add_le, add_comm]
  rw [hEvent, hMask, hWave]
  by_cases ht : a ≤ s - A.value k q
  · simp only [ite_eq_left ht, relativeEntry_countContract]
  · simp only [ite_eq_right ht, Pi.zero_apply, zero_mul, integral_zero]

private theorem threshold_wave_sub_sum {d m : ℕ} (v : completedHilbert.E)
    (w : Fin d → completedHilbert.E) :
    ∀ᵐ q : Shell m ∂volume,
      completedSectors.wave m (v - ∑ i, w i) q =
        completedSectors.wave m v q - ∑ i, completedSectors.wave m (w i) q := by
  have hNeg : completedSectors.wave m (-(∑ i, w i)) =ᵐ[volume]
      -completedSectors.wave m (∑ i, w i) := by
    simpa only [neg_one_smul] using completedSectors.wave_smul m (-1 : ℂ) (∑ i, w i)
  have hSub : completedSectors.wave m (v - ∑ i, w i) =ᵐ[volume]
      completedSectors.wave m v - completedSectors.wave m (∑ i, w i) := by
    simpa only [sub_eq_add_neg] using
      (completedSectors.wave_add m v (-(∑ i, w i))).trans (EventuallyEq.rfl.add hNeg)
  filter_upwards [hSub, wave_sum completedSectors Finset.univ w m] with q hSub hSum
  rw [hSub, Pi.sub_apply, hSum, Finset.sum_apply]

private theorem threshold_integral_sub_sum (h : Space3 → ℝ)
    {d : ℕ} {f : Amp} (hf : Amplitude f) {u : Fin d → Amp} (hu : ∀ i, Amplitude (u i))
    (a : Fin d → ℝ) (t : ℝ) {g : Modes 1 → ℂ} (hg : MemLp g 2 (dm 1)) (hh : Measurable h) :
    (∫ x, (if h (x.1 0) ≤ t then relativeEntry_countProbe f 0 x else 0) * g x ∂dm 1) -
      ∑ i, ∫ x, (if a i ≤ t then relativeEntry_countProbe (u i) 0 x else 0) * g x ∂dm 1 =
      ∫ x, thresholdKernel h f u a t x * g x ∂dm 1 := by
  have hSet : MeasurableSet {x : Modes 1 | h (x.1 0) ≤ t} :=
    measurableSet_le (hh.comp ((measurable_pi_apply 0).comp measurable_fst)) measurable_const
  let l (x : Modes 1) := if h (x.1 0) ≤ t then relativeEntry_countProbe f 0 x else 0
  let r (i : Fin d) (x : Modes 1) := if a i ≤ t then relativeEntry_countProbe (u i) 0 x else 0
  have hl : MemLp l 2 (dm 1) := by
    refine ((relativeEntry_countProbe_memLp hf 0).indicator hSet.nullMeasurableSet).ae_eq
      (ae_of_all _ fun x => ?_)
    by_cases hx : h (x.1 0) ≤ t <;> simp [l, Set.indicator, hx]
  have hr (i : Fin d) : MemLp (r i) 2 (dm 1) := by
    by_cases hi : a i ≤ t
    · simpa only [r, ite_eq_left hi] using relativeEntry_countProbe_memLp (hu i) 0
    · simpa only [r, ite_eq_right hi] using
        (MemLp.zero' : MemLp (fun _ : Modes 1 => (0 : ℂ)) 2 (dm 1))
  change (∫ x, l x * g x ∂dm 1) - ∑ i, ∫ x, r i x * g x ∂dm 1 = _
  have hri (i : Fin d) : Integrable (fun x => r i x * g x) (dm 1) := (hr i).integrable_mul hg
  have hLi : Integrable (fun x => l x * g x) (dm 1) := hl.integrable_mul hg
  have hRi : Integrable (fun x => ∑ i, r i x * g x) (dm 1) :=
    integrable_finsetSum _ fun i _ => hri i
  rw [← integral_finsetSum _ (fun i _ => hri i), ← integral_sub hLi hRi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [thresholdKernel, sub_mul, Finset.sum_mul, l, r]

set_option maxHeartbeats 1200000 in
private theorem threshold_block (A : ShellObservable ℝ) (h : Space3 → ℝ)
    (hA : ∀ k (p : Shell 1) (q : Shell k),
      A.value (1+k) (Fin.append p q) = h (p 0) + A.value k q)
    (hh : Measurable h) {d : ℕ} {f : Amp} (hf : Amplitude f)
    {u : Fin d → Amp} (hu : ∀ i, Amplitude (u i)) (a : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hApprox : ∀ t, MemLp (thresholdKernel h f u a t) 2 (dm 1) ∧
      (∫ x, ‖thresholdKernel h f u a t x‖ ^ 2 ∂dm 1) ≤ δ ^ 2) (k : ℕ) (s : ℝ) :
    ‖thresholdLeg k hf * thresholdEvent A s -
        ∑ i, thresholdEvent A (s-a i) * thresholdLeg k (hu i)‖ ≤
      Real.sqrt ((k : ℝ)+1) * δ := by
  let L := thresholdLeg k hf * thresholdEvent A s
  let U (i : Fin d) := thresholdEvent A (s-a i) * thresholdLeg k (hu i)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖(L - ∑ i, U i) v‖ ≤ _
  simp only [sub_apply, sum_apply]
  let K (z : Modes k × Modes 1) := thresholdKernel h f u a (s - A.value k z.1.1) z.2
  refine newton_hit_fibre_norm completedSectors k (v := v) (K := K)
    (thresholdKernel_measurable A h hh hf hu a k s) hδ
    (ae_of_all _ fun z => hApprox (s - A.value k z.1)) ?_ ?_
  · have hRight : ∀ i, ∀ᵐ q : Shell k ∂volume, ∀ p : Spins k,
        completedSectors.wave k (U i v) q p =
          ∫ x, (if a i ≤ s - A.value k q then relativeEntry_countProbe (u i) 0 x else 0) *
            raw (completedSectors.wave (1+k) v) x (q,p) ∂dm 1 :=
      fun i => threshold_wave_right A (hu i) k s (a i) v
    filter_upwards [threshold_wave_sub_sum (L v) (fun i => U i v),
      threshold_wave_left A h hA hf k s v, ae_all_iff.mpr hRight,
      countContract_rows (completedSectors.valid (1+k) v)] with q hWave hL hU hRaw
    intro p
    have hPoint := congrFun hWave p
    simp only [Pi.sub_apply, Finset.sum_apply] at hPoint
    rw [hPoint, show completedSectors.wave k (L v) q p = _ from hL p]
    simp only [fun i => hU i p]
    exact threshold_integral_sub_sum h hf hu a (s - A.value k q) (hRaw p) hh
  · intro m hm
    have hL : completedSectors.wave m (L v) =ᵐ[volume] 0 :=
      countAnnihilation_other completedSectors k m hm (relativeEntry_countProbe_memLp hf 0)
        (thresholdEvent A s v)
    have hRight (i : Fin d) : completedSectors.wave m (U i v) =ᵐ[volume] 0 := by
      filter_upwards [A.spectral_event completedSectors (Iic (s-a i)) measurableSet_Iic m
          (thresholdLeg k (hu i) v), countAnnihilation_other completedSectors k m hm
          (relativeEntry_countProbe_memLp (hu i) 0) v] with q hEvent hRow
      change completedSectors.wave m (thresholdEvent A (s-a i) (thresholdLeg k (hu i) v)) q = _
      rw [hEvent, hRow]
      change (if A.value m q ∈ Iic (s-a i) then (0 : Spins m → ℂ) else 0) = 0
      rw [ite_self]
    filter_upwards [threshold_wave_sub_sum (L v) (fun i => U i v), hL, ae_all_iff.mpr hRight]
      with q hWave hL hU
    simp only [hWave, hL, hU, Finset.sum_const_zero, sub_zero, Pi.zero_apply]

/-- A uniform error on the removed-leg threshold kernels gives the
corresponding operator-norm bound for the count-clipped annihilator. -/
theorem newton_hit_threshold_lower (A : ShellObservable ℝ) (h : Space3 → ℝ)
    (hA : ∀ n (p : Shell 1) (q : Shell n),
      A.value (1+n) (Fin.append p q) = h (p 0) + A.value n q)
    (hh : Measurable h) {d : ℕ} (f : Amp) (hf : Amplitude f)
    (u : Fin d → Amp) (hu : ∀ i, Amplitude (u i)) (a : Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) :
    let K (t : ℝ) (x : Modes 1) : ℂ :=
      (if h (x.1 0) ≤ t then relativeEntry_countProbe f 0 x else 0) -
        ∑ i, if a i ≤ t then relativeEntry_countProbe (u i) 0 x else 0
    (∀ t, MemLp (K t) 2 (dm 1) ∧ (∫ x, ‖K t x‖ ^ 2 ∂dm 1) ≤ δ ^ 2) →
    ∀ (n : ℕ) (s : ℝ),
      let M (r : ℝ) := (A.spectral completedSectors).P (Iic r)
      ‖newtonHitLower n hf * M s - ∑ i, M (s-a i) * newtonHitLower n (hu i)‖ ≤
        (∑ k ∈ Finset.range n, Real.sqrt ((k : ℝ)+1)) * δ := by
  intro K hApprox n s M
  let term (k : ℕ) :=
    thresholdLeg k hf * M s - ∑ i, M (s-a i) * thresholdLeg k (hu i)
  have hSum :
      newtonHitLower n hf * M s - ∑ i, M (s-a i) * newtonHitLower n (hu i) =
        ∑ k ∈ Finset.range n, term k := by
    simp only [newtonHitLower, term, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range n)]
  rw [hSum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
    threshold_block A h hA hh hf hu a hδ hApprox k s)

end QG.Scalar.Laboratory
