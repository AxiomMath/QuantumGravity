import QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandEnclosure

/-! A bounded-annular-count test after a local kick retains the full
exterior occupation and energy support. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral

variable {H : Hilbert}

/-- An additive exterior spectral support event is retained by the
interacting local unitary on exterior packets. -/
theorem sharpReturn_localKick_outside_support (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) {w : Space3 → ℝ} (hw : Measurable w)
    (hwV : ∀ k ∈ V, w k = 0) (U : Unitary H H)
    (hU : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      U (S.displacement f v) = S.displacement f (U v))
    {v : H.E} (hv : v ∈ sharpOffBand S V) {D : Set ℝ} (hD : MeasurableSet D)
    (hin : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → (∑ j, w (k j)) ∈ D) :
    ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (U v) k σ ≠ 0 → (∑ j, w (k j)) ∈ D := by
  let A := (sharpAdditiveObservable w hw).spectral S
  have hi : A.P Dᶜ v = 0 := by
    apply S.ext
    intro n
    have hzero : S.wave n 0 =ᵐ[volume] 0 := by simpa using S.wave_smul n (0:ℂ) v
    filter_upwards [(sharpAdditiveObservable w hw).spectral_event S Dᶜ hD.compl n v,
      hin n,hzero] with k hk hkv hz
    rw [hk,hz]
    by_cases h : (sharpAdditiveObservable w hw).value n k ∈ Dᶜ
    · rw [ite_eq_left h]
      funext σ
      by_contra hn
      exact h (hkv σ hn)
    · exact ite_eq_right h
  have ho : A.P Dᶜ (U v) = 0 := by
    apply (lawZero A hD.compl _).mp
    rw [sharpReturn_localKick_outside_law S hV hw hwV U hU hv]
    exact (lawZero A hD.compl v).mpr hi
  intro n
  have hzero : S.wave n 0 =ᵐ[volume] 0 := by simpa using S.wave_smul n (0:ℂ) v
  have he := (sharpAdditiveObservable w hw).spectral_event S Dᶜ hD.compl n (U v)
  change S.wave n (A.P Dᶜ (U v)) =ᵐ[volume] _ at he
  rw [ho] at he
  filter_upwards [he,hzero] with k hk hz σ hn
  by_contra! hout
  exact hn ((congrFun (hz.symm.trans (hk.trans (ite_eq_left
    (show (sharpAdditiveObservable w hw).value n k ∈ Dᶜ from hout)))) σ).symm)

/-- The positive bounded-count test has at least the incident occupation
lower bound and at most the incident upper bound plus the cutoff. Its
annular leg need not be a tensor leg. -/
theorem sharpReturn_localKick_count_enclosure (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) (U : Unitary H H)
    (hU : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      U (S.displacement f v) = S.displacement f (U v))
    {v : H.E} {l r : ℝ}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 →
      (∀ j, k j ∉ V) ∧ (n:ℝ) ∈ Icc l r) (M : ℕ) :
    ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      S.wave n (((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ)) (U v)) k σ ≠ 0 →
      (∃ j, k j ∈ V) ∧ (n:ℝ) ∈ Icc l (r+M) := by
  let w (k : Space3) : ℝ := if k ∈ V then 0 else 1
  have hw : Measurable w := measurable_const.piecewise hV measurable_const
  have hwV (k : Space3) (hk : k ∈ V) : w k = 0 := ite_eq_left hk
  have hvK := sharpOffBand_mem_of_wave S hV
    (fun n => (hv n).mono fun _ h σ hn => (h σ hn).1)
  have hin (n : ℕ) : ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → (∑ j, w (k j)) ∈ Icc l r := by
    filter_upwards [hv n] with k hk σ hn
    have he : ∑ j, w (k j) = (n:ℝ) := by simp [w,(hk σ hn).1]
    exact he ▸ (hk σ hn).2
  have hout := sharpReturn_localKick_outside_support S hV hw hwV U hU hvK measurableSet_Icc hin
  intro n
  filter_upwards [hout n,sharpBandCount_event_support S hV M (U v) n] with k hk hband σ hσ
  obtain ⟨hn,hj,hcount⟩ := hband σ hσ
  have hExt : l ≤ (∑ j, w (k j)) ∧ (∑ j, w (k j)) ≤ r := hk σ hn
  have htotal : (n:ℝ) = (∑ j, w (k j)) + ∑ j, if k j ∈ V then (1:ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    calc
      (n:ℝ) = ∑ _ : Fin n, (1:ℝ) := by simp
      _ = _ := Finset.sum_congr rfl fun j _ => by by_cases h : k j ∈ V <;> simp [w,h]
  refine ⟨hj,?_⟩
  rw [htotal]
  have hnonneg : 0 ≤ (∑ j, if k j ∈ V then (1:ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ => by split <;> norm_num
  exact ⟨hExt.1.trans (le_add_of_nonneg_right hnonneg),add_le_add hExt.2 hcount⟩

/-- If the incoming and active modes lie below a fixed frequency, the
retained packet remains below it. Its original lower free-energy bound
also persists, since all energy added inside the annulus is nonnegative. -/
theorem sharpReturn_localKick_frequency_energy (c : Constants) (S : Sectors H)
    {V : Set Space3} (hV : MeasurableSet V) {e d : ℝ}
    (hVe : ∀ k ∈ V, frequency c k ≤ e) (U : Unitary H H)
    (hU : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      U (S.displacement f v) = S.displacement f (U v)) {v : H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 →
      (∀ j, k j ∉ V ∧ frequency c (k j) ≤ e) ∧ d ≤ (freeTotal c.hbar k).1)
    (M : ℕ) :
    ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      S.wave n (((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ)) (U v)) k σ ≠ 0 →
      (∀ j, frequency c (k j) ≤ e) ∧ d ≤ (freeTotal c.hbar k).1 := by
  have hvK := sharpOffBand_mem_of_wave S hV
    (fun n => (hv n).mono fun _ h σ hn j => ((h σ hn).1 j).1)
  let w (k : Space3) : ℝ := if frequency c k ≤ e then 0 else 1
  have hfreq : Measurable (frequency c) := (continuous_const.mul continuous_norm).measurable
  have hw : Measurable w :=
    measurable_const.piecewise (hfreq measurableSet_Iic) measurable_const
  have hwV (k : Space3) (hk : k ∈ V) : w k = 0 := ite_eq_left (hVe k hk)
  have hIn (n : ℕ) : ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 →
      (∑ j, w (k j)) ∈ ({0} : Set ℝ) := by
    filter_upwards [hv n] with k hk σ hn
    simp [w, fun j => ((hk σ hn).1 j).2]
  have hOut := sharpReturn_localKick_outside_support S hV hw hwV U hU hvK
    (measurableSet_singleton 0) hIn
  let ω (k : Space3) := c.hbar * ‖k‖
  let a (k : Space3) := if k ∈ V then 0 else ω k
  have hω : Measurable ω := (continuous_const.mul continuous_norm).measurable
  have ha : Measurable a := measurable_const.piecewise hV hω
  have haV (k : Space3) (hk : k ∈ V) : a k = 0 := ite_eq_left hk
  have hfree {n : ℕ} (k : Shell n) : (freeTotal c.hbar k).1 = ∑ j, ω (k j) := by
    simp only [freeTotal,Prod.fst_sum,Prod.smul_fst,smul_eq_mul,ω]
  have hEIn (n : ℕ) : ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 →
      (∑ j, a (k j)) ∈ Ici d := by
    filter_upwards [hv n] with k hk σ hn
    have he : (∑ j, a (k j)) = (freeTotal c.hbar k).1 := by
      rw [hfree]
      exact Finset.sum_congr rfl fun j _ => ite_eq_right (((hk σ hn).1 j).1)
    rw [he]
    exact (hk σ hn).2
  have hEOut := sharpReturn_localKick_outside_support S hV ha haV U hU hvK
    measurableSet_Ici hEIn
  intro n
  filter_upwards [hOut n,hEOut n,sharpBandCount_event_support S hV M (U v) n]
    with k hk he hband σ hn
  have hu := (hband σ hn).1
  refine ⟨fun j => ?_, ?_⟩
  · by_contra hj
    have hsum : (∑ j, w (k j)) = 0 := hk σ hu
    have hle : w (k j) ≤ ∑ i, w (k i) :=
      Finset.single_le_sum (fun (i : Fin n) _ => by
        change 0 ≤ if frequency c (k i) ≤ e then (0 : ℝ) else 1
        split <;> norm_num)
        (Finset.mem_univ j)
    rw [hsum,show w (k j) = 1 from ite_eq_right hj] at hle
    exact one_pos.not_ge hle
  · rw [hfree]
    have hle : d ≤ ∑ j, a (k j) := he σ hu
    exact hle.trans (Finset.sum_le_sum fun j _ => by
      by_cases hj : k j ∈ V
      · rw [haV _ hj]
        exact mul_nonneg c.quantum.le (norm_nonneg _)
      · exact (ite_eq_right hj).le)

end QG.Scalar.Fields
