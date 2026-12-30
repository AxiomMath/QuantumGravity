import QG.Scalar.Fields.Returns.Sharp.SharpReturnModeSupport
import QG.Scalar.Fields.Returns.Sharp.SharpAnnularPrice

/-! The finite-annular-count approximant has the soft spectator support
and the original incident lower energy, with uniform norm control. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral

variable {H : Hilbert}

theorem sharpBandCount_event_support (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) (M : ℕ) (u : H.E) :
    ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      S.wave n (((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ)) u) k σ ≠ 0 →
      S.wave n u k σ ≠ 0 ∧ (∃ j, k j ∈ V) ∧
        (∑ j, if k j ∈ V then (1 : ℝ) else 0) ≤ M := by
  intro n
  filter_upwards [(sharpBandCount V hV).spectral_event S (Ioc 0 (M:ℝ)) measurableSet_Ioc n u]
    with k hk σ hn
  by_cases h : (sharpBandCount V hV).value n k ∈ Ioc 0 (M:ℝ)
  · rw [hk,ite_eq_left h] at hn
    have ht : 0 < (sharpBandCount V hV).value n k ∧
        (sharpBandCount V hV).value n k ≤ M := h
    rw [sharpBandCount_eq_sum hV] at ht
    exact ⟨hn, by
      by_contra! hnone
      simpa [hnone] using ht.1, ht.2⟩
  · exact (hn (by rw [hk,ite_eq_right h]; rfl)).elim

private theorem projector_contracts {X : Type} [MeasurableSpace X]
    (A : Spectral H X) {E : Set X} (hE : MeasurableSet E) (u : H.E) :
    ‖A.P E u‖ ≤ ‖u‖ := by
  have hAll := A.mass u univ MeasurableSet.univ
  rw [A.unit,one_apply_eq_self] at hAll
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← A.mass _ _ hE,← hAll]
  let := A.finite u
  exact measureReal_mono (subset_univ _)

private theorem frequency_measurable (c : Constants) : Measurable (frequency c) :=
  (continuous_const.mul continuous_norm).measurable

/-- At fixed kick label the same count cutoff works for every incident
unit row with the indicated Lebesgue-a.e. shell support. Its bounded-count
nonvacuum part is a soft tensor spectator and retains the original lower
bound on the native free energy. -/
theorem sharpReturn_bandCount_enclosure (c : Constants) (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) {s δ e : ℝ} (hsδ : s < δ) (hsSmall : s < δ^2/2) (hse : s ≤ e)
    (hVband : ∀ k ∈ V, frequency c k ∈ Icc δ e) {f : Amp} (hf : Amplitude f)
    (hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0) (hfTT : ∀ᵐ k ∂volume, f k sc = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ {v : H.E} {d : ℝ}, ‖v‖ = 1 →
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 →
        (∀ j, frequency c (k j) ≤ s) ∧ d ≤ (freeTotal c.hbar k).1) →
      let u := S.displacement f v
      let β := Real.exp (-(normAmp f)^2/2)
      let y := ((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ)) u
      ‖(u - (β : ℂ) • v)-y‖ < ε ∧ ‖y‖ ≤ 1 ∧
        ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n y k σ ≠ 0 →
          sharpSpectator c δ k σ ∧ (∀ j, frequency c (k j) ≤ e) ∧
            d ≤ (freeTotal c.hbar k).1 ∧
            (∑ j, if k j ∈ V then (1 : ℝ) else 0) ≤ M := by
  obtain ⟨M,hM⟩ := sharpReturn_bandCount_truncation S hV hf hfV hε
  refine ⟨M, fun {v d} hvN hv => ?_⟩
  let u := S.displacement f v
  let y := ((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ)) u
  have hvOutside (n : ℕ) : ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V := by
    filter_upwards [hv n] with k hk σ hn j hj
    exact hsδ.not_ge ((hVband (k j) hj).1.trans ((hk σ hn).1 j))
  have huN : ‖u‖ = 1 := (S.displacement f).norm_map v |>.trans hvN
  refine ⟨hM hvN hvOutside, (projector_contracts _ measurableSet_Ioc u).trans huN.le, ?_⟩
  let U := frequency c ⁻¹' Iic s
  let W := frequency c ⁻¹' Iic e
  have hU : MeasurableSet U := measurableSet_Iic.preimage (frequency_measurable c)
  have hW : MeasurableSet W := measurableSet_Iic.preimage (frequency_measurable c)
  have hMode := sharpReturn_displacement_preserves_modes S hU hW hf
    (show ∀ᵐ k ∂volume, ∀ i, f k i ≠ 0 → k ∈ if i = sc then U else W from by
      filter_upwards [hfV,hfTT] with k hk hsc i hi
      by_cases hs : i = sc
      · subst i
        exact (hi hsc).elim
      · rw [ite_eq_right hs]
        exact (hVband k (by by_contra h; exact hi (congrFun (hk h) i))).2)
    (show ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 →
      ∀ j, k j ∈ if σ j = sc then U else W from by
      intro n
      filter_upwards [hv n] with k hk σ hn j
      by_cases hs : σ j = sc
      · rw [ite_eq_left hs]
        exact (hk σ hn).1 j
      · rw [ite_eq_right hs]
        exact ((hk σ hn).1 j).trans hse)
  let ω : Space3 → ℝ := fun k => c.hbar * ‖k‖
  have hω : Measurable ω := (continuous_const.mul continuous_norm).measurable
  have hω₀ (k : Space3) : 0 ≤ ω k := mul_nonneg c.quantum.le (norm_nonneg _)
  have hfree {n : ℕ} (k : Shell n) : (freeTotal c.hbar k).1 = ∑ j, ω (k j) := by
    simp only [freeTotal,Prod.fst_sum,Prod.smul_fst,smul_eq_mul,ω]
  have hE := sharpReturn_displacement_preserves_lower_energy S hV hf hfV v hω hω₀ hvOutside
    (fun n => (hv n).mono fun k hk σ hn => by rw [← hfree]; exact (hk σ hn).2)
  intro n
  filter_upwards [sharpBandCount_event_support S hV M u n,hMode n,hE n]
    with k hk hm he σ hn
  obtain ⟨hu,⟨j,hj⟩,hCount⟩ := hk σ hn
  have hBounds (i : Fin n) : (σ i = sc → frequency c (k i) ≤ s) ∧ frequency c (k i) ≤ e := by
    by_cases hs : σ i = sc
    · have hm' := hm σ hu i
      rw [ite_eq_left hs] at hm'
      have hb : frequency c (k i) ≤ s := hm'
      exact ⟨fun _ => hb,hb.trans hse⟩
    · have hm' := hm σ hu i
      rw [ite_eq_right hs] at hm'
      exact ⟨fun h => (hs h).elim,hm'⟩
  have hTensor : σ j ≠ sc := fun h => hsδ.not_ge ((hVband (k j) hj).1.trans ((hBounds j).1 h))
  exact ⟨⟨fun i hi => ((hBounds i).1 hi).trans_lt hsSmall,j,hTensor,(hVband (k j) hj).1⟩,
    fun i => (hBounds i).2, by rw [hfree]; exact he σ hu, hCount⟩

end QG.Scalar.Fields
