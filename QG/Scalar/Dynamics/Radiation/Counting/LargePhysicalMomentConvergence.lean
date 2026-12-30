import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeGaussianWick

/-! Gaussian moments of the joint charge law, normalized at a common centre. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory

/-- The free and tangent limits apply on complementary clock ranges.
They imply a single limit along the original sequence. -/
theorem tendsto_of_clock_branches {A : Type*} [TopologicalSpace A] {f : ℕ → A} {a : A}
    (small : Set ℕ)
    (hSmall : Tendsto f (atTop ⊓ 𝓟 small) (𝓝 a))
    (hLarge : Tendsto f (atTop ⊓ 𝓟 smallᶜ) (𝓝 a)) :
    Tendsto f atTop (𝓝 a) := by
  have h := tendsto_sup.mpr ⟨hSmall,hLarge⟩
  have hCover : 𝓟 small ⊔ 𝓟 smallᶜ = ⊤ := by
    ext t
    simp only [mem_sup,mem_principal,mem_top]
    constructor
    · rintro ⟨ha,hb⟩
      apply Set.eq_univ_of_forall
      intro n
      by_cases hn : n ∈ small
      · exact ha hn
      · exact hb hn
    · intro ht
      subst t
      exact ⟨Set.subset_univ _,Set.subset_univ _⟩
  rwa [← inf_sup_left,hCover,inf_top_eq] at h

/-- A comparison for the full ordered charge graph yields integrability and
the scalar moment limit in the original joint spectral law. -/
theorem chargeWord_tendsto_of_wick {H : Hilbert} (A : Spectral H Four)
    {T : ℕ → Four → Four} (hT : ∀ n, Measurable (T n)) (v : ℕ → H.E)
    {l : Filter ℕ} {cov : ℕ → Index → Index → ℂ} {cov₀ : Index → Index → ℂ}
    (hCov : ∀ i j, Tendsto (fun n => cov n i j) l (𝓝 (cov₀ i j)))
    (xs : List Index) {e : ℕ → ℝ} (he : Tendsto e l (𝓝 0))
    (hClose : ∀ᶠ n in l, ∃ z, fieldGraphs (chargeCoordinateSpectrum A (hT n)) (v n) xs z ∧
      ‖⟪v n,z⟫_ℂ - wickSum (cov n) xs‖ ≤ e n) :
    (∀ᶠ n in l, Integrable (chargeWord xs) ((A.law (v n)).map (T n))) ∧
    Tendsto (fun n => ((∫ p, chargeWord xs p ∂(A.law (v n)).map (T n) : ℝ) : ℂ)) l
      (𝓝 (wickSum cov₀ xs)) := by
  let f (n : ℕ) : ℂ := ((∫ p, chargeWord xs p ∂(A.law (v n)).map (T n) : ℝ) : ℂ)
  have h := hClose.mono fun n ⟨z,hz,hErr⟩ =>
    let hLaw := chargeWord_integral_of_ordered A (hT n) xs hz
    show Integrable (chargeWord xs) ((A.law (v n)).map (T n)) ∧
        ‖f n - wickSum (cov n) xs‖ ≤ e n from
      ⟨hLaw.1,by rw [show f n = ⟪v n,z⟫_ℂ from hLaw.2]; exact hErr⟩
  refine ⟨h.mono fun _ hn => hn.1,?_⟩
  have hDefect : Tendsto (fun n => f n - wickSum (cov n) xs) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h.mono fun _ hn => hn.2) he
  simpa only [sub_add_cancel,zero_add] using hDefect.add (wickSum_tendsto hCov xs)

variable {c : Constants} {x : Realized c}

private theorem spectral_law_unit_phase (A : Spectral x.H Four)
    (v : x.H.E) {α : ℂ} (hα : ‖α‖ = 1) : A.law (α • v) = A.law v := by
  let := A.finite (α • v)
  let := A.finite v
  apply finiteMeasureExt
  intro s hs
  rw [A.mass _ _ hs, A.mass _ _ hs, map_smul, norm_smul, hα, one_mul]

/-- A branch supplies a limiting pairing for every two labels and an
eventual vanishing defect for each fixed ordered product of maximal graphs. -/
def FittedClockWickComparison (r : Amp) (b : ℕ → ℝ) (C : ℕ → Four)
    (ψ : ℕ → x.H.E) (l : Filter ℕ) : Prop :=
  let T (n : ℕ) (p : Four) := (b n ^ 2)⁻¹ • (p - C n)
  ∃ cov : ℕ → Index → Index → ℂ,
    (∀ i j, Tendsto (fun n => cov n i j) l (𝓝 (pairAmp
      (weightedAmp r fun k => at4 (quantum c k) i)
      (weightedAmp r fun k => at4 (quantum c k) j)))) ∧
    ∀ xs : List Index, ∃ E : ℕ → ℝ, Tendsto E l (𝓝 0) ∧ ∀ᶠ n in l, ∃ z,
      fieldGraphs (chargeCoordinateSpectrum x.C.charge (T := T n) (by fun_prop))
        (ψ n) xs z ∧ ‖⟪ψ n,z⟫_ℂ - wickSum (cov n) xs‖ ≤ E n

/-- Join the two clock comparisons while keeping the same centre. Unit
phases on the actual exit column preserve its joint spectral law. -/
theorem chargeMomentConvergence_of_clock_wick_words (S : Sectors x.H)
    (v : ℕ → x.H.E) {r : Amp} {L b : ℕ → ℝ}
    (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) (C : ℕ → Four)
    (α β : ℕ → ℂ) (hα : ∀ n, ‖α n‖ = 1) (hβ : ∀ n, ‖β n‖ = 1)
    (hSmall : FittedClockWickComparison r b C (fun n => α n • v n)
      (atTop ⊓ 𝓟 {n | |b n| ≤ (L n)^(-(1/8 : ℝ))}))
    (hLarge : FittedClockWickComparison r b C (fun n => β n • v n)
      (atTop ⊓ 𝓟 {n | |b n| ≤ (L n)^(-(1/8 : ℝ))}ᶜ)) :
    ∀ ν : Measure Four, IsProbabilityMeasure ν →
      (∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) →
      ChargeMomentConvergence (fun n => (x.C.charge.law (v n)).map
        (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν := by
  intro ν hProb hν a
  let _ := hProb
  let T (n : ℕ) (p : Four) := (b n ^ 2)⁻¹ • (p - C n)
  have hT (n : ℕ) : Measurable (T n) := by dsimp [T]; fun_prop
  let μ (n : ℕ) := (x.C.charge.law (v n)).map (T n)
  let xs := chargeMonomialWord a
  obtain ⟨hInt,hWick⟩ := chargeGaussian_word_wick S c r (chargeGaussian_label_valid c hr he) hν xs
  have hBranch {l : Filter ℕ} (p : ℕ → ℂ) (hp : ∀ n, ‖p n‖ = 1)
      (h : FittedClockWickComparison r b C (fun n => p n • v n) l) :
      (∀ᶠ n in l, Integrable (chargeWord xs) (μ n)) ∧
        Tendsto (fun n => ∫ z, chargeWord xs z ∂μ n) l (𝓝 (∫ z, chargeWord xs z ∂ν)) := by
    obtain ⟨cov,hCov,hWords⟩ := h
    obtain ⟨E,hE,hWord⟩ := hWords xs
    obtain ⟨hInt,hMoment⟩ :=
      chargeWord_tendsto_of_wick x.C.charge hT (fun n => p n • v n) hCov xs hE hWord
    simp only [(fun n => spectral_law_unit_phase x.C.charge (v n) (hp n))] at hInt hMoment
    rw [← hWick] at hMoment
    exact ⟨hInt, by simpa only [μ, Complex.ofReal_re, Function.comp_def] using
      (Complex.continuous_re.tendsto _).comp hMoment⟩
  have h₁ := hBranch α hα hSmall
  have h₂ := hBranch β hβ hLarge
  have hEventually : ∀ᶠ n in atTop, Integrable (chargeWord xs) (μ n) := by
    filter_upwards [eventually_inf_principal.mp h₁.1, eventually_inf_principal.mp h₂.1]
      with n h₁ h₂
    by_cases hn : |b n| ≤ (L n)^(-(1/8 : ℝ))
    · exact h₁ hn
    · exact h₂ hn
  have hMoment := tendsto_of_clock_branches _ h₁.2 h₂.2
  have hSymbol : chargeWord xs = chargeMonomial a := funext (chargeWord_monomial a)
  change Integrable (chargeMonomial a) ν ∧
    (∀ᶠ n in atTop, Integrable (chargeMonomial a) (μ n)) ∧
    Tendsto (fun n => ∫ p, chargeMonomial a p ∂μ n) atTop (𝓝 (∫ p, chargeMonomial a p ∂ν))
  simpa only [hSymbol] using And.intro hInt (And.intro hEventually hMoment)

end QG.Scalar.Dynamics.Radiation
