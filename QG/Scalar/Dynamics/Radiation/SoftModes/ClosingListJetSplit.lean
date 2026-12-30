import QG.Scalar.Fields.Returns.Laws.RadiationAssembly
import QG.Scalar.Fields.Returns.Laws.Many

/-! Assembly of the divergent-count exit along the two strength regimes. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The large-count charge and moment inputs on a set of incident vectors. -/
def LargeExitOn (w : Field x) (d : History) (r : Amp) (L b : ℕ → ℝ)
    (V : Set x.H.E) : Prop :=
  (∀ v ∈ V, LargeCharge w d r L b v) ∧
    ∃ C : ℕ → Four, ∀ ν : Measure Four, IsProbabilityMeasure ν →
      (∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) →
      ChargeMomentConvergence (fun n => (exitLaw w d (L n) (b n)).map
        (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν

/-- The large-count charge and moment inputs of the radiation assembly. -/
def LargeExit (w : Field x) (d : History) (r : Amp) (L b : ℕ → ℝ) : Prop :=
  LargeExitOn w d r L b (x.F.energy.power (5/3)).domain

private theorem inverse_subpower_of_no_frequent_small {L b : ℕ → ℝ}
    (hL : Tendsto L atTop atTop)
    (h : ¬ ∃ a : ℕ, 128 ≤ a ∧ (∃ᶠ n in atTop, |b n| ≤ (L n)^(-(16 : ℝ)/a))) :
    subpower atTop L (fun n => |b n|⁻¹) 0 := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (16/ε)
  let a := max 128 m
  have ha : 128 ≤ a := le_max_left _ _
  have haPos : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hma : (m : ℝ) ≤ a := by exact_mod_cast le_max_right 128 m
  have hExp : (16 : ℝ)/a ≤ ε := by
    apply (div_le_iff₀ haPos).mpr
    rw [mul_comm ε]
    exact (div_lt_iff₀ hε).mp (hm.trans_le hma) |>.le
  have hLarge : ∀ᶠ n in atTop, (L n)^(-(16 : ℝ)/a) < |b n| :=
    (not_frequently.mp (fun hsmall => h ⟨a,ha,hsmall⟩)).mono fun _ hn => lt_of_not_ge hn
  filter_upwards [hL.eventually_ge_atTop 1,hLarge] with n hn hLarge
  have hPos : 0 < (L n)^((16 : ℝ)/a) := by positivity [zero_lt_one.trans_le hn]
  rw [neg_div, Real.rpow_neg (zero_le_one.trans hn)] at hLarge
  have hb : 0 < |b n| := (inv_pos.mpr hPos).trans hLarge
  simp only [zero_add, abs_of_nonneg (inv_nonneg.mpr hb.le)]
  exact ((inv_le_comm₀ hb hPos).mpr hLarge.le).trans
    (Real.rpow_le_rpow_of_exponent_le hn hExp)

/-- Recover one exit with its expectation centre from exits along further
subsequences of every frequent set. -/
theorem largeExitOn_of_extraction (w : Field x) (d : History) (r : Amp) {L b : ℕ → ℝ}
    (V : Set x.H.E)
    (hExtract : ∀ {P : ℕ → Prop}, (∃ᶠ n in atTop, P n) →
      ∃ φ : ℕ → ℕ, (∀ n, P (φ n)) ∧ LargeExitOn w d r (L ∘ φ) (b ∘ φ) V) :
    LargeExitOn w d r L b V := by
  have hEventual {P : ℕ → Prop}
      (hP : ∀ φ : ℕ → ℕ, LargeExitOn w d r (L ∘ φ) (b ∘ φ) V → ∀ᶠ n in atTop, P (φ n)) :
      ∀ᶠ n in atTop, P n := by
    by_contra hbad
    obtain ⟨φ, hφbad, hφ⟩ := hExtract (not_eventually.mp hbad)
    obtain ⟨n, hn⟩ := (hP φ hφ).exists
    exact hφbad n hn
  let C (n : ℕ) : Four := ∫ p, p ∂exitLaw w d (L n) (b n)
  refine ⟨?_, C, ?_⟩
  · intro v hv ε hε
    exact hEventual fun _ hφ => hφ.1 v hv ε hε
  intro ν hν hGauss
  let _ : IsProbabilityMeasure ν := hν
  let μ (n : ℕ) : Measure Four :=
    (exitLaw w d (L n) (b n)).map (fun p => (b n ^ 2)⁻¹ • (p - C n))
  have hMoment (φ : ℕ → ℕ) (hφ : LargeExitOn w d r (L ∘ φ) (b ∘ φ) V) :
      ChargeMomentConvergence (μ ∘ φ) ν := by
    obtain ⟨Cφ, hCφ⟩ := hφ.2
    exact (weakMoments_recentred (fun n => exitLaw_probability w d (L (φ n)) (b (φ n)))
      c r hGauss (b ∘ φ) Cφ (hCφ ν hν hGauss)).2
  intro a
  let f (p : Four) : ℝ := ∏ i, at4 p i ^ a i
  obtain ⟨φ, _, hφ⟩ := hExtract (P := fun _ => True)
    (Eventually.of_forall (fun _ => True.intro)).frequently
  refine ⟨(hMoment φ hφ a).1, hEventual (fun ψ hψ => (hMoment ψ hψ a).2.1), ?_⟩
  apply tendsto_def.mpr
  intro s hs
  exact hEventual (P := fun n => (∫ p, f p ∂μ n) ∈ s)
    (fun ψ hψ => (hMoment ψ hψ a).2.2.eventually hs)

theorem largeExit_of_extraction (w : Field x) (d : History) (r : Amp) {L b : ℕ → ℝ}
    (hExtract : ∀ {P : ℕ → Prop}, (∃ᶠ n in atTop, P n) →
      ∃ φ : ℕ → ℕ, (∀ n, P (φ n)) ∧ LargeExit w d r (L ∘ φ) (b ∘ φ)) :
    LargeExit w d r L b :=
  largeExitOn_of_extraction w d r (x.F.energy.power (5/3)).domain hExtract

/-- The large-count concentration and Gaussian moments on the vacuum exit. -/
def VacuumMany (w : Field x) (d : History) (r : Amp) (L b : ℕ → ℝ) : Prop :=
  LargeCharge w d r L b x.o ∧
    let μ := fun n => exitLaw w d (L n) (b n)
    ((0 < (meanCharge c r).1 ∧ (∀ n, |b n| = L n ^ (-1/4 : ℝ))) →
      Tendsto (fun n => (μ n).real {p | (meanCharge c r).1 / 2 < p.1}) atTop (𝓝 1)) ∧
    ∃ ν, IsProbabilityMeasure ν ∧
      (∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) ∧
      WeakMoments (fun n => (μ n).map (fun p =>
        (b n ^ 2)⁻¹ • (p - ∫ z, z ∂μ n))) ν

theorem vacuumMany_of_exit (w : Field x) (d : History) {e : Canonical.Background x}
    {r : Amp} (hr : Canonical.ReturnWave e d r) {L b : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (h : LargeExitOn w d r L b {x.o}) :
    VacuumMany w d r L b := by
  have hCharge := h.1 x.o (by simp)
  obtain ⟨C, hMoments⟩ := h.2
  obtain ⟨ν, hν, hGauss⟩ := charge_gaussian c hr.1 hr.2.1
  exact ⟨hCharge, fun hCount => many_half_energy w d hL hCount.1 hCount.2 hCharge,
    ν, hν, hGauss, weakMoments_recentred (fun n => exitLaw_probability w d (L n) (b n))
      c r hGauss b C (hMoments ν hν hGauss)⟩

/-- Every frequent set has a further subsequence covered by one of the two
large-count constructions. The expectation provides a centre compatible
with all such subsequences. -/
theorem largeExit_of_split (w : Field x) (d : History) (r : Amp)
    (hp : ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
      ∀ a : ℕ, 128 ≤ a → (∀ᶠ n in atTop, |b n| ≤ (L n)^(-(16 : ℝ)/a)) →
        LargeExit w d r L b)
    (hbroad : ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
      subpower atTop L (fun n => |b n|⁻¹) 0 → LargeExit w d r L b)
    {L b : ℕ → ℝ} (hs : SmallSignal L b)
    (ht : Tendsto (countScale L b) atTop atTop) : LargeExit w d r L b := by
  have hSmall (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
      SmallSignal (L ∘ φ) (b ∘ φ) := ⟨hs.1.comp hφ, hs.2.comp hφ⟩
  have hCount (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
      Tendsto (countScale (L ∘ φ) (b ∘ φ)) atTop atTop := ht.comp hφ
  have hExtract {P : ℕ → Prop} (hP : ∃ᶠ n in atTop, P n) :
      ∃ φ : ℕ → ℕ, (∀ n, P (φ n)) ∧ LargeExit w d r (L ∘ φ) (b ∘ φ) := by
    obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hP
    have hφTop := hφ.tendsto_atTop
    by_cases hSmallFreq : ∃ a : ℕ, 128 ≤ a ∧
        (∃ᶠ n in atTop, |b (φ n)| ≤ (L (φ n))^(-(16 : ℝ)/a))
    · obtain ⟨a, ha, hFreq⟩ := hSmallFreq
      obtain ⟨ψ, hψ, hψSmall⟩ := extraction_of_frequently_atTop hFreq
      have hTop := hφTop.comp hψ.tendsto_atTop
      exact ⟨φ ∘ ψ, fun n => hP (ψ n), hp (hSmall _ hTop) (hCount _ hTop) a ha
        (Eventually.of_forall hψSmall)⟩
    · exact ⟨φ, hP, hbroad (hSmall _ hφTop) (hCount _ hφTop)
        (inverse_subpower_of_no_frequent_small (hs.1.comp hφTop) hSmallFreq)⟩
  exact largeExit_of_extraction w d r hExtract

end QG.Scalar.Dynamics.Radiation
