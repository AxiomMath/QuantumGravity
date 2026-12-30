import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationExterior
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCountDilation

/-! The laboratory exterior cuts and the annular count multiplier
transport through the physical Fock dilation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Recognition
open QG.Scalar.Binding.PressureFillingDilation (momentumDilation dilation_wave)

theorem exteriorWeight_rescaled_measurable {f : Space3 → ℝ} (hf : Measurable f) (r : ℝ) :
    Measurable (fun k : Space3 => f (r⁻¹ • k)) :=
  hf.comp (measurable_const_smul r⁻¹)

variable {c : Constants} (x : Realized c)

section Exterior

variable {f : Space3 → ℝ} (hf : Measurable f) (b : ℝ)

/-- The inverse Fock dilation pulls back the exterior weight by the
inverse momentum scale on every sector. -/
theorem exteriorCut_scaling_symm {r : ℝ} (hr : 0 < r) (v : x.H.E) :
    exteriorCut x (exteriorWeight_rescaled_measurable hf r) b ((x.F.scaling r).symm v) =
      (x.F.scaling r).symm (exteriorCut x hf b v) := by
  apply wave_extensionality x.F
  intro n
  let S := momentumDilation x r
  let B := exteriorCut x hf b
  let Br := exteriorCut x (exteriorWeight_rescaled_measurable hf r) b
  have hmeas := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) (inv_ne_zero hr.ne')
  change x.F.wave n (Br (S v)) =ᵐ[volume] x.F.wave n (S (B v))
  filter_upwards [hmeas.ae (exteriorCut_wave x hf b n v),
    exteriorCut_wave x (exteriorWeight_rescaled_measurable hf r) b n (S v),
    dilation_wave x hr n v, dilation_wave x hr n (B v)] with k hk hCut hV hB
  change x.F.wave n (B v) (r⁻¹ • k) =
    (if r⁻¹ • k ∈ exterior f b n then x.F.wave n v (r⁻¹ • k) else 0) at hk
  have he : k ∈ exterior (fun p : Space3 => f (r⁻¹ • p)) b n ↔
      r⁻¹ • k ∈ exterior f b n := by
    simp only [exterior, mem_ofPred_eq, Pi.smul_apply]
  rw [hCut, he]
  by_cases hm : r⁻¹ • k ∈ exterior f b n
  · rw [ite_eq_left hm] at hk ⊢
    funext σ
    rw [hV σ, hB σ, hk]
  · rw [ite_eq_right hm] at hk ⊢
    funext σ
    rw [hB σ, hk, Pi.zero_apply, smul_zero]

/-- Conjugating the row transports commutation with the rescaled cut
back to commutation with the laboratory exterior cut. -/
theorem carry_commutes_exteriorCut {r : ℝ} (hr : 0 < r) {T : Op x.H}
    (hT : Commute T (exteriorCut x (exteriorWeight_rescaled_measurable hf r) b)) :
    Commute (carry (x.F.scaling r) T) (exteriorCut x hf b) := by
  ext v : 1
  let S := x.F.scaling r
  let B := exteriorCut x hf b
  let Br := exteriorCut x (exteriorWeight_rescaled_measurable hf r) b
  change carry S T (B v) = B (carry S T v)
  apply S.symm.injective
  have h (u : x.H.E) : Br (S.symm u) = S.symm (B u) :=
    exteriorCut_scaling_symm x hf b hr u
  rw [← h, carryApply, carryApply, S.symm_apply_apply, S.symm_apply_apply, ← h]
  exact DFunLike.congr_fun hT.eq (S.symm v)

end Exterior

/-- The number window sees precisely the laboratory legs whose scaled
momenta lie in the normalized annulus. -/
theorem carry_trialAnnularCountWindow_wave {V : Set Space3} (hV : MeasurableSet V)
    (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1) {r : ℝ} (hr : 0 < r) (n : ℕ) (v : x.H.E) :
    x.F.wave n (carry (x.F.scaling r) (trialAnnularCountWindow x.F hV f r) v) =ᵐ[volume]
      fun k => (f (((trialActiveLegs ((fun z => r • z) ⁻¹' V) k).card : ℝ) / r^2) : ℂ) •
        x.F.wave n v k := by
  let S := momentumDilation x r
  let W := trialAnnularCountWindow x.F hV f r
  let u := carry (x.F.scaling r) W v
  have hu : S u = W (S v) := by
    dsimp only [S, u, momentumDilation]
    rw [carryApply, LinearIsometryEquiv.symm_apply_apply]
  let a : ℂ := ((r⁻¹ ^ (3 / 2 : ℝ) : ℝ) : ℂ) ^ n
  have ha : a ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (inv_pos.mpr hr) _).ne')
  have hmeas := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) hr.ne'
  change x.F.wave n u =ᵐ[volume] _
  filter_upwards [hmeas.ae (trialAnnularCountWindow_wave x.F hV f r hf n (S v)),
    hmeas.ae (dilation_wave x hr n v), hmeas.ae (dilation_wave x hr n u)] with k hWin hV' hU'
  change x.F.wave n (W (S v)) (r • k) =
    (f (((trialActiveLegs V (r • k)).card : ℝ) / r^2) : ℂ) • x.F.wave n (S v) (r • k) at hWin
  change ∀ σ, x.F.wave n (S v) (r • k) σ = a • x.F.wave n v (r⁻¹ • (r • k)) σ at hV'
  change ∀ σ, x.F.wave n (S u) (r • k) σ = a • x.F.wave n u (r⁻¹ • (r • k)) σ at hU'
  simp only [inv_smul_smul₀ hr.ne'] at hV' hU'
  have hLegs : trialActiveLegs V (r • k) = trialActiveLegs ((fun z => r • z) ⁻¹' V) k := by
    simp only [trialActiveLegs, Pi.smul_apply, mem_preimage]
  rw [← hLegs]
  funext σ
  apply mul_left_cancel₀ ha
  calc
    a * x.F.wave n u k σ = x.F.wave n (S u) (r • k) σ := (hU' σ).symm
    _ = (f (((trialActiveLegs V (r • k)).card : ℝ) / r^2) : ℂ) * x.F.wave n (S v) (r • k) σ := by
      rw [hu]
      exact congrFun hWin σ
    _ = _ := by
      rw [hV' σ]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

variable {V : Set Space3} (hV : MeasurableSet V)
variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)
variable (w : ℝ → ℝ) (hw : ∀ y, |w y| ≤ 1)

include hw in
/-- A band condition on the laboratory radii of the changed legs
preserves both exterior cuts for the carried paired row. -/
theorem carriedPairedRow_exterior_band (D : ℕ) (E N : ℝ)
    (hBand : ∀ d e {z}, K d e z ≠ 0 →
      (∀ i, ‖r⁻¹ • z.1 i‖ ∈ Icc ((2 : ℝ)^D)⁻¹ 1) ∧
      (∀ i, ‖r⁻¹ • z.2 i‖ ∈ Icc ((2 : ℝ)^D)⁻¹ 1)) :
    let T := carry (x.F.scaling r) (trialPairedWindowedFockRow x hV hR hmK hC hK hr hL w)
    Commute T (exteriorCut x (hardEnergy_measurable c) E) ∧
      Commute T (exteriorCut x (softCount_measurable D) N) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  constructor
  · apply carry_commutes_exteriorCut x (hardEnergy_measurable c) E hr₀
    apply trialPairedWindowedFockRow_exterior x
      (exteriorWeight_rescaled_measurable (hardEnergy_measurable c) r) E hV hR hmK hC hK hr hL w hw
    intro d e z hz
    obtain ⟨h₁, h₂⟩ := hBand d e hz
    exact ⟨fun i => ite_eq_right (not_lt.mpr (h₁ i).2), fun i => ite_eq_right (not_lt.mpr (h₂ i).2)⟩
  · apply carry_commutes_exteriorCut x (softCount_measurable D) N hr₀
    apply trialPairedWindowedFockRow_exterior x
      (exteriorWeight_rescaled_measurable (softCount_measurable D) r) N hV hR hmK hC hK hr hL w hw
    intro d e z hz
    obtain ⟨h₁, h₂⟩ := hBand d e hz
    exact ⟨fun i => ite_eq_right (not_lt.mpr (h₁ i).1), fun i => ite_eq_right (not_lt.mpr (h₂ i).1)⟩

end QG.Scalar.Scattering.ParticleCalibration
