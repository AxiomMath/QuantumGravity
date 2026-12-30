import QG.Scalar.Measurements.Survey.Apparatus.PilotPriceEnergy

/-! The original common-fraction mixture as a normalized field state. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Interval ComplexConjugate

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Recognition Witness
open ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotTree (histories)
open private vectorMoment prior_squares from QG.Scalar.Measurements.Survey.Apparatus.PilotPriceChronology
open private sectorMean sectorMean_le_full from QG.Scalar.Measurements.Survey.Apparatus.PilotPriceEnergy
open private sectorUnitary from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrant
open private pullOp_eq_oneKraus oneKraus_comp_mul from QG.Scalar.Measurements.Survey.Apparatus.NativePilotBranches

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem scaledVectorLaw {K : Hilbert} (A : Spectrum K) (v : K.E) (s : ℝ) :
    A.law ((s : ℂ) • v) = ENNReal.ofReal (s ^ 2) • A.law v := by
  let := A.finite v
  let := A.finite ((s : ℂ) • v)
  let : IsFiniteMeasure (ENNReal.ofReal (s ^ 2) • A.law v) :=
    Measure.smul_finite (A.law v) ENNReal.ofReal_ne_top
  apply finiteMeasureExt
  intro D hD
  rw [A.mass _ _ hD, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), ← measureReal_def, A.mass _ _ hD,
    map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem spectral_projection_reading {K : Hilbert} (A : Spectrum K)
    {D : Set ℝ} (hD : MeasurableSet D) (v : K.E) :
    (⟪v, A.P D v⟫_ℂ).re = ‖A.P D v‖ ^ 2 := by
  change (⟪v, (fromSpectral A).P D v⟫_ℂ).re = ‖A.P D v‖ ^ 2
  rw [← (fromSpectral A).self hD, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  rfl

private theorem column_projection_mass {K : Hilbert} (ρ : State K) (A : Spectrum K)
    (V : Op K) {D : Set ℝ} (hD : MeasurableSet D) :
    (Measure.sum fun n => A.law (V (ρ.vec n))) D =
      ENNReal.ofReal (ρ.read (oneKraus V (A.P D))).re := by
  have h (v : K.E) : A.law v D = ENNReal.ofReal (‖A.P D v‖ ^ 2) := by
    let := A.finite v
    rw [← A.mass v D hD, ofReal_measureReal (measure_ne_top _ _)]
  have hs := Complex.hasSum_re (sandwichSum ρ V (A.P D))
  simp only [spectral_projection_reading A hD] at hs
  rw [Measure.sum_apply _ hD]
  simp_rw [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]
  rfl

private theorem finiteColumn_state {K : Hilbert} {J : Type} [Fintype J]
    (V : J → Op K) (mass : ∀ v, ∑ j, ‖V j v‖ ^ 2 = ‖v‖ ^ 2) (ρ : State K) (A : Spectrum K) :
    ∃ σ : State K, (∀ B, σ.read B = ∑ j, ρ.read (oneKraus (V j) B)) ∧
      stateLaw σ A = ∑ j, Measure.sum (fun n => A.law (V j (ρ.vec n))) := by
  have summable (v : K.E) : Summable fun j => ‖V j v‖ ^ 2 := (hasSum_fintype _).summable
  have bounded (v : K.E) : (∑' j, ‖V j v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
    rw [tsum_fintype, mass]
  let W := stack V summable bounded
  let M := dilation W (stackBound V summable bounded)
  have pull (B : Op K) : M.pull B = ∑ j, oneKraus (V j) B := by
    apply operatorDiag
    intro v
    change ⟪v, dilatedPull W B v⟫_ℂ = _
    rw [← (dilatedPair W B v v).tsum_eq, tsum_fintype, sum_apply, inner_sum]
    exact Finset.sum_congr rfl fun j _ => (sandwichEntry (V j) B v v).symm
  let F : Channel K K := {
    M with
    total := by
      rw [pull]
      apply operatorDiag
      intro v
      simp only [sum_apply, inner_sum, one_apply_eq_self, oneKraus,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      exact_mod_cast mass v }
  obtain ⟨σ, hσ⟩ := channelState F ρ
  have hRead (B : Op K) : σ.read B = ∑ j, ρ.read (oneKraus (V j) B) := by
    rw [← hσ, show F.pull B = M.pull B from rfl, pull]
    exact map_sum (readFunctional ρ) _ _
  refine ⟨σ, hRead, ?_⟩
  ext D hD
  rw [Measure.finsetSum_apply, ← ofReal_measureReal (measure_ne_top (stateLaw σ A) D)]
  have he := congrArg Complex.re (hRead (A.P D))
  rw [readProjection σ A hD, Complex.ofReal_re, Complex.re_sum] at he
  have hNonneg (j : J) : 0 ≤ (ρ.read (oneKraus (V j) (A.P D))).re := by
    have hs := Complex.hasSum_re (sandwichSum ρ (V j) (A.P D))
    simp only [spectral_projection_reading A hD] at hs
    exact hs.nonneg fun _ => sq_nonneg _
  rw [he, ENNReal.ofReal_sum_of_nonneg (fun j _ => hNonneg j)]
  exact Finset.sum_congr rfl fun j _ => (column_projection_mass ρ A (V j) hD).symm

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}

private abbrev PhaseBranch (T : PilotPlan w P N L C) (i : Fin 6) :=
  Σ r : ↥(histories T i.val), Fin (T.arms i r.val).P

private def mixtureColumn (T : PilotPlan w P N L C) (i : Fin 6) (time : Record → ℝ)
    (rj : PhaseBranch T i) : Op x.H :=
  ((T.arms i rj.1.val).weights rj.2 : ℂ) •
    (unitaryOp (sectorUnitary T i rj.1.val rj.2 (time rj.1.val)) * T.prior rj.1.val i)

private theorem mixtureColumn_norm (i : Fin 6) (time : Record → ℝ) (v : x.H.E) :
    ∑ rj, ‖mixtureColumn T i time rj v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [Fintype.sum_sigma]
  simp only [mixtureColumn, smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_apply_eq_comp, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map, mul_pow, sq_abs,
    ← Finset.sum_mul, fun r : ↥(histories T i.val) => (T.arms i r.val).normalized.1, one_mul]
  exact prior_squares i.val i.isLt v

private theorem sector_read_eq (ρ : State x.H) (i : Fin 6) (r : Record)
    (j : Fin (T.arms i r).P) (t : ℝ) (B : Op x.H) :
    ρ.read (pilotPowerPrefix T i r j t B) =
      ∑' n, ⟪sectorUnitary T i r j t (T.prior r i (ρ.vec n)),
        B (sectorUnitary T i r j t (T.prior r i (ρ.vec n)))⟫_ℂ := by
  unfold pilotPowerPrefix
  rw [pullOp_eq_oneKraus, oneKraus_comp_mul]
  exact (sandwichSum ρ _ B).tsum_eq.symm

private theorem mixtureColumn_read (ρ : State x.H) (i : Fin 6) (time : Record → ℝ)
    (rj : PhaseBranch T i) (B : Op x.H) :
    ρ.read (oneKraus (mixtureColumn T i time rj) B) =
      (T.arms i rj.1.val).weights rj.2 ^ 2 • ρ.read (pilotPowerPrefix T i rj.1.val rj.2 (time rj.1.val) B) := by
  change ρ.read (sandwich (mixtureColumn T i time rj) B) = _
  rw [← (sandwichSum ρ (mixtureColumn T i time rj) B).tsum_eq,
    sector_read_eq, Complex.real_smul, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [mixtureColumn, smul_apply, mul_apply_eq_comp, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.ofReal_pow, unitaryOp,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  ring

/-- The sum over the original padded histories and phase sectors is a
normalized state with the exact mixture readings and free first moment. -/
theorem pilotMixture_exists (ρ : State x.H) (i : Fin 6) (time : Record → ℝ) :
    ∃ σ : State x.H, σ.mean x.D.energy = sectorMean T ρ i time ∧
      ∀ A, σ.read A = ∑ r ∈ T.records.image (fun r => prefixRecord r i),
        ∑ j, (T.arms i r).weights j ^ 2 • ρ.read (pilotPowerPrefix T i r j (time r) A) := by
  obtain ⟨σ, hRead, hLaw⟩ := finiteColumn_state (mixtureColumn T i time)
    (mixtureColumn_norm i time) ρ x.D.energy
  refine ⟨σ, ?_, fun A => ?_⟩
  · rw [trueMean, hLaw, lintegral_finsetSum_measure, Fintype.sum_sigma]
    simp only [sectorMean, lintegral_sum_measure]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    simp only [mixtureColumn, smul_apply, mul_apply_eq_comp, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    simp_rw [vectorMoment, scaledVectorLaw, lintegral_smul_measure, smul_eq_mul, ENNReal.tsum_mul_left]
  · rw [hRead, Fintype.sum_sigma]
    simp only [mixtureColumn_read]
    exact Finset.sum_coe_sort (histories T i.val) (fun r : Record =>
      ∑ j, (T.arms i r).weights j ^ 2 • ρ.read (pilotPowerPrefix T i r j (time r) A))

end QG.Scalar.Laboratory.NativePilotAdmission
