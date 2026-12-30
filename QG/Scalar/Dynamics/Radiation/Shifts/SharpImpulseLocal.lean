import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulse
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberExterior

/-! Exact locality of the signed cut impulse on a scaled annular label. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private shift_preserves_zeros shearKick_commutes_of_support
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private scaled_annular_label from QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentStrengthPrice
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private reached_localKick_exterior_phase
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberExterior

variable {H : Hilbert} {c : Constants}

/-- The physical annulus of the contracted Wick kernel and the displacement. -/
def impulseAnnulus (δ R L : ℝ) : Set Space3 :=
  {k | δ / (2*L*rareReturn_annularLog δ L) ≤ ‖k‖ ∧
    ‖k‖ ≤ 2*(1+R)*rareReturn_annularLog δ L/L}

theorem impulseAnnulus_measurable (δ R L : ℝ) : MeasurableSet (impulseAnnulus δ R L) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)

theorem impulseAnnulus_contains {δ R L : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (hL : 0 < L) :
    {k : Space3 | δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L} ⊆ impulseAnnulus δ R L := by
  let ℓ := rareReturn_annularLog δ L
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hℓ₀ := zero_lt_one.trans_le hℓ
  intro k hk
  change δ/(2*L*ℓ) ≤ ‖k‖ ∧ ‖k‖ ≤ 2*(1+R)*ℓ/L
  refine ⟨?_, ?_⟩
  · exact (div_le_div_of_nonneg_left hδ.le hL (by nlinarith)).trans hk.1
  · exact hk.2.trans (div_le_div_of_nonneg_right (by nlinarith) hL.le)

/-- The annulus of the actual cutoff is contained in the physical
logarithmic enlargement, with constants independent of the scale. -/
theorem impulseAnnulus_log_enlargement {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∃ c₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∀ L ≥ (1 : ℝ),
      impulseAnnulus δ R L ⊆
        {k | c₀/(L*(1+Real.log L)) ≤ ‖k‖ ∧ ‖k‖ ≤ C₀*(1+Real.log L)/L} := by
  let a := 3+2/δ
  let K := 1+Real.log a
  have ha : 1 ≤ a := by dsimp [a]; linarith [show 0 ≤ 2/δ by positivity]
  have hK : 1 ≤ K := le_add_of_nonneg_right (Real.log_nonneg ha)
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨δ/(2*K), by positivity, 2*(1+R)*K, by positivity, fun L hL k hk => ?_⟩
  have hL₀ := zero_lt_one.trans_le hL
  have hLog := Real.log_nonneg hL
  let e := 2+(1+2/δ)*L
  have he : 1 ≤ e := by dsimp [e]; nlinarith [mul_nonneg (show 0 ≤ 2/δ by positivity) hL₀.le]
  have hLogE : Real.log e ≤ Real.log a + Real.log L := by
    rw [← Real.log_mul (zero_lt_one.trans_le ha).ne' hL₀.ne']
    apply Real.log_le_log (zero_lt_one.trans_le he)
    dsimp [e, a]
    linarith
  have hℓ : rareReturn_annularLog δ L ≤ K*(1+Real.log L) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le hK (by linarith)
    · change Real.sqrt (Real.log e) ≤ _
      have hsqrt : Real.sqrt (Real.log e) ≤ 1+Real.log e := by
        apply (Real.sqrt_le_iff).mpr
        exact ⟨by linarith [Real.log_nonneg he], by nlinarith [Real.log_nonneg he]⟩
      apply hsqrt.trans (show 1+Real.log e ≤ _ from ?_)
      calc
        1+Real.log e ≤ K+Real.log L := by dsimp [K]; linarith
        _ ≤ K*(1+Real.log L) := by nlinarith
  change δ/(2*L*rareReturn_annularLog δ L) ≤ ‖k‖ ∧
    ‖k‖ ≤ 2*(1+R)*rareReturn_annularLog δ L/L at hk
  refine ⟨?_, ?_⟩
  · refine (show (δ/(2*K))/(L*(1+Real.log L)) ≤ _ from ?_).trans hk.1
    rw [div_div, show 2*K*(L*(1+Real.log L)) = 2*L*(K*(1+Real.log L)) by ring]
    exact div_le_div_of_nonneg_left hδ.le
      (mul_pos (by positivity) (zero_lt_one.trans_le (le_max_left _ _)))
      (mul_le_mul_of_nonneg_left hℓ (by positivity))
  · refine hk.2.trans (div_le_div_of_nonneg_right ?_ hL₀.le)
    rw [mul_assoc (2*(1+R)) K]
    exact mul_le_mul_of_nonneg_left hℓ (by positivity)

/-- The actual signed cut impulse commutes with every ordinary Weyl
displacement supported on the exterior of the physical annulus. -/
theorem impulse_exterior_displacement (a : Shear c) (S : Sectors H) (B : WhiteBasis)
    {δ R L : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hBand : ∀ k, ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0) (t : ℝ)
    {u : Amp} (hu : Amplitude u) (huV : ∀ᵐ k ∂volume, k ∈ impulseAnnulus δ R L → u k = 0)
    (v : H.E) :
    a.W S B (dilate L ((L*t) • f)) (S.displacement u v) =
      S.displacement u (a.W S B (dilate L ((L*t) • f)) v) := by
  let g := dilate L ((L*t) • f)
  let V := impulseAnnulus δ R L
  have hg : Amplitude g := dilate_valid hL (line_valid hf _)
  obtain ⟨_, hgBand, _⟩ := scaled_annular_label hL (line_valid hf t)
    (fun k hk => by simp [hBand k hk]) (show normAmp (t • f) ≤ normAmp (t • f) from le_rfl)
  have hgEq : g = L • dilate L (t • f) := by
    change dilate L (((L*t : ℝ) : ℂ) • f) = (L : ℂ) • dilate L ((t : ℂ) • f)
    rw [Complex.ofReal_mul, ← smul_smul, dilate_smul_amp]
  have hgBand' (k : Space3) (hk : ¬ (δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L)) : g k = 0 :=
    hgEq ▸ hgBand k hk
  have hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0 := ae_of_all _ fun k hk =>
    hgBand' k fun hk' => hk (impulseAnnulus_contains hδ hR hL hk')
  have hSym (k : Space3) : -k ∈ V ↔ k ∈ V := by simp [V, impulseAnnulus, norm_neg]
  obtain ⟨_, _, hContract⟩ := rareReturn_annular_linear_contraction a hδ hR
  have hZero := (hContract hL (shift g) B (shift_support hg hgBand')).2
  exact shearKick_commutes_of_support hg hu hgV huV
    (fun z => (a.swap₂ _ _ _).trans (hZero z _ (shift_preserves_zeros hu hSym huV))) v

private theorem impulse_adjoint_exterior_displacement {V : Set Space3} (S : Sectors H)
    (U : Unitary H H)
    (hU : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      U (S.displacement f v) = S.displacement f (U v))
    (f : Amp) (hf : Amplitude f) (hfV : ∀ᵐ k ∂volume, k ∈ V → f k = 0) (v : H.E) :
    U.symm (S.displacement f v) = S.displacement f (U.symm v) := by
  apply U.injective
  rw [U.apply_symm_apply, hU f hf hfV, U.apply_symm_apply]

/-- A unitary local to the annulus commutes with the exterior additive
characteristic operators on all incident columns. -/
theorem impulse_exterior_phase (a : Shear c) (S : Sectors H) (B : WhiteBasis)
    {δ R L : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hBand : ∀ k, ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0) (t : ℝ)
    {w : Space3 → ℝ} (hw : Measurable w) (hwV : ∀ k ∈ impulseAnnulus δ R L, w k = 0)
    (s : ℝ) (v : H.E) :
    let E := (sharpAdditiveObservable w hw).spectral S
    let U := a.W S B (dilate L ((L*t) • f))
    E.bounded (wave s) (U v) = U (E.bounded (wave s) v) ∧
      E.bounded (wave s) (U.symm v) = U.symm (E.bounded (wave s) v) := by
  intro E U
  have hU (u : Amp) (hu : Amplitude u)
      (huV : ∀ᵐ k ∂volume, k ∈ impulseAnnulus δ R L → u k = 0) (z : H.E) :
      U (S.displacement u z) = S.displacement u (U z) :=
    impulse_exterior_displacement a S B hδ hR hL hf hBand t hu huV z
  refine ⟨?_, ?_⟩
  · exact reached_localKick_exterior_phase S (impulseAnnulus_measurable δ R L) hw hwV U hU s v
  · exact reached_localKick_exterior_phase S (impulseAnnulus_measurable δ R L) hw hwV U.symm
      (impulse_adjoint_exterior_displacement S U hU) s v

theorem impulse_law_of_phase {E : Spectrum H} (U : Unitary H H)
    (hU : ∀ s v, E.bounded (wave s) (U v) = U (E.bounded (wave s) v)) (v : H.E) :
    E.law (U v) = E.law v := by
  let := E.finite (U v)
  let := E.finite v
  apply Measure.ext_of_charFun
  funext s
  simp only [← waveChar, ← boundedDiag _ (waveBB s)]
  rw [hU s v, U.inner_map_map]

theorem impulse_bounded_of_law {X : Type} [MeasurableSpace X] (E : Spectral H X)
    (U : Unitary H H) (hU : ∀ v, E.law (U v) = E.law v)
    {g : X → ℂ} (hg : IsBoundedBorel g) (v : H.E) :
    E.bounded g (U v) = U (E.bounded g v) := by
  have he : (unitaryOp U.symm).comp ((E.bounded g).comp (unitaryOp U)) = E.bounded g := by
    apply operatorDiag
    intro z
    change ⟪z, U.symm (E.bounded g (U z))⟫_ℂ = _
    rw [← U.inner_map_map z, U.apply_symm_apply, boundedDiag E hg, boundedDiag E hg, hU z]
  exact U.symm_apply_eq.mp (DFunLike.congr_fun he v)

/-- Every Borel additive exterior event is fixed, including the full
exterior energy and the occupation count of each measurable exterior region. -/
theorem impulse_exterior_event (a : Shear c) (S : Sectors H) (B : WhiteBasis)
    {δ R L : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hBand : ∀ k, ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0) (t : ℝ)
    {w : Space3 → ℝ} (hw : Measurable w) (hwV : ∀ k ∈ impulseAnnulus δ R L, w k = 0)
    {J : Set ℝ} (hJ : MeasurableSet J) (v : H.E) :
    let E := (sharpAdditiveObservable w hw).spectral S
    let U := a.W S B (dilate L ((L*t) • f))
    E.P J (U v) = U (E.P J v) ∧ E.P J (U.symm v) = U.symm (E.P J v) := by
  intro E U
  rw [← boundedInd _ hJ]
  exact ⟨impulse_bounded_of_law E U
      (impulse_law_of_phase U fun s z =>
        (impulse_exterior_phase a S B hδ hR hL hf hBand t hw hwV s z).1) (indBB hJ) v,
    impulse_bounded_of_law E U.symm
      (impulse_law_of_phase U.symm fun s z =>
        (impulse_exterior_phase a S B hδ hR hL hf hBand t hw hwV s z).2) (indBB hJ) v⟩

end QG.Scalar.Dynamics.Radiation
