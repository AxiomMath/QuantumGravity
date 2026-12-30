import QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeNative
import QG.Scalar.Measurements.NullFaces.Operators.FaceOneBodyBand
import Mathlib.LinearAlgebra.Isomorphisms

/-! The actual native Wick columns as a bounded real-linear map in the energy coordinates. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson
open QG.Scalar.Laboratory (faceOneBodyBand faceOneBodyBand_valid faceOneBodyBand_support)
open private signedFreeLogPrice from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeNative
open private signedFree_weight_multiplier weight_ae from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeTrace
open private weightAmp_of_ae_ball from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
open private dilate_add_amp dilate_smul_amp dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

/-- Admissible amplitude classes on the active native band, with no lower frequency cutoff. -/
abbrev SignedFreeNativeBand (b : ℝ) :=
  (faceOneBodyBand {k : Space3 | ‖k‖ ≤ b^2}).restrictScalars ℝ

private theorem band_valid {b : ℝ} (x : SignedFreeNativeBand b) :
    Amplitude (frameRep x) :=
  faceOneBodyBand_valid (⟨x, x.2⟩ : faceOneBodyBand {k : Space3 | ‖k‖ ≤ b^2})

private theorem band_support {b : ℝ} (x : SignedFreeNativeBand b) :
    ∀ᵐ k ∂volume, b^2 < ‖k‖ → frameRep x k = 0 :=
  (faceOneBodyBand_support
    (⟨x, x.2⟩ : faceOneBodyBand {k : Space3 | ‖k‖ ≤ b^2})).mono fun _ hk h =>
      hk (not_le.mpr h)

private def energyAmp (f : Amp) : Amp := weightAmp (fun k => Real.sqrt ‖k‖) f

private theorem energy_valid {b : ℝ} (x : SignedFreeNativeBand b) :
    Amplitude (energyAmp (frameRep x)) :=
  weightAmp_of_ae_ball (band_valid x) (band_support x) (by fun_prop)
    (Real.sqrt_nonneg (b^2)) (fun k hk => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt hk)

private theorem weight_add_apply (w : Space3 → ℝ) (f g : Amp) :
    weightAmp w (f + g) = weightAmp w f + weightAmp w g := by
  funext k i
  simp [weightAmp, smul_eq_mul, mul_add]

private theorem weight_smul_apply (w : Space3 → ℝ) (a : ℂ) (f : Amp) :
    weightAmp w (a • f) = a • weightAmp w f := by
  funext k i
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
  ring

/-- The installed native energy coordinate is the original square-root frequency weight. -/
def signedFreeNativeEnergyRead (b : ℝ) : SignedFreeNativeBand b →ₗ[ℝ] RealFrameAmbient where
  toFun x := ampLp (energyAmp (frameRep x))
  map_add' x y := by
    have he := weight_ae (fun k => Real.sqrt ‖k‖)
      (frameRep_add (x : RealFrameAmbient) y)
    rw [weight_add_apply] at he
    exact (ampLp_congr (energy_valid (x+y)) (amplitude_add (energy_valid x) (energy_valid y)) he).trans
      (ampLp_add (energy_valid x) (energy_valid y))
  map_smul' r x := by
    have he := weight_ae (fun k => Real.sqrt ‖k‖)
      (frameRep_smul (r : ℂ) (x : RealFrameAmbient))
    rw [weight_smul_apply] at he
    exact (ampLp_congr (energy_valid (r • x)) (amplitude_smul (r : ℂ) (energy_valid x)) he).trans
      (ampLp_smul (r : ℂ) (energy_valid x))

theorem signedFreeNativeEnergyRead_norm {b : ℝ} (x : SignedFreeNativeBand b) :
    ‖signedFreeNativeEnergyRead b x‖ = normAmp (weightAmp (fun k => Real.sqrt ‖k‖) (frameRep x)) :=
  ampLp_norm (energy_valid x)

/-- Energy coordinates with the inherited Lebesgue amplitude norm. -/
abbrev SignedFreeNativeEnergy (b : ℝ) := LinearMap.range (signedFreeNativeEnergyRead b)

/-- The square-summable column space over the original momentum amplitudes. -/
abbrev SignedFreeColumnSpace := lp (fun _ : ℕ => RealFrameAmbient) 2

section Columns

variable {c : Constants} (A : Shear c) (B : WhiteBasis)
  {L : ℝ} (hL : 0 < L) (strength t : ℝ)

private def rawForm (f : Amp) : WickForm :=
  ((A.form (shift (dilate L ((strength : ℂ) • f)))).quadraticPart).pullback (dilationFrame hL)

/-- One physical output column of the centered pullback Wick shear, with the original
taper and the signed scalar strength. -/
def signedFreeNativeColumn (w : Space3 → ℝ) (f : Amp) (i : ℕ) : Amp :=
  weightAmp w ((t : ℂ) • (rawForm A hL strength f).quadraticVelocity
    (Complex.I • configuration (B i)))

private def columnVector (f : Amp) (i : ℕ) : realFrameSpace :=
  (-4 * t : ℝ) • riesz ((rawForm A hL strength f).B (B i))

private theorem column_rep (w : Space3 → ℝ) (f : Amp) (i : ℕ) :
    signedFreeNativeColumn A B hL strength t w f i =ᵐ[volume]
      weightAmp w (configuration (columnVector A B hL strength t f i)) := by
  apply weight_ae
  have he := config_smul t ((-4 : ℝ) • riesz ((rawForm A hL strength f).B (B i)))
  rw [smul_smul, mul_comm t] at he
  filter_upwards [signedFree_velocity_matrix (rawForm A hL strength f) (B i), he]
    with k hk hke
  rw [Pi.smul_apply, hk]
  exact hke.symm

private theorem scaledDilation_add (f g : Amp) :
    dilate L ((strength : ℂ) • (f+g)) =
      dilate L ((strength : ℂ) • f) + dilate L ((strength : ℂ) • g) := by
  rw [smul_add, dilate_add_amp]

private theorem scaledDilation_smul (r : ℝ) (f : Amp) :
    dilate L ((strength : ℂ) • (r : ℂ) • f) =
      (r : ℂ) • dilate L ((strength : ℂ) • f) := by
  rw [smul_comm (strength : ℂ) (r : ℂ), dilate_smul_amp]

private theorem rawForm_pair (f : Amp) (x y : realFrameSpace) :
    (rawForm A hL strength f).B x y =
      3 * A.A (shift (dilate L ((strength : ℂ) • f)))
        (dilationFrame hL x) (dilationFrame hL y) :=
  A.form_B _ _ _

private theorem columnVector_pair (f : Amp) (i : ℕ) (y : realFrameSpace) :
    ⟪columnVector A B hL strength t f i, y⟫_ℝ =
      (-4 * t : ℝ) * (rawForm A hL strength f).B (B i) y :=
  (real_inner_smul_left _ y (-4 * t)).trans
    (congrArg (fun r : ℝ => (-4 * t) * r) (riesz_apply _ y))

private theorem columnVector_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (i : ℕ) :
    columnVector A B hL strength t (f+g) i =
      columnVector A B hL strength t f i + columnVector A B hL strength t g i := by
  have hv := dilate_valid hL (amplitude_smul (strength : ℂ) hf)
  have hw := dilate_valid hL (amplitude_smul (strength : ℂ) hg)
  apply ext_inner_right ℝ
  intro y
  simp only [inner_add_left, columnVector_pair, rawForm_pair,
    scaledDilation_add, shift_add hv hw, map_add, add_apply]
  ring

private theorem columnVector_smul {f : Amp} (hf : Amplitude f) (r : ℝ) (i : ℕ) :
    columnVector A B hL strength t ((r : ℂ) • f) i =
      r • columnVector A B hL strength t f i := by
  have hv := dilate_valid hL (amplitude_smul (strength : ℂ) hf)
  apply ext_inner_right ℝ
  intro y
  rw [real_inner_smul_left (columnVector A B hL strength t f i) y r]
  simp only [columnVector_pair, rawForm_pair, scaledDilation_smul, shift_smul r hv,
    map_smul, smul_apply, smul_eq_mul]
  ring

private theorem columnVector_congr {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (e : f =ᵐ[volume] g) (i : ℕ) :
    columnVector A B hL strength t f i = columnVector A B hL strength t g i := by
  have hv := dilate_valid hL (amplitude_smul (strength : ℂ) hf)
  have hw := dilate_valid hL (amplitude_smul (strength : ℂ) hg)
  have he := shift_congr hv hw (dilate_congr_amp hL (e.const_smul (strength : ℂ)))
  simp only [columnVector, rawForm, he]

theorem signedFreeNativeColumn_congr (w : Space3 → ℝ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (e : f =ᵐ[volume] g) (i : ℕ) :
    signedFreeNativeColumn A B hL strength t w f i =ᵐ[volume]
      signedFreeNativeColumn A B hL strength t w g i := by
  have h := column_rep A B hL strength t w f i
  rw [columnVector_congr A B hL strength t hf hg e i] at h
  exact h.trans (column_rep A B hL strength t w g i).symm

private theorem column_add (w : Space3 → ℝ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (i : ℕ) :
    signedFreeNativeColumn A B hL strength t w (f+g) i =ᵐ[volume]
      signedFreeNativeColumn A B hL strength t w f i +
      signedFreeNativeColumn A B hL strength t w g i := by
  have h := column_rep A B hL strength t w (f+g) i
  rw [columnVector_add A B hL strength t hf hg i] at h
  refine h.trans ((weight_ae w (config_add _ _)).trans ?_)
  rw [weight_add_apply]
  exact ((column_rep A B hL strength t w f i).add
    (column_rep A B hL strength t w g i)).symm

private theorem column_smul (w : Space3 → ℝ) {f : Amp}
    (hf : Amplitude f) (r : ℝ) (i : ℕ) :
    signedFreeNativeColumn A B hL strength t w ((r : ℂ) • f) i =ᵐ[volume]
      (r : ℂ) • signedFreeNativeColumn A B hL strength t w f i := by
  have h := column_rep A B hL strength t w ((r : ℂ) • f) i
  rw [columnVector_smul A B hL strength t hf r i] at h
  refine h.trans ((weight_ae w (config_smul r _)).trans ?_)
  rw [weight_smul_apply]
  exact ((column_rep A B hL strength t w f i).const_smul (r : ℂ)).symm

theorem signedFreeNativeColumn_valid {w : Space3 → ℝ} (hw : Measurable w)
    {M : ℝ} (hM : 0 ≤ M) (hW : ∀ k, |w k| ≤ M) (f : Amp) (i : ℕ) :
    Amplitude (signedFreeNativeColumn A B hL strength t w f i) := by
  have he := column_rep A B hL strength t w f i
  have hv := (signedFree_weight_multiplier hw hM hW (columnVector A B hL strength t f i)).1
  refine ⟨fun a => (hv.1 a).ae_eq (he.symm.mono fun k hk => congrFun hk a), ?_⟩
  filter_upwards [hv.2, he] with k hk he
  exact he.symm ▸ hk

end Columns

private theorem factor_column_bound {X E Y : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : X →ₗ[ℝ] E) (F : X →ₗ[ℝ] Y) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, ‖F x‖ ≤ K * ‖D x‖) :
    ∃ T : LinearMap.range D →L[ℝ] Y, ‖T‖ ≤ K ∧ ∀ x, T (D.rangeRestrict x) = F x := by
  have hk : LinearMap.ker D ≤ LinearMap.ker F := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    apply norm_le_zero_iff.mp
    simpa [hx] using h x
  let T := ((LinearMap.ker D).liftQ F hk).comp D.quotKerEquivRange.symm.toLinearMap
  have hApp (x : X) : T (D.rangeRestrict x) = F x := by
    change (LinearMap.ker D).liftQ F hk
      (D.quotKerEquivRange.symm ⟨D x, LinearMap.mem_range_self D x⟩) = F x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hBound (q : LinearMap.range D) : ‖T q‖ ≤ K * ‖q‖ := by
    obtain ⟨x, rfl⟩ := D.surjective_rangeRestrict q
    rw [hApp]
    exact h x
  let T' := T.mkContinuous K hBound
  exact ⟨T', T.mkContinuous_norm_le hK hBound, hApp⟩

/-- The existing native bound for the free trace with the full covariance
coefficient included. -/
def signedFreeNativeTracePrice (C b L strength t : ℝ) : ℝ :=
  C * t^2 * b^2 * (signedFreeLogPrice b L)^2 * (|strength|/L)^2

/-- Factor the literal Wick columns through native energy coordinates.
The constant and cap are uniform in the installed shear, the white basis and
all native amplitudes in the band. The map retains the full signed columns. -/
theorem signedFreeNativeColumnMap_exists (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (A : Shear c) (B : WhiteBasis)
      {b L : ℝ} (_hb : 1 ≤ b) (hL : 1 ≤ L) (strength t : ℝ)
      {w : Space3 → ℝ} (_hw : Measurable w) (_hW : ∀ k, |w k| ≤ b),
      ∃ T : SignedFreeNativeEnergy b →L[ℝ] SignedFreeColumnSpace,
        ‖T‖^2 ≤ 4 * signedFreeNativeTracePrice C b L strength t ∧
        ∀ (x : SignedFreeNativeBand b) (i : ℕ),
          T ((signedFreeNativeEnergyRead b).rangeRestrict x) i =
            ampLp (signedFreeNativeColumn A B (zero_lt_one.trans_le hL) strength t w
              (frameRep x) i) := by
  obtain ⟨C, hC, hNative⟩ := signedFree_nativeTrace c
  refine ⟨C, hC, fun A B b L hb hL strength t w hw hW => ?_⟩
  let hL₀ : 0 < L := zero_lt_one.trans_le hL
  let E := signedFreeNativeEnergyRead b
  let V (x : SignedFreeNativeBand b) (i : ℕ) :=
    signedFreeNativeColumn A B hL₀ strength t w (frameRep x) i
  let price := signedFreeNativeTracePrice C b L strength t
  have hp : 0 ≤ price := by unfold price signedFreeNativeTracePrice; positivity
  have hPay (x : SignedFreeNativeBand b) :
      (∀ i, Amplitude (V x i)) ∧
      Summable (fun i => (1/4 : ℝ) * normAmp (V x i)^2) ∧
      (∑' i, (1/4 : ℝ) * normAmp (V x i)^2) ≤ price * ‖E x‖^2 := by
    simpa only [E, signedFreeNativeEnergyRead_norm, price, signedFreeNativeTracePrice,
      V, signedFreeNativeColumn, rawForm] using
      hNative A B hb hL strength t (band_valid x) (band_support x) hw hW
  have hSq (x : SignedFreeNativeBand b) (i : ℕ) :
      ‖ampLp (V x i)‖^2 = normAmp (V x i)^2 :=
    congrArg (· ^ 2) (ampLp_norm ((hPay x).1 i))
  have hSummable (x : SignedFreeNativeBand b) :
      Memℓp (fun i => ampLp (V x i)) (2 : ℝ≥0∞) := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    have h : Summable (fun i => normAmp (V x i)^2) := by
      simpa only [← mul_assoc, show (4 : ℝ) * (1/4) = 1 by norm_num, one_mul] using
        (hPay x).2.1.mul_left 4
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact h.congr (fun i => (hSq x i).symm)
  let F : SignedFreeNativeBand b →ₗ[ℝ] SignedFreeColumnSpace :=
    { toFun x := ⟨fun i => ampLp (V x i), hSummable x⟩
      map_add' x y := by
        apply lp.ext
        funext i
        change ampLp (V (x+y) i) = ampLp (V x i) + ampLp (V y i)
        have hxy := signedFreeNativeColumn_congr A B hL₀ strength t w
          (band_valid (x+y)) (amplitude_add (band_valid x) (band_valid y))
          (frameRep_add (x : RealFrameAmbient) y) i
        have he := hxy.trans (column_add A B hL₀ strength t w (band_valid x) (band_valid y) i)
        exact (ampLp_congr ((hPay (x+y)).1 i)
          (amplitude_add ((hPay x).1 i) ((hPay y).1 i)) he).trans
          (ampLp_add ((hPay x).1 i) ((hPay y).1 i))
      map_smul' r x := by
        apply lp.ext
        funext i
        change ampLp (V (r • x) i) = (r : ℂ) • ampLp (V x i)
        have hxy := signedFreeNativeColumn_congr A B hL₀ strength t w
          (band_valid (r • x)) (amplitude_smul (r : ℂ) (band_valid x))
          (frameRep_smul (r : ℂ) (x : RealFrameAmbient)) i
        have he := hxy.trans (column_smul A B hL₀ strength t w (band_valid x) r i)
        exact (ampLp_congr ((hPay (r • x)).1 i)
          (amplitude_smul (r : ℂ) ((hPay x).1 i)) he).trans
          (ampLp_smul (r : ℂ) ((hPay x).1 i)) }
  have hF (x : SignedFreeNativeBand b) : (1/4 : ℝ) * ‖F x‖^2 ≤ price * ‖E x‖^2 := by
    have he : ‖F x‖^2 = ∑' i, ‖ampLp (V x i)‖^2 := by
      calc
        ‖F x‖^2 = ∑' i, ‖F x i‖^2 := by
          simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (F x)
        _ = _ := rfl
    rw [he, ← tsum_mul_left]
    refine Eq.trans_le (tsum_congr fun i => congrArg ((1/4 : ℝ) * ·) (hSq x i)) (hPay x).2.2
  have hBound (x : SignedFreeNativeBand b) : ‖F x‖ ≤ (2 * Real.sqrt price) * ‖E x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hp]
    nlinarith only [hF x]
  obtain ⟨T, hT, hApp⟩ := factor_column_bound E F (by positivity) hBound
  have hT₂ := pow_le_pow_left₀ (norm_nonneg T) hT 2
  rw [mul_pow, Real.sq_sqrt hp] at hT₂
  refine ⟨T, ?_, fun x i => congrArg (fun y : SignedFreeColumnSpace => y i) (hApp x)⟩
  simpa only [show (2 : ℝ)^2 = 4 by norm_num] using hT₂

end QG.Scalar.Fields
