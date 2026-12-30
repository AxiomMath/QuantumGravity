import QG.Scalar.Geometry.Normalization.PriorGaussianPreparedCarrierPowerGraphs
import QG.Scalar.Integration.Calibration.NativeCarrierOccupation

/-! Quantitative input energy graphs for the exact finite-carrier densities. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition Canonical.BH.Calibration QG.Spectral
open QG.Scalar.Geometry.PriorGaussian

private theorem one_add_rpow_le_absMoment {e q : ℝ} (he : 0 ≤ e) {d : ℕ} (hd : 2 * q ≤ (d : ℝ)) :
    (1 + e) ^ (2 * q) ≤ (2 : ℝ) ^ d * (1 + |e| ^ d) := by
  rw [abs_of_nonneg he]
  calc
    _ ≤ (1 + e) ^ (d : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hd
    _ = (1 + e) ^ d := Real.rpow_natCast _ _
    _ ≤ _ := by
      rcases le_total e 1 with he₁ | he₁
      · exact (pow_le_pow_left₀ (by positivity) (show 1 + e ≤ 2 by linarith) d).trans
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg he d)))
      · calc
          _ ≤ (2 * e) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = (2 : ℝ) ^ d * e ^ d := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- An absolute energy moment controls the squared norm of the whole
shifted-power graph on the original normal-state columns. -/
theorem state_power_lp_of_absMoment {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    (ρ : State H) {q C : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C) {d : ℕ} (hd : 2 * q ≤ (d : ℝ))
    (hMoment : (∫⁻ e, ENNReal.ofReal (|e| ^ d) ∂stateLaw ρ E) ≤ ENNReal.ofReal C) :
    ∃ u : lp (fun _ : ℕ => H.E) 2,
      (∀ i, Graph (E.power q) (ρ.vec i) (u i)) ∧ ‖u‖ ^ 2 ≤ (2 : ℝ) ^ d * (1 + C) := by
  let μ := stateLaw ρ E
  let w : ℝ → ℝ := fun e => |e| ^ d
  have hW₀ : 0 ≤ᵐ[μ] w := ae_of_all _ fun e => pow_nonneg (abs_nonneg e) _
  have hW : Integrable w μ :=
    (lintegral_ofReal_ne_top_iff_integrable (by dsimp only [w]; fun_prop) hW₀).mp
      (hMoment.trans_lt ENNReal.ofReal_lt_top).ne
  have hReal : ∫ e, w e ∂μ ≤ C := by
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    rw [ofReal_integral_eq_lintegral_ofReal hW hW₀]
    exact hMoment
  have hPos : ∀ᵐ e ∂μ, 0 ≤ e := by
    change ∀ᵐ e ∂(Measure.sum fun i => E.law (ρ.vec i)), 0 ≤ e
    rw [Measure.ae_sum_iff]
    exact fun i => positiveAE hE _
  have hDom : ∀ᵐ e ∂μ, (1 + e) ^ (2 * q) ≤ (2 : ℝ) ^ d * (1 + w e) :=
    hPos.mono fun _ he => one_add_rpow_le_absMoment he hd
  have hUpper : Integrable (fun e => (2 : ℝ) ^ d * (1 + w e)) μ :=
    ((integrable_const (1 : ℝ)).add hW).const_mul _
  have hI : Integrable (fun e : ℝ => (1 + e) ^ (2 * q)) μ := by
    have hq' : 0 ≤ 2 * q := by positivity
    refine hUpper.mono' (by fun_prop) ?_
    filter_upwards [hPos, hDom] with e he h
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  obtain ⟨hLocal, hSum⟩ := integrable_sum_measure_iff.mp hI
  have hD (i : ℕ) : ρ.vec i ∈ (E.power q).domain := (powerMoment hE q _).mpr (hLocal i)
  let u (i : ℕ) := E.power q ⟨ρ.vec i, hD i⟩
  have hu (i : ℕ) : Graph (E.power q) (ρ.vec i) (u i) := ⟨hD i, rfl⟩
  have huSum : Summable (fun i => ‖u i‖ ^ 2) := by
    refine hSum.congr fun i => ?_
    rw [powerNorm hE (hu i)]
    apply integral_congr_ae
    exact (positiveAE hE (ρ.vec i)).mono fun _ he => Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)
  let v : lp (fun _ : ℕ => H.E) 2 := ⟨u, memℓp_gen (by simpa using huSum)⟩
  refine ⟨v, hu, ?_⟩
  have hNorm : ‖v‖ ^ 2 = ∫ e, (1 + e) ^ (2 * q) ∂μ := by
    have hLp := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) v
    rw [show ‖v‖ ^ 2 = ∑' i, ‖u i‖ ^ 2 by simpa [v] using hLp]
    simpa only [powerNorm hE (hu _), μ, stateLaw] using (integral_sum_measure hI).symm
  rw [hNorm]
  calc
    _ ≤ ∫ e, (2 : ℝ) ^ d * (1 + w e) ∂μ := integral_mono_ae hI hUpper hDom
    _ = (2 : ℝ) ^ d * (1 + ∫ e, w e ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_const _) hW, integral_const]
      simp only [μ, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hReal _) (by positivity)

/-- One absolute free-energy moment bound for every density with the exact
Gaussian characteristic at either of the two selected receiver dates. -/
theorem nativeReceiver_absEnergyMoment_uniform {J : ℝ} (A : Canonical.BH.Pair J) (p : Prior)
    (date : Bool → ℝ) (n m : ℕ)
    (D : ∀ i, Difference p n ((A.ref i).evolution.tangent (date i) p.date))
    {ħ : ℝ} (hħ : 0 ≤ ħ) :
    ∃ C ≥ (0 : ℝ), ∀ {H : Hilbert} (F : Fock H ħ) (i : Bool)
      (ρ : Density (fockCarrier F (carrier (D i)))),
      (∀ f, Amplitude f → ampLp f ∈ carrier (D i) →
        ρ.read (carrierWeyl F (carrier (D i)) f) =
          Complex.exp (-(gaussian p n ((A.ref i).evolution.tangent (date i) p.date) f / 2 : ℝ) : ℂ)) →
      ∀ {L : ℝ}, 0 < L →
      (∫⁻ e, ENNReal.ofReal (|e| ^ (2 * m + 1))
        ∂stateLaw (installCarrierDensity F (carrier (D i)) ρ L) F.energy) ≤
        ENNReal.ofReal (L⁻¹ ^ (2 * m + 1) * C) := by
  obtain ⟨B, hB, hN⟩ := nativePair_occupation_pow_uniform A p (fun i => {date i})
    (fun _ => isCompact_singleton) n (2 * m + 2)
  choose C hC hPrice using fun i => installedCarrier_freeEnergy_pow_le_number_pow (D i) m hħ
  let C₀ := max (C false) (C true)
  have hC₀ (i : Bool) : C i ≤ C₀ := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨C₀ * B, mul_nonneg ((hC false).trans (hC₀ false)) hB, ?_⟩
  intro H F i ρ hρ L hL
  refine (hPrice i F ρ hL).trans ?_
  have hNi := hN F i (date i) (Set.mem_singleton _) (D i) ρ hρ
  have hCmp : ENNReal.ofReal (L⁻¹ ^ (2 * m + 1) * C i) ≤
      ENNReal.ofReal (L⁻¹ ^ (2 * m + 1) * C₀) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hC₀ i) (pow_nonneg (inv_nonneg.mpr hL.le) _))
  refine (mul_le_mul' hCmp hNi).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (inv_nonneg.mpr hL.le) _)
      ((hC false).trans (hC₀ false))), mul_assoc]

/-- The installed centered columns have a common power-graph norm at both
selected receiver dates, for every physical dilation at least one. -/
theorem nativeReceiver_powerColumns_uniform {J : ℝ} (A : Canonical.BH.Pair J) (p : Prior)
    (date : Bool → ℝ) (n : ℕ)
    (D : ∀ i, Difference p n ((A.ref i).evolution.tangent (date i) p.date))
    {ħ : ℝ} (hħ : 0 < ħ) (q : ℝ) (hq : 0 ≤ q) :
    ∃ C ≥ (0 : ℝ), ∀ {H : Hilbert} (F : Fock H ħ) (i : Bool)
      (ρ : Density (fockCarrier F (carrier (D i)))),
      (∀ f, Amplitude f → ampLp f ∈ carrier (D i) →
        ρ.read (carrierWeyl F (carrier (D i)) f) =
          Complex.exp (-(gaussian p n ((A.ref i).evolution.tangent (date i) p.date) f / 2 : ℝ) : ℂ)) →
      ∀ {L : ℝ}, 1 ≤ L →
      ∃ u : lp (fun _ : ℕ => H.E) 2,
        (∀ j, Graph (F.energy.power q) ((installCarrierDensity F (carrier (D i)) ρ L).vec j) (u j)) ∧
        ‖u‖ ≤ C := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * q)
  have hd : 2 * q ≤ ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨B, hB, hMoment⟩ := nativeReceiver_absEnergyMoment_uniform A p date n m D hħ.le
  refine ⟨Real.sqrt ((2 : ℝ) ^ (2 * m + 1) * (1 + B)), Real.sqrt_nonneg _, ?_⟩
  intro H F i ρ hρ L hL
  have hLp := zero_lt_one.trans_le hL
  have hPrice := hMoment F i ρ hρ hLp
  have hInv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hPrice' := hPrice.trans (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_left hB (pow_le_one₀ (inv_nonneg.mpr hLp.le) hInv)))
  obtain ⟨u, hu, huNorm⟩ := state_power_lp_of_absMoment F.energy (freeOrbit F hħ).positive
    (installCarrierDensity F (carrier (D i)) ρ L) hq hB hd hPrice'
  exact ⟨u, hu, (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr huNorm⟩

/-- On compact date sets the native occupation estimate supplies every
fixed input energy graph once the free-energy comparison coefficient is
uniform for the corresponding family of carrier subspaces. -/
theorem nativePair_powerColumns_of_uniformCarrierEnergy {J : ℝ} (A : Canonical.BH.Pair J)
    (p : Prior) (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n d : ℕ)
    (D : ∀ i a, Difference p n ((A.ref i).evolution.tangent a p.date))
    {H : Hilbert} {ħ C q : ℝ} (F : Fock H ħ) (hħ : 0 < ħ) (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hqd : 2 * q ≤ ((2 * d + 1 : ℕ) : ℝ))
    (hCarrier : ∀ i a, a ∈ K i → ∀ (ρ : Density (fockCarrier F (carrier (D i a))))
      {L : ℝ}, 0 < L →
      (∫⁻ e, ENNReal.ofReal (|e| ^ (2 * d + 1))
        ∂stateLaw (installCarrierDensity F (carrier (D i a)) ρ L) F.energy) ≤
        ENNReal.ofReal (L⁻¹ ^ (2 * d + 1) * C) *
          ∫⁻ e, ENNReal.ofReal (e ^ (2 * d + 2))
            ∂Measure.sum (fun j => F.number.law (ρ.vec j : H.E))) :
    ∃ M ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ (ρ : Density (fockCarrier F (carrier (D i a)))),
      (∀ f, Amplitude f → ampLp f ∈ carrier (D i a) →
        ρ.read (carrierWeyl F (carrier (D i a)) f) =
          Complex.exp (-(gaussian p n ((A.ref i).evolution.tangent a p.date) f / 2 : ℝ) : ℂ)) →
      ∀ {L : ℝ}, 1 ≤ L →
      ∃ u : lp (fun _ : ℕ => H.E) 2,
        (∀ j, Graph (F.energy.power q) ((installCarrierDensity F (carrier (D i a)) ρ L).vec j) (u j)) ∧
        ‖u‖ ≤ M := by
  obtain ⟨B, hB, hMoment⟩ := nativePair_occupation_pow_uniform A p K hK n (2 * d + 2)
  have hCB := mul_nonneg hC hB
  refine ⟨Real.sqrt ((2 : ℝ) ^ (2 * d + 1) * (1 + C * B)), Real.sqrt_nonneg _, ?_⟩
  intro i a ha ρ hρ L hL
  have hLp := zero_lt_one.trans_le hL
  have hCoeff : ENNReal.ofReal (L⁻¹ ^ (2 * d + 1) * C) ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hC
      (pow_le_one₀ (inv_nonneg.mpr hLp.le) (inv_le_one_of_one_le₀ hL)))
  have hBound := (hCarrier i a ha ρ hLp).trans
    (mul_le_mul' hCoeff (hMoment F i a ha (D i a) ρ hρ))
  rw [← ENNReal.ofReal_mul hC] at hBound
  obtain ⟨u, hu, hn⟩ := state_power_lp_of_absMoment F.energy (freeOrbit F hħ).positive
    (installCarrierDensity F (carrier (D i a)) ρ L) hq hCB hqd hBound
  exact ⟨u, hu, (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hn⟩

end QG.Scalar.Integration
