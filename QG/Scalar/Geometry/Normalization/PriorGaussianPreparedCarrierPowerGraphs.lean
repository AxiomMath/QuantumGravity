import QG.Scalar.Geometry.Normalization.PriorGaussianCarrierHigherOccupation
import QG.Scalar.Geometry.Normalization.PriorGaussianCarrierPowerEnergy
import QG.Scalar.Geometry.Normalization.PriorGaussianEnergyScaling
import QG.Scalar.Geometry.Normalization.PriorGaussianPreparation
import QG.Boson.Free
import QG.Spectral.Powers

/-! The free-energy power graphs of the centered columns in the actual preparation. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration Recognition Spectral

variable {c : Constants} {p : Prior} {n : ℕ} {S : Tangent} {H : Hilbert} {ħ : ℝ}

private theorem freeEnergy_nonnegative (F : Fock H ħ) (hħ : 0 ≤ ħ) :
    F.energy.nonnegative := by
  change F.energy.P (Set.Iio 0) = 0
  rw [F.totalEnergy _ measurableSet_Iio]
  have h := positiveMarginal F.charge (charge_future F hħ)
  exact h

/-- The odd absolute free-energy moments of the installed state have a uniform
carrier price with the exact inverse power of the physical dilation. -/
theorem installedCarrier_freeEnergy_pow_le_number_pow (D : Difference p n S) (m : ℕ)
    (hħ : 0 ≤ ħ) :
    ∃ C ≥ (0 : ℝ), ∀ {H : Hilbert} (F : Fock H ħ)
      (ρ : Density (fockCarrier F (carrier D))) {L : ℝ}, 0 < L →
      (∫⁻ e, ENNReal.ofReal (|e| ^ (2 * m + 1))
          ∂Witness.stateLaw (installCarrierDensity F (carrier D) ρ L) F.energy) ≤
        ENNReal.ofReal (L⁻¹ ^ (2 * m + 1) * C) *
          ∫⁻ e, ENNReal.ofReal (e ^ (2 * m + 2))
            ∂Measure.sum (fun i => F.number.law (ρ.vec i : H.E)) := by
  obtain ⟨C, hC, hCarrier⟩ := carrier_freeEnergy_pow_le_number_pow D m hħ
  refine ⟨C, hC, ?_⟩
  intro H F ρ L hL
  let σ : State H := ⟨fun i => (ρ.vec i : H.E), ρ.trace_one⟩
  have hmeas (j : ℕ) : Measurable (fun e : ℝ => ENNReal.ofReal (|e| ^ j)) := by fun_prop
  have hAbs (v : H.E) :
      (∫⁻ e, ENNReal.ofReal (|e| ^ (2 * m + 1)) ∂F.energy.law v) =
        ∫⁻ e, ENNReal.ofReal (e ^ (2 * m + 1)) ∂F.energy.law v :=
    lintegral_congr_ae ((positiveAE (freeEnergy_nonnegative F hħ) v).mono
      fun e he => by simp only [abs_of_nonneg he])
  change (∫⁻ e, ENNReal.ofReal (|e| ^ (2 * m + 1))
          ∂Measure.sum (fun i => F.energy.law (F.scaling L (σ.vec i)))) ≤ _
  rw [fock_state_energy_law_scaling F hL σ, lintegral_map (hmeas _) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hL.le), mul_pow,
    ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hL.le) _)]
  rw [lintegral_const_mul _ (hmeas _), mul_assoc]
  apply mul_le_mul_of_nonneg_left ?_ zero_le
  rw [Witness.stateLaw, lintegral_sum_measure]
  simp_rw [hAbs]
  rw [lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun i => hCarrier F (ρ.vec i).property

private theorem installedCarrier_power_integrable (F : Fock H ħ) (hħ : 0 ≤ ħ)
    (D : Difference p n S) (ρ : Density (fockCarrier F (carrier D)))
    (hρ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      ρ.read (carrierWeyl F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    {L : ℝ} (hL : 0 < L) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun e : ℝ => (1 + e) ^ (2 * q))
      (Witness.stateLaw (installCarrierDensity F (carrier D) ρ L) F.energy) := by
  let μ := Witness.stateLaw (installCarrierDensity F (carrier D) ρ L) F.energy
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * q)
  let j := 2 * m + 1
  have hj : 2 * q ≤ (j : ℝ) := by
    dsimp only [j]
    push_cast
    linarith
  obtain ⟨C, _, hCarrier⟩ := installedCarrier_freeEnergy_pow_le_number_pow D m hħ
  have hMoment : (∫⁻ e, ENNReal.ofReal (|e| ^ j) ∂μ) < ⊤ :=
    (hCarrier F ρ hL).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (finiteCarrierGaussian_occupation_pow F D ρ hρ _))
  have hi : Integrable (fun e : ℝ => |e| ^ j) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun e => pow_nonneg (abs_nonneg e) j)).mp hMoment.ne
  have h₀ : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const _
  have hp : ∀ᵐ e ∂μ, 0 ≤ e := by
    dsimp only [μ, Witness.stateLaw]
    rw [Measure.ae_sum_iff]
    exact fun i => positiveAE (freeEnergy_nonnegative F hħ) _
  apply ((h₀.add hi).const_mul ((2 : ℝ) ^ j)).mono' (by fun_prop)
  filter_upwards [hp] with e he
  have hsum : 0 < 1 + e := by positivity
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg hsum.le _), Pi.add_apply, abs_of_nonneg he]
  change (1 + e) ^ (2 * q) ≤ (2 : ℝ) ^ j * (1 + e ^ j)
  calc
    _ ≤ (1 + e) ^ (j : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hj
    _ = (1 + e) ^ j := Real.rpow_natCast _ _
    _ ≤ (2 : ℝ) ^ j * (1 + e ^ j) := by
      rcases le_total e 1 with h | h
      · exact (pow_le_pow_left₀ hsum.le (show 1 + e ≤ 2 by linarith) j).trans
          (le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_right (pow_nonneg he j)))
      · calc
          _ ≤ (2 * e) ^ j := pow_le_pow_left₀ hsum.le (by linarith) j
          _ = (2 : ℝ) ^ j * e ^ j := mul_pow _ _ _
          _ ≤ _ := by gcongr; linarith

/-- At each positive dilation the original Gaussian columns have
square-summable images in every nonnegative free-energy power graph. -/
theorem installedCarrier_power_columns (F : Fock H ħ) (hħ : 0 ≤ ħ)
    (D : Difference p n S) (ρ : Density (fockCarrier F (carrier D)))
    (hρ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      ρ.read (carrierWeyl F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    {L : ℝ} (hL : 0 < L) (q : ℝ) (hq : 0 ≤ q) :
    ∃ u : ℕ → H.E,
      (∀ i, Graph (F.energy.power q) ((installCarrierDensity F (carrier D) ρ L).vec i) (u i)) ∧
      Summable (fun i => ‖u i‖ ^ 2) := by
  let σ := installCarrierDensity F (carrier D) ρ L
  have hp := freeEnergy_nonnegative F hħ
  obtain ⟨hI, hSum⟩ := integrable_sum_measure_iff.mp
    (installedCarrier_power_integrable F hħ D ρ hρ hL q hq)
  have hd (i : ℕ) : σ.vec i ∈ (F.energy.power q).domain :=
    (powerMoment hp q (σ.vec i)).mpr (hI i)
  let u (i : ℕ) := F.energy.power q ⟨σ.vec i, hd i⟩
  have hu (i : ℕ) : Graph (F.energy.power q) (σ.vec i) (u i) := ⟨hd i, rfl⟩
  refine ⟨u, hu, hSum.congr fun i => ?_⟩
  rw [powerNorm hp (hu i)]
  apply integral_congr_ae
  filter_upwards [positiveAE hp (σ.vec i)] with e he
  exact Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)

/-- The centered input columns of the certified ordered preparation have
every nonnegative free-energy power graph and square-summable graph outputs. -/
theorem exists_loaded_prepared_gaussian_with_power_columns {x : Realized c}
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ}
    (D : Difference p n (A.tangent a p.date)) (M : Branch (A.y a) (A.a a)) (v : Amp) :
    ∃ ρ : Density (fockCarrier x.F (carrier D)),
      (∀ j : ℕ, (∫⁻ e, ENNReal.ofReal (e ^ j)
        ∂Measure.sum (fun i => x.F.number.law (ρ.vec i : x.H.E))) < ⊤) ∧
      (∀ L > 0, ∀ q ≥ (0 : ℝ), ∃ u : ℕ → x.H.E,
        (∀ i, Graph (x.F.energy.power q) ((installCarrierDensity x.F (carrier D) ρ L).vec i) (u i)) ∧
        Summable (fun i => ‖u i‖ ^ 2)) ∧
      ∃ T : Control p w A a n, T.diff = D ∧ T.mass = M ∧ T.velocity = v ∧
        ∀ᶠ R in atTop, prepared T D M v R ∧
          ∃ s, recentered D x R s ∧ ∀ i, (T.ρ R).vec i =
            loadOrder w R (A.y a) s (multiplier D M • v)
              ((installCarrierDensity x.F (carrier D) ρ (length c R)).vec i) := by
  obtain ⟨ρ, hρ⟩ := exists_finiteCarrierGaussian x.F D
  exact ⟨ρ, finiteCarrierGaussian_occupation_pow x.F D ρ hρ,
    fun _ hL q hq => installedCarrier_power_columns x.F c.quantum.le D ρ hρ hL q hq,
    loaded_prepared_of_finiteCarrierGaussian D M v ρ hρ⟩

end QG.Scalar.Geometry.PriorGaussian
