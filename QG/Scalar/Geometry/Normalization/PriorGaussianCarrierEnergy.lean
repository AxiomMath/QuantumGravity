import QG.Scalar.Geometry.Normalization.PriorGaussianCarrier

/-! Weighted one-particle bounds on the actual finite covariance carrier. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Geometry.PriorGaussian
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration DifferenceProof

variable {p : Prior} {n : ℕ} {S : Tangent}

private def regularRep (D : Difference p n S) (u : carrier D) : Amp :=
  (carrier_regular_rep D u.property).choose

private theorem regularRep_mem (D : Difference p n S) (u : carrier D) :
    regularRep D u ∈ regularDirections :=
  (carrier_regular_rep D u.property).choose_spec.1

private theorem ampLp_regularRep (D : Difference p n S) (u : carrier D) :
    ampLp (regularRep D u) = u :=
  (carrier_regular_rep D u.property).choose_spec.2

private theorem amp_ae_eq {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfg : ampLp f = ampLp g) : f =ᵐ[volume] g := by
  exact (frameRep_ampLp hf).symm.trans (hfg ▸ frameRep_ampLp hg)

private theorem weighted_ae (m : ℕ) {f g : Amp} (hfg : f =ᵐ[volume] g) :
    xWeight m (toEnergy units f) =ᵐ[volume] xWeight m (toEnergy units g) := by
  filter_upwards [hfg] with k hk
  simp only [xWeight, toEnergy, weightedAmp, hk]

private theorem amplitude_of_ae {f g : Amp} (hf : Amplitude f) (he : f =ᵐ[volume] g) :
    Amplitude g := by
  refine ⟨fun a => (memLp_congr_ae (he.fun_comp fun v => v a)).mp (hf.1 a), ?_⟩
  filter_upwards [he, hf.2] with k hk hs
  simpa only [← hk] using hs

private theorem rep_weight_eq (D : Difference p n S) (m : ℕ) (u : carrier D)
    {f : Amp} (hf : Amplitude f) (hu : ampLp f = u) :
    Amplitude (xWeight m (toEnergy units f)) ∧
      ampLp (xWeight m (toEnergy units (regularRep D u))) =
        ampLp (xWeight m (toEnergy units f)) := by
  have hr := mem_regular.mp (regularRep_mem D u)
  have hRep : ampLp (regularRep D u) = ampLp f := (ampLp_regularRep D u).trans hu.symm
  have hAe := weighted_ae m (amp_ae_eq hr.1 hf hRep)
  have hW := amplitude_of_ae (hr.2 m) hAe
  exact ⟨hW, ampLp_congr (hr.2 m) hW hAe⟩

private theorem weighted_add (m : ℕ) (f g : Amp) :
    xWeight m (toEnergy units (f + g)) =
      xWeight m (toEnergy units f) + xWeight m (toEnergy units g) := by
  funext k
  simp only [xWeight, toEnergy, weightedAmp, Pi.add_apply, smul_add]

private theorem weighted_smul (m : ℕ) (z : ℂ) (f : Amp) :
    xWeight m (toEnergy units (z • f)) = z • xWeight m (toEnergy units f) := by
  funext k
  simp only [xWeight, toEnergy, weightedAmp, Pi.smul_apply, smul_comm _ z]

private def carrierEnergyWeight (D : Difference p n S) (m : ℕ) :
    carrier D →ₗ[ℂ] RealFrameAmbient where
  toFun u := ampLp (xWeight m (toEnergy units (regularRep D u)))
  map_add' u v := by
    have hu := mem_regular.mp (regularRep_mem D u)
    have hv := mem_regular.mp (regularRep_mem D v)
    have huv : ampLp (regularRep D u + regularRep D v) = ↑(u + v) := by
      rw [ampLp_add hu.1 hv.1, ampLp_regularRep D u, ampLp_regularRep D v]
      rfl
    change ampLp (xWeight m (toEnergy units (regularRep D (u + v)))) = _
    rw [(rep_weight_eq D m (u + v) (amplitude_add hu.1 hv.1) huv).2,
      weighted_add, ampLp_add (hu.2 m) (hv.2 m)]
  map_smul' z u := by
    have hu := mem_regular.mp (regularRep_mem D u)
    have hzu : ampLp (z • regularRep D u) = ↑(z • u) := by
      rw [ampLp_smul z hu.1, ampLp_regularRep D u]
      rfl
    change ampLp (xWeight m (toEnergy units (regularRep D (z • u)))) = _
    rw [(rep_weight_eq D m (z • u) (amplitude_smul z hu.1) hzu).2,
      weighted_smul, ampLp_smul z (hu.2 m)]
    rfl

/-- The energy-coordinate weight of every order is bounded on the original
finite carrier. The same bound works for all physical amplitude representatives. -/
theorem carrier_energy_bound (D : Difference p n S) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Amp}, Amplitude f → ampLp f ∈ carrier D →
      Amplitude (xWeight m (toEnergy units f)) ∧
        normAmp (xWeight m (toEnergy units f)) ≤ C * normAmp f := by
  let A := (carrierEnergyWeight D m).toContinuousLinearMap
  refine ⟨‖A‖, norm_nonneg A, fun {f} hf hC => ?_⟩
  let u : carrier D := ⟨ampLp f, hC⟩
  obtain ⟨hW, hEq⟩ := rep_weight_eq D m u hf rfl
  refine ⟨hW, ?_⟩
  have hA : A u = ampLp (xWeight m (toEnergy units f)) := hEq
  have hu : ‖u‖ = normAmp f := ampLp_norm hf
  rw [← ampLp_norm hW, ← hA, ← hu]
  exact A.le_opNorm u


/-- A one-particle Hamiltonian form bound in physical energy units, on the
realized carrier and with the original Lebesgue measure and spin sum. -/
theorem carrier_oneParticleEnergy_bound (D : Difference p n S) {ħ : ℝ} (hħ : 0 ≤ ħ) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Amp}, Amplitude f → ampLp f ∈ carrier D →
      Integrable (fun k => ħ * ‖k‖ * ScalarModel.sq f k) volume ∧
        (∫ k, ħ * ‖k‖ * ScalarModel.sq f k) ≤ ħ * C ^ 2 * normAmp f ^ 2 := by
  obtain ⟨C, hC, h⟩ := carrier_energy_bound D 0
  refine ⟨C, hC, fun {f} hf hF => ?_⟩
  have hZero : xWeight 0 (toEnergy units f) = toEnergy units f := by
    funext k
    simp [xWeight, weightedAmp]
  obtain ⟨hFenergy, hNorm⟩ := h hf hF
  rw [hZero] at hFenergy hNorm
  have hSq (k : Space3) : ScalarModel.sq (toEnergy units f) k = ‖k‖ * ScalarModel.sq f k := by
    simp only [ScalarModel.sq, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
    change (Real.sqrt (1 * ‖k‖)) ^ 2 * ∑ i, ‖f k i‖ ^ 2 = _
    rw [one_mul, Real.sq_sqrt (norm_nonneg _)]
  have hI : Integrable (fun k => ScalarModel.sq (toEnergy units f) k) volume :=
    integrable_finsetSum _ (fun i _ => Recognition.sqInt (hFenergy.1 i))
  have hReal : (∫ k, ScalarModel.sq (toEnergy units f) k) = normAmp (toEnergy units f) ^ 2 := by
    rw [← pairSelfRe hFenergy]
    unfold pairAmp ScalarModel.sq
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      integral_complex_ofReal, Complex.ofReal_re]
  have he : (fun k => ħ * ‖k‖ * ScalarModel.sq f k) = fun k => ħ * ScalarModel.sq (toEnergy units f) k := by
    funext k
    rw [hSq, mul_assoc]
  rw [he, integral_const_mul, hReal]
  refine ⟨hI.const_mul _, ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm _) hħ


end QG.Scalar.Geometry.PriorGaussian
