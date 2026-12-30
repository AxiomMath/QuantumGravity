import QG.Boson.JointFlight
import QG.Scalar.Fields.Probes.Moments.MeanResponse
import QG.Scalar.Laboratory.Paths.PathLoadPrices
import QG.Scalar.Laboratory.Resets.PathResetCoreWait
import QG.Witness.SpectralStock

/-! The reached cut energy of a loaded path from its post-wait joint moment. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Witness QG.Spectral
open private prefixChart prefixChart_apply prefixLabel_endpoint prefixLabel_commuting
  prefixWeight_sizes prefixWeight_clean_bound prefixDensity_eq from QG.Scalar.Laboratory.Paths.PathLoadPrices
open private freeComovingMean mean_le_div_of_scaled from QG.Scalar.Laboratory.Paths.ComovingPhysicalMean

variable {c : Constants} {x : Realized c}

/-- The order-two joint moment controls the first ordinary cut energy of
the same density. The joint graph includes both the energy and number. -/
theorem pathExport_cutMean_le_jointMoment (S : Sectors x.H) (hs : x.F = S.fock c.hbar)
    (ρ : State x.H) (hm : moment (S.jointEnergy c.hbar 1) ρ 2 < ⊤) :
    ρ.mean x.F.energy ≤ moment (S.jointEnergy c.hbar 1) ρ 2 := by
  let A := S.jointEnergy c.hbar 1
  have hA : A.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  obtain ⟨y, hy, hsum⟩ := Fields.moment_power_vectors hA ρ 2 hm
  have hpower (j : ℕ) : Graph (A.power 1) (ρ.vec j) (y j) := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hy j
  rw [hs, Witness.trueMean, Witness.stateLaw, lintegral_sum_measure]
  apply le_trans (b := ∑' j, ENNReal.ofReal (‖y j‖ ^ 2))
  · apply ENNReal.tsum_le_tsum
    intro j
    obtain ⟨e, z, he, hz, hnorm⟩ := S.energy_jointPower c.quantum
      (show (0 : ℝ) ≤ 1 from zero_le_one) 0
      (by simpa only [zero_add, Nat.cast_one] using hpower j)
    have hez : e = z := (powerZero _ _ _).mp (by simpa only [Nat.cast_zero] using hz)
    have hv := powerExpansive hA zero_le_one (hpower j)
    have hf : (S.fock c.hbar).energy.nonnegative :=
      (Boson.freeOrbit (S.fock c.hbar) c.quantum).positive
    rw [← ofReal_integral_eq_lintegral_ofReal (firstMoment he) (Recognition.positiveAE hf _),
      ← operatorPair he]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ‖⟪ρ.vec j, e⟫_ℂ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖ρ.vec j‖ * ‖e‖ := norm_inner_le_norm _ _
      _ ≤ ‖y j‖ * ‖y j‖ := mul_le_mul hv (hez.symm ▸ hnorm) (norm_nonneg _) (norm_nonneg _)
      _ = ‖y j‖ ^ 2 := (pow_two _).symm
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg ‖y j‖) hsum.summable,
      hsum.tsum_eq, ENNReal.ofReal_toReal hm.ne]

private theorem pathExport_cutLoad_eq (w : Field x) (S : Sectors x.H)
    (hs : x.F = S.fock c.hbar) (A : Shear c) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = A.boundary S b)
    (l : Layout) (r : ℝ) {L : ℝ} (hL : 0 < L) (i : Path) (ρ : State x.H) :
    inFrame x.J.symm (inFrame (pathResetLoadChart S w l r L i) ρ) =
      inFrame (x.F.scaling L) (inFrame (S.displacement (amplitude c.hbar (L • jointLoad l r i))) ρ) := by
  let z := L • jointLoad l r i
  have hScale : x.F.scaling L = S.scaling L := by rw [hs]; rfl
  have hz : commutingShift z = 0 := by
    simpa only [z, ← prefixLabel_endpoint i] using
      prefixLabel_commuting (l := l) (r := r) (L := L) 0 i 1 0
  have hLoad : load w l r L 0 i = w.W (dilate L (amplitude c.hbar z)) := by
    simp only [load, Pi.zero_apply, show momentumPulse (0 : Test) = 0 from rfl, add_zero, z]
  apply prefixDensity_eq
  funext n
  change x.J.symm (load w l r L 0 i (x.J (S.scaling L (ρ.vec n)))) =
    x.F.scaling L (S.displacement (amplitude c.hbar z) (ρ.vec n))
  rw [← hScale, hLoad, show x.J (x.F.scaling L (ρ.vec n)) = prefixChart x L (ρ.vec n) from rfl,
    prefixChart_apply S hs A b hBoundary hL z hz]
  exact x.J.symm_apply_apply _

/-- A joint moment at most L² on the comoving state gives ordinary cut
energy at most C * L after the original load and scaling. The constant
depends only on the physical constants, layout, and load radius, and is
uniform in all four paths, all L ≥ 1, and arbitrary post-wait densities. -/
theorem pathExport_reachedCutMean_of_jointMoment (w : Field x) (S : Sectors x.H)
    (hs : x.F = S.fock c.hbar) (A : Shear c) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = A.boundary S b) (l : Layout) (r : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (i : Path) (ρ : State x.H),
      moment (S.jointEnergy c.hbar 1) ρ 2 ≤ ENNReal.ofReal (L ^ 2) →
      (inFrame x.J.symm (inFrame (pathResetLoadChart S w l r L i) ρ)).mean x.F.energy ≤
        ENNReal.ofReal (C * L) := by
  obtain ⟨D, hD, hDsize⟩ := prefixWeight_clean_bound (c := c) (l := l) (r := r)
  refine ⟨(1 + D) ^ 2, sq_nonneg _, ?_⟩
  intro L hL₁ i ρ hm
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  let z := L • jointLoad l r i
  let σ := inFrame (S.displacement (amplitude c.hbar z)) ρ
  have hE := (pathExport_cutMean_le_jointMoment S hs ρ (hm.trans_lt ENNReal.ofReal_lt_top)).trans hm
  have hAdd := (pathHalfMeanShift_of_fock S hs).1 ρ z L hL.le hE
  have hsize : normAmp (energyData c z) ≤ D * L :=
    (prefixWeight_sizes c z).1.trans (hDsize L hL.le i).1
  have hBudget : σ.mean x.F.energy ≤ ENNReal.ofReal ((1 + D) ^ 2 * L ^ 2) := by
    refine hAdd.trans (ENNReal.ofReal_le_ofReal ?_)
    change (L + normAmp (energyData c z)) ^ 2 ≤ (1 + D) ^ 2 * L ^ 2
    rw [← mul_pow, add_mul, one_mul]
    exact pow_le_pow_left₀ (add_nonneg hL.le (Real.sqrt_nonneg _)) (add_le_add le_rfl hsize) 2
  rw [pathExport_cutLoad_eq w S hs A b hBoundary l r hL i ρ]
  change (inFrame (x.F.scaling L) σ).mean x.F.energy ≤ _
  have hCancel : inFrame (x.F.scaling L).symm (inFrame (x.F.scaling L) σ) = σ := by
    apply prefixDensity_eq
    funext n
    exact (x.F.scaling L).symm_apply_apply _
  have hScale := freeComovingMean S hs hL (inFrame (x.F.scaling L) σ)
  rw [hCancel] at hScale
  rw [hScale] at hBudget
  have hPrice := mean_le_div_of_scaled hL hBudget
  simpa only [show (1 + D)^2 * L^2 / L = (1 + D)^2 * L by field_simp] using hPrice

/-- Transport the preceding price to the actual perturbed load and signed
wait. The error delay is included in the comoving wait before taking the moment. -/
theorem pathExport_perturbedReachedCutMean (w : Field x) (S : Sectors x.H)
    (hs : x.F = S.fock c.hbar) (A : Shear c) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = A.boundary S b) (l : Layout) (r : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (i : Path) (stock : State x.H)
      (h : Path → Test) (τ delay : ℝ),
      let P := pathResetLoadChart S w l r L i
      let σ := inFrame (pathResetComovingWait S w l r L i (τ + L * delay))
        (inFrame ((load w l r L h i).trans P.symm) stock)
      moment (S.jointEnergy c.hbar 1) σ 2 ≤ ENNReal.ofReal (L ^ 2) →
      (inFrame x.J.symm (inFrame ((load w l r L h i).trans (x.wait (τ / L + delay))) stock)).mean
        x.F.energy ≤ ENNReal.ofReal (C * L) := by
  obtain ⟨C, hC, price⟩ := pathExport_reachedCutMean_of_jointMoment w S hs A b hBoundary l r
  refine ⟨C, hC, ?_⟩
  intro L hL i stock h τ delay P σ hm
  have hWait : (τ + L * delay) / L = τ / L + delay := by
    have hL₀ : L ≠ 0 := (zero_lt_one.trans_le hL).ne'
    field_simp
  have hFrame : inFrame P σ =
      inFrame ((load w l r L h i).trans (x.wait (τ / L + delay))) stock := by
    apply prefixDensity_eq
    funext n
    change P (P.symm (x.wait ((τ + L * delay) / L)
      (P (P.symm (load w l r L h i (stock.vec n)))))) = _
    rw [P.apply_symm_apply, P.apply_symm_apply, hWait]
    rfl
  have hPrice := price hL i σ hm
  rw [hFrame] at hPrice
  exact hPrice

end QG.Scalar.Laboratory
