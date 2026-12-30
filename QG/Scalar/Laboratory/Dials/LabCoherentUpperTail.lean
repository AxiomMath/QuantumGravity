import QG.Scalar.Laboratory.Dials.LabCoherentEnergyTail
import QG.Scalar.Geometry.Normalization.PriorGaussianOccupationLaws

/-! Exponential upper tails for the original free-energy law of an ordinary
coherent state with bounded one-particle radius. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal ComplexConjugate

namespace QG.Scalar.Laboratory
open ScalarModel Boson Removal Recognition QG.Scalar.Microscopic QG.Scalar.Geometry.PriorGaussian
open private coherentVacuum_displace exponential_norm_sq_integral
  from QG.Scalar.Laboratory.Dials.LabCoherentEnergyTail
open private sectorInner_self_re from QG.Scalar.Scattering.Collision.Occupation.Triple

variable {c : Constants} (x : Realized c)

private theorem pairAmp_self_re_nonneg {f : Amp} (hf : Amplitude f) :
    0 ≤ (pairAmp f f).re := by
  rw [pair_norm_sq hf, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

private theorem freeTotal_le_of_radius_le {n : ℕ} {R : ℝ} (k : Shell n)
    (hk : ∀ i, ‖k i‖ ≤ R) : (freeTotal c.hbar k).1 ≤ (n : ℝ) * (c.hbar * R) := by
  rw [freeTotal_time]
  calc
    _ ≤ ∑ _ : Fin n, c.hbar * R :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hk i) c.quantum.le
    _ = _ := by simp [nsmul_eq_mul]

private theorem displacedVacuum_wave_ae_zero_outside_radius
    {R : ℝ} {f : Amp} (hf : Amplitude f)
    (hR : ∀ᵐ p ∂volume, R < ‖p‖ → f p = 0) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, (∃ j, R < ‖k j‖) → x.F.wave n (x.F.D f x.F.o) k = 0 := by
  let S := visitSectors x
  let z := Complex.exp (-pairAmp f f / 2)
  have hWave : x.F.wave n (x.F.D f x.F.o) =ᵐ[volume]
      z • exponentialSector f n := by
    rw [coherentVacuum_displace x hf]
    exact (S.wave_smul n z (S.expVec f)).trans ((S.exponential hf n).const_smul z)
  have hEval (j : Fin n) := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => (volume : Measure Space3)) j).ae hR
  filter_upwards [hWave, ae_all_iff.mpr hEval] with k hk hLeg hOut
  obtain ⟨j, hj⟩ := hOut
  have hZero : exponentialSector f n k = 0 := by
    funext a
    have hProd : ∏ i, f (k i) (a i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (congrFun (hLeg j hj) (a j))
    simp [exponentialSector, hProd]
  rw [hk, Pi.smul_apply, hZero, smul_zero]

/-- The unchanged occupation mass of the actual ordinary displaced vacuum
at each label, with Poisson parameter `(pairAmp f f).re`. -/
theorem displacedVacuum_number_sector_mass {f : Amp} (hf : Amplitude f) (n : ℕ) :
    ‖x.F.number.P {(n : ℝ)} (x.F.D f x.F.o)‖ ^ 2 =
      Real.exp (-(pairAmp f f).re) * ((pairAmp f f).re ^ n / n.factorial) := by
  let S := visitSectors x
  have hWave : x.F.wave n (S.expVec f) =ᵐ[volume] exponentialSector f n :=
    S.exponential hf n
  have hBare : ‖x.F.number.P {(n : ℝ)} (S.expVec f)‖ ^ 2 =
      (pairAmp f f).re ^ n / n.factorial := by
    rw [← QG.Scalar.Scattering.sectorInner_projected x,
      sectorInner_congr hWave hWave, ← sector_integral_sq (exponential_valid hf n),
      exponential_norm_sq_integral n hf]
  rw [coherentVacuum_displace x hf, map_smul, norm_smul, mul_pow, hBare,
    Complex.norm_exp, ← Real.exp_nat_mul]
  congr 3
  rw [pair_norm_sq hf]
  norm_cast
  ring

private theorem sum_spin_weight_eq_number_mass (v : x.H.E) (n : ℕ) :
    (∑' a : Spins n, weight volume (fun k => x.F.wave n v k a) univ) =
      ENNReal.ofReal (‖x.F.number.P {(n : ℝ)} v‖ ^ 2) := by
  rw [tsum_fintype, ← QG.Scalar.Scattering.sectorInner_projected x, sectorInner_self_re,
    integral_finsetSum _ (fun a _ => ((x.F.valid n v).1 a).integrable_norm_pow (by decide)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hLp := (x.F.valid n v).1 a
  let := weightFinite hLp
  rw [← ofReal_measureReal (measure_ne_top _ _), weightReal hLp MeasurableSet.univ, Measure.restrict_univ]

private theorem number_lintegral_eq_sector_sum (v : x.H.E)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ q, g q ∂x.F.number.law v) =
      ∑' n : ℕ, g (n : ℝ) * ENNReal.ofReal (‖x.F.number.P {(n : ℝ)} v‖ ^ 2) := by
  rw [fock_number_shellMoment x.F v hg, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  simp only [lintegral_const]
  rw [ENNReal.tsum_mul_left, sum_spin_weight_eq_number_mass x v n]

/-- Domination of the original free-energy law by the scaled occupation
law, for every measurable nondecreasing nonnegative test. The scale per
particle is the physical `c.hbar * R`. -/
theorem displacedVacuum_energy_lintegral_le_number {R : ℝ} {f : Amp}
    (hf : Amplitude f) (hR : ∀ᵐ p ∂volume, R < ‖p‖ → f p = 0)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (hMono : Monotone g) :
    (∫⁻ e, g e ∂x.F.energy.law (x.F.D f x.F.o)) ≤
      ∫⁻ q, g (q * (c.hbar * R)) ∂x.F.number.law (x.F.D f x.F.o) := by
  let v := x.F.D f x.F.o
  have hgScale : Measurable (fun q : ℝ => g (q * (c.hbar * R))) :=
    hg.comp (measurable_id.mul_const _)
  rw [fock_energy_shellMoment x.F v hg, fock_number_shellMoment x.F v hgScale]
  apply ENNReal.tsum_le_tsum
  intro i
  apply lintegral_mono_ae
  have hDensity : AEMeasurable (fun k => ENNReal.ofReal (‖x.F.wave i.1 v k i.2‖ ^ 2))
      (waveMeasure i) := (((x.F.valid i.1 v).1 i.2).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
  apply (ae_withDensity_iff' hDensity).mpr
  filter_upwards [displacedVacuum_wave_ae_zero_outside_radius x hf hR i.1] with k hk hWeight
  apply hMono
  apply freeTotal_le_of_radius_le
  intro j
  by_contra! hj
  have hZero : x.F.wave i.1 v k = 0 := hk ⟨j, hj⟩
  exact hWeight (by simp [hZero])

private theorem poisson_exp_sum {rate : ℝ} (hRate : 0 ≤ rate) (s : ℝ) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (s * n)) *
      ENNReal.ofReal (Real.exp (-rate) * (rate ^ n / n.factorial))) =
      ENNReal.ofReal (Real.exp (rate * (Real.exp s - 1))) := by
  let b (n : ℕ) := Real.exp (-rate) * ((rate * Real.exp s) ^ n / n.factorial)
  have hs := (NormedSpace.expSeries_div_hasSum_exp (rate * Real.exp s)).mul_left (Real.exp (-rate))
  have hSum : HasSum b (Real.exp (rate * (Real.exp s - 1))) := by
    have hExp : Real.exp (-rate) * NormedSpace.exp (rate * Real.exp s) =
        Real.exp (rate * (Real.exp s - 1)) := by
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      ring_nf
    rw [hExp] at hs
    exact hs
  rw [← hSum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp [b]; positivity) hSum.summable]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [mul_comm s (n : ℝ), Real.exp_nat_mul]
  unfold b
  rw [mul_pow]
  ring

/-- Exponential moment bound on the original free-energy law. The right
side is the exact exponential moment of `c.hbar * R` times the Poisson
occupation with parameter `(pairAmp f f).re`. -/
theorem displacedVacuum_energy_expMoment_le {R t : ℝ} {f : Amp}
    (hf : Amplitude f) (hR : ∀ᵐ p ∂volume, R < ‖p‖ → f p = 0) (ht : 0 ≤ t) :
    (∫⁻ e, ENNReal.ofReal (Real.exp (t * e)) ∂x.F.energy.law (x.F.D f x.F.o)) ≤
      ENNReal.ofReal (Real.exp ((pairAmp f f).re * (Real.exp (t * (c.hbar * R)) - 1))) := by
  let g := fun e : ℝ => ENNReal.ofReal (Real.exp (t * e))
  have hg : Measurable g := by dsimp [g]; fun_prop
  refine (displacedVacuum_energy_lintegral_le_number x hf hR hg (fun a b hab =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab ht)))).trans_eq ?_
  have hgScale : Measurable (fun q : ℝ => g (q * (c.hbar * R))) :=
    hg.comp (measurable_id.mul_const _)
  rw [number_lintegral_eq_sector_sum x _ hgScale]
  simp_rw [displacedVacuum_number_sector_mass x hf]
  change (∑' n : ℕ, g ((n : ℝ) * (c.hbar * R)) *
      ENNReal.ofReal (Real.exp (-(pairAmp f f).re) * ((pairAmp f f).re ^ n / n.factorial))) = _
  have hScale (n : ℕ) : g ((n : ℝ) * (c.hbar * R)) =
      ENNReal.ofReal (Real.exp ((t * (c.hbar * R)) * n)) := by
    dsimp [g]
    congr 2
    ring
  simp_rw [hScale]
  exact poisson_exp_sum (pairAmp_self_re_nonneg hf) _

/-- Chernoff's estimate on the strict original free-energy tail. -/
theorem displacedVacuum_energyTail_le_exp {R t : ℝ} {f : Amp}
    (hf : Amplitude f) (hR : ∀ᵐ p ∂volume, R < ‖p‖ → f p = 0) (ht : 0 ≤ t) (D : ℝ) :
    (x.F.energy.law (x.F.D f x.F.o)).real (Ioi D) ≤
      Real.exp ((pairAmp f f).re * (Real.exp (t * (c.hbar * R)) - 1) - t * D) := by
  let μ := x.F.energy.law (x.F.D f x.F.o)
  let g := fun e : ℝ => ENNReal.ofReal (Real.exp (t * e))
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hMarkov : g D * μ (Ioi D) ≤ ∫⁻ e, g e ∂μ := calc
    _ ≤ g D * μ {e | g D ≤ g e} := mul_le_mul_of_nonneg_left
      (measure_mono fun _ he => ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_Ioi.mp he).le ht))) zero_le
    _ ≤ _ := mul_meas_ge_le_lintegral hg _
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hMarkov.trans (displacedVacuum_energy_expMoment_le x hf hR ht))
  dsimp only [g] at h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h

/-- A single explicit cap works for all coherent parameters of intensity
at most `Λ` and with the common radius bound `R`. -/
theorem displacedVacuum_energyTail_le_of_cap {R t Λ η D : ℝ} {f : Amp}
    (hf : Amplitude f) (hR : ∀ᵐ p ∂volume, R < ‖p‖ → f p = 0)
    (hR0 : 0 ≤ R) (ht : 0 < t) (hRate : (pairAmp f f).re ≤ Λ) (hη : 0 < η)
    (hD : (Λ * (Real.exp (t * (c.hbar * R)) - 1) - Real.log η) / t ≤ D) :
    (x.F.energy.law (x.F.D f x.F.o)).real (Ioi D) ≤ η := by
  refine (displacedVacuum_energyTail_le_exp x hf hR ht.le D).trans ?_
  rw [← Real.exp_log hη, Real.exp_le_exp]
  have hscale : 0 ≤ Real.exp (t * (c.hbar * R)) - 1 := sub_nonneg.mpr
    (Real.one_le_exp (mul_nonneg ht.le (mul_nonneg c.quantum.le hR0)))
  have hb := mul_le_mul_of_nonneg_right hRate hscale
  have hcut := (div_le_iff₀ ht).mp hD
  linarith only [hb, hcut]

/-- The same cap can be chosen before the actual amplitude is given. -/
theorem exists_uniform_displacedVacuum_energy_cap {R t Λ η : ℝ}
    (hR0 : 0 ≤ R) (ht : 0 < t) (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : Amp, Amplitude f →
      (∀ᵐ p ∂volume, R < ‖p‖ → f p = 0) → (pairAmp f f).re ≤ Λ →
      (x.F.energy.law (x.F.D f x.F.o)).real (Ioi D) ≤ η := by
  refine ⟨max 0 ((Λ * (Real.exp (t * (c.hbar * R)) - 1) - Real.log η) / t),
    le_max_left _ _, fun f hf hR hRate => ?_⟩
  exact displacedVacuum_energyTail_le_of_cap x hf hR hR0 ht hRate hη (le_max_right _ _)

/-- A scalar-weighted coherent column retains its original squared norm
as a factor in the strict free-energy tail estimate. -/
theorem coherent_energyTail_le_norm_sq_mul_exp {R t : ℝ} {f : Amp}
    (hf : Amplitude f) (hR : ∀ᵐ p ∂volume, R < ‖p‖ → f p = 0)
    (ht : 0 ≤ t) (z : ℂ) (D : ℝ) :
    (x.F.energy.law (z • x.F.expVec f)).real (Ioi D) ≤
      ‖z • x.F.expVec f‖ ^ 2 *
        Real.exp ((pairAmp f f).re * (Real.exp (t * (c.hbar * R)) - 1) - t * D) := by
  let w := Complex.exp (-pairAmp f f / 2)
  have hColumn : z • x.F.expVec f = (z / w) • x.F.D f x.F.o := by
    rw [coherentVacuum_displace x hf, visitSectors_expVec x _ hf, smul_smul]
    change z • x.F.expVec f = (z / w * w) • x.F.expVec f
    rw [div_mul_cancel₀ z (Complex.exp_ne_zero _)]
  have hNorm : ‖x.F.D f x.F.o‖ = 1 := by
    rw [(x.F.D f).norm_map, Fock.o, ← visitSectors_expVec x _ zero_amplitude]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), (visitSectors x).coherent_pair zero_amplitude zero_amplitude]
    simp [pairAmp]
  have hTail := displacedVacuum_energyTail_le_exp x hf hR ht D
  rw [x.F.energy.mass _ _ measurableSet_Ioi] at hTail ⊢
  rw [hColumn, map_smul, norm_smul, norm_smul, hNorm, mul_one, mul_pow]
  exact mul_le_mul_of_nonneg_left hTail (sq_nonneg _)

/-- An ordinary displacement of an existing coherent column uses the
actual shifted amplitude `g + f`, and preserves the column weight. -/
theorem ordinary_displacedCoherent_energyTail_le_exp {R t : ℝ} {g f : Amp}
    (hg : Amplitude g) (hf : Amplitude f)
    (hR : ∀ᵐ p ∂volume, R < ‖p‖ → (g + f) p = 0) (ht : 0 ≤ t) (D : ℝ) :
    (x.F.energy.law (x.F.D g (x.F.expVec f))).real (Ioi D) ≤
      ‖x.F.D g (x.F.expVec f)‖ ^ 2 *
        Real.exp ((pairAmp (g + f) (g + f)).re * (Real.exp (t * (c.hbar * R)) - 1) - t * D) := by
  rw [x.F.ordinary g f hg hf]
  exact coherent_energyTail_le_norm_sq_mul_exp x (amplitude_add hg hf) hR ht _ D

end QG.Scalar.Laboratory
