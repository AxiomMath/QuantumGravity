import QG.Scalar.Laboratory.Controls.LabSectorCap
import QG.Scalar.Laboratory.Dials.LabCoherentUpperTail

/-! Sharp-cap distance budgets for coherent columns on scalar or radial
legs disjoint from the installed clock, with the original stock weights. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Microscopic Canonical.InstalledSupply
open private coherentVacuum_displace from QG.Scalar.Laboratory.Dials.LabCoherentEnergyTail

variable {c : Constants} {x : Realized c} {r : ℕ}

private theorem coherent_smul_legSupport {allowed : Space3 → Component → Prop}
    {f : Amp} (hf : Amplitude f)
    (hLeg : ∀ᵐ p ∂volume, ∀ a, f p a ≠ 0 → allowed p a) (z : ℂ) :
    DialSectorLegSupport allowed (z • x.F.expVec f) := by
  intro n
  have hWave : x.F.wave n (z • x.F.expVec f) =ᵐ[volume] z • exponentialSector f n :=
    ((visitSectors x).wave_smul n z (x.F.expVec f)).trans
      ((x.F.exponential f hf n).const_smul z)
  have hEval (j : Fin n) := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => (volume : Measure Space3)) j).ae hLeg
  filter_upwards [hWave, ae_all_iff.mpr hEval] with k hk hAllowed a ha j
  apply hAllowed j (a j)
  intro hz
  have hProduct : ∏ i, f (k i) (a i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hz
  exact ha (by rw [hk]; simp [exponentialSector, hProduct])

private theorem displacedVacuum_smul_eq_expVec {f : Amp} (hf : Amplitude f) (z : ℂ) :
    z • x.F.D f x.F.o = (z * Complex.exp (-pairAmp f f / 2)) • x.F.expVec f := by
  rw [coherentVacuum_displace x hf, visitSectors_expVec x _ hf, smul_smul]

private theorem displacedVacuum_norm (f : Amp) : ‖x.F.D f x.F.o‖ = 1 := by
  rw [(x.F.D f).norm_map, Fock.o, ← visitSectors_expVec x _ zero_amplitude]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), (visitSectors x).coherent_pair zero_amplitude zero_amplitude]
  simp [pairAmp]

private theorem energy_tail_real_smul (v : x.H.E) (z : ℂ) (d : ℝ) :
    (x.F.energy.law (z • v)).real (Ioi d) = ‖z‖ ^ 2 * (x.F.energy.law v).real (Ioi d) := by
  rw [x.F.energy.mass _ _ measurableSet_Ioi, map_smul, norm_smul, mul_pow,
    ← x.F.energy.mass _ _ measurableSet_Ioi]

variable (B : Canonical.Timing.DialBank x r) (T : Columns x.H (Clock r → ℕ))
  (hRange : range (T.V 0) =
    (dialOrthogonalCoherentSpan (visitSectors x) (clockAmp B) : Set x.H.E))
  {K : Set ℝ} (hClock : ∀ s k, ∀ᵐ p ∂volume, ‖p‖ ∈ K → B.f s k p = 0)

include hRange hClock in
/-- The nearest vector in the installed capped zero-clock space is the
original sharp-energy projection of the coherent column. The condition
on radii covers both clock orientations. -/
theorem zeroClockCapProjection_coherent_smul_eq_energy
    {f : Amp} (hf : Amplitude f)
    (hLeg : ∀ᵐ p ∂volume, ∀ a, f p a ≠ 0 → (a = sc ∨ ‖p‖ ∈ K))
    (z : ℂ) (d : ℝ) :
    zeroClockCapProjection T d (z • x.F.expVec f) =
      x.F.energy.P (Iic d) (z • x.F.expVec f) :=
  (zeroClockCapProjection_eq_energy_iff T d _).mpr
    (energyProjection_mem_zeroClockRange_of_scalar_or_radial B T hRange hClock
      (coherent_smul_legSupport hf hLeg z) d)

include hRange hClock in
/-- The cap budget for the exponential-vector representation retains its
actual squared norm, including any normalization or column weight. -/
theorem zeroClockCapProjection_coherent_smul_error_sq_le_exp
    {f : Amp} (hf : Amplitude f)
    (hLeg : ∀ᵐ p ∂volume, ∀ a, f p a ≠ 0 → (a = sc ∨ ‖p‖ ∈ K))
    {R t : ℝ} (hR : ∀ᵐ p ∂volume, R < ‖p‖ → f p = 0) (ht : 0 ≤ t)
    (z : ℂ) (d : ℝ) :
    ‖z • x.F.expVec f - zeroClockCapProjection T d (z • x.F.expVec f)‖ ^ 2 ≤
      ‖z • x.F.expVec f‖ ^ 2 * Real.exp
        ((pairAmp f f).re * (Real.exp (t * (c.hbar * R)) - 1) - t * d) := by
  have hPreserved := (zeroClockCapProjection_eq_energy_iff T d _).mp
    (zeroClockCapProjection_coherent_smul_eq_energy B T hRange hClock hf hLeg z d)
  rw [zeroClockCapProjection_error_sq_of_preserved T d _ hPreserved]
  exact coherent_energyTail_le_norm_sq_mul_exp x hf hR ht z d

include hRange hClock in
/-- The exact squared distance for a scalar multiple of the actual ordinary
displaced vacuum is its original strict free-energy tail mass. -/
theorem zeroClockCapProjection_displacedVacuum_smul_error_sq
    {f : Amp} (hf : Amplitude f)
    (hLeg : ∀ᵐ p ∂volume, ∀ a, f p a ≠ 0 → (a = sc ∨ ‖p‖ ∈ K))
    (z : ℂ) (d : ℝ) :
    ‖z • x.F.D f x.F.o - zeroClockCapProjection T d (z • x.F.D f x.F.o)‖ ^ 2 =
      (x.F.energy.law (z • x.F.D f x.F.o)).real (Ioi d) := by
  rw [displacedVacuum_smul_eq_expVec hf z]
  exact zeroClockCapProjection_error_sq_of_preserved T d _
    (energyProjection_mem_zeroClockRange_of_scalar_or_radial B T hRange hClock
      (coherent_smul_legSupport hf hLeg _) d)

include hRange hClock in
/-- The coherent Chernoff bound retains the squared scalar weight of the
original column. The energy cutoff and the installed clock chart are fixed. -/
theorem zeroClockCapProjection_displacedVacuum_smul_error_sq_le_exp
    {f : Amp} (hf : Amplitude f)
    (hLeg : ∀ᵐ p ∂volume, ∀ a, f p a ≠ 0 → (a = sc ∨ ‖p‖ ∈ K))
    {R t : ℝ} (hR : ∀ᵐ p ∂volume, R < ‖p‖ → f p = 0) (ht : 0 ≤ t)
    (z : ℂ) (d : ℝ) :
    ‖z • x.F.D f x.F.o - zeroClockCapProjection T d (z • x.F.D f x.F.o)‖ ^ 2 ≤
      ‖z‖ ^ 2 * Real.exp ((pairAmp f f).re * (Real.exp (t * (c.hbar * R)) - 1) - t * d) := by
  rw [zeroClockCapProjection_displacedVacuum_smul_error_sq B T hRange hClock hf hLeg z d,
    energy_tail_real_smul]
  exact mul_le_mul_of_nonneg_left (displacedVacuum_energyTail_le_exp x hf hR ht _) (sq_nonneg _)

include hRange hClock in
/-- A single prescribed cap bounds the distance of the weighted coherent
column in terms of its original squared norm. -/
theorem zeroClockCapProjection_displacedVacuum_smul_error_sq_le_of_cap
    {f : Amp} (hf : Amplitude f)
    (hLeg : ∀ᵐ p ∂volume, ∀ a, f p a ≠ 0 → (a = sc ∨ ‖p‖ ∈ K))
    {R t Λ η d : ℝ} (hR : ∀ᵐ p ∂volume, R < ‖p‖ → f p = 0)
    (hR0 : 0 ≤ R) (ht : 0 < t) (hRate : (pairAmp f f).re ≤ Λ) (hη : 0 < η)
    (hd : (Λ * (Real.exp (t * (c.hbar * R)) - 1) - Real.log η) / t ≤ d) (z : ℂ) :
    ‖z • x.F.D f x.F.o - zeroClockCapProjection T d (z • x.F.D f x.F.o)‖ ^ 2 ≤
      ‖z • x.F.D f x.F.o‖ ^ 2 * η := by
  rw [zeroClockCapProjection_displacedVacuum_smul_error_sq B T hRange hClock hf hLeg z d,
    energy_tail_real_smul, norm_smul, displacedVacuum_norm f, mul_one]
  exact mul_le_mul_of_nonneg_left
    (displacedVacuum_energyTail_le_of_cap x hf hR hR0 ht hRate hη hd) (sq_nonneg _)

include hRange hClock in
/-- The normalized coherent vector has squared distance at most the
prescribed budget at the same cap. -/
theorem zeroClockCapProjection_displacedVacuum_error_sq_le_of_cap
    {f : Amp} (hf : Amplitude f)
    (hLeg : ∀ᵐ p ∂volume, ∀ a, f p a ≠ 0 → (a = sc ∨ ‖p‖ ∈ K))
    {R t Λ η d : ℝ} (hR : ∀ᵐ p ∂volume, R < ‖p‖ → f p = 0)
    (hR0 : 0 ≤ R) (ht : 0 < t) (hRate : (pairAmp f f).re ≤ Λ) (hη : 0 < η)
    (hd : (Λ * (Real.exp (t * (c.hbar * R)) - 1) - Real.log η) / t ≤ d) :
    ‖x.F.D f x.F.o - zeroClockCapProjection T d (x.F.D f x.F.o)‖ ^ 2 ≤ η := by
  simpa only [one_smul, displacedVacuum_norm f, one_pow, one_mul] using
    zeroClockCapProjection_displacedVacuum_smul_error_sq_le_of_cap B T hRange hClock
      hf hLeg hR hR0 ht hRate hη hd (1 : ℂ)

include hRange hClock in
/-- A common sharp cap bounds the summed squared errors of the original
coherent columns by their total squared-norm mass times the budget.
A normalized mixed stock has total mass one. -/
theorem zeroClockCapProjection_coherentStock_tsum_le_of_cap
    {ι : Type} (u : ι → x.H.E) {f : ι → Amp} {z : ι → ℂ}
    (hu : ∀ j, u j = z j • x.F.D (f j) x.F.o) (hf : ∀ j, Amplitude (f j))
    (hLeg : ∀ j, ∀ᵐ p ∂volume, ∀ a, f j p a ≠ 0 → (a = sc ∨ ‖p‖ ∈ K))
    {R t Λ η d W : ℝ} (hR : ∀ j, ∀ᵐ p ∂volume, R < ‖p‖ → f j p = 0)
    (hR0 : 0 ≤ R) (ht : 0 < t) (hRate : ∀ j, (pairAmp (f j) (f j)).re ≤ Λ) (hη : 0 < η)
    (hd : (Λ * (Real.exp (t * (c.hbar * R)) - 1) - Real.log η) / t ≤ d)
    (hStock : HasSum (fun j => ‖u j‖ ^ 2) W) :
    (∑' j, ENNReal.ofReal (‖u j - zeroClockCapProjection T d (u j)‖ ^ 2)) ≤
      ENNReal.ofReal (W * η) := by
  have hW : 0 ≤ W := hStock.tsum_eq ▸ tsum_nonneg (fun j => sq_nonneg ‖u j‖)
  calc
    _ ≤ ∑' j, ENNReal.ofReal (‖u j‖ ^ 2 * η) := by
      apply ENNReal.tsum_le_tsum
      intro j
      apply ENNReal.ofReal_le_ofReal
      rw [hu j]
      exact zeroClockCapProjection_displacedVacuum_smul_error_sq_le_of_cap B T hRange hClock
        (hf j) (hLeg j) (hR j) hR0 ht (hRate j) hη hd (z j)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
        (fun j => sq_nonneg ‖u j‖) hStock.summable, hStock.tsum_eq, ← ENNReal.ofReal_mul hW]

end QG.Scalar.Laboratory
