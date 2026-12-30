import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
import QG.Scalar.Laboratory.Controls.LabPacketEnergy
import QG.Scalar.Scattering.Collision.Occupation.Triple
import QG.Boson.AmpSpace
import QG.Boson.Removal.Modes

/-! Positive one-particle mass away from zero gives an original
free-energy tail in arbitrarily high occupations of a coherent vector. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Laboratory
open ScalarModel QG.Boson QG.Boson.Removal QG.Scalar.Microscopic

variable {c : Constants} (x : Realized c)

private def radialAbove (r : ℝ) : Set Space3 := {k | r ≤ ‖k‖}

private theorem radialAbove_measurable (r : ℝ) : MeasurableSet (radialAbove r) :=
  measurableSet_le measurable_const continuous_norm.measurable

private def restrictAbove (r : ℝ) (f : Amp) : Amp := (radialAbove r).indicator f

/-- The one-particle Lebesgue mass over momenta of norm at least `r`,
summed over the original spin components. -/
def coherentMassAbove (r : ℝ) (f : Amp) : ℝ :=
  ∫ k in {k | r ≤ ‖k‖}, ∑ a, ‖f k a‖ ^ 2

private theorem restrictAbove_amplitude (r : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (restrictAbove r f) := by
  constructor
  · intro a
    have hEq : (fun k => restrictAbove r f k a) =
        (radialAbove r).indicator (fun k => f k a) := by
      funext k
      by_cases hk : k ∈ radialAbove r <;> simp [restrictAbove, hk]
    rw [hEq]
    exact (hf.1 a).indicator (radialAbove_measurable r).nullMeasurableSet
  · filter_upwards [hf.2] with k hk
    by_cases h : k ∈ radialAbove r
    · simpa [restrictAbove, h] using hk
    · simp [restrictAbove, h, Screen]

private theorem pairAmp_self_re (f : Amp) :
    (pairAmp f f).re = ∫ k, ∑ a, ‖f k a‖ ^ 2 := by
  simp only [pairAmp, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    integral_complex_ofReal, Complex.ofReal_re]

private theorem coherentMassAbove_eq_pair (r : ℝ) (f : Amp) :
    coherentMassAbove r f = (pairAmp (restrictAbove r f) (restrictAbove r f)).re := by
  rw [coherentMassAbove, pairAmp_self_re]
  change (∫ k in radialAbove r, ∑ a, ‖f k a‖ ^ 2) = _
  rw [← integral_indicator (radialAbove_measurable r)]
  congr 1
  funext k
  by_cases h : k ∈ radialAbove r <;> simp [restrictAbove, h]

private theorem coherentMassAbove_eq_full {r : ℝ} {f : Amp}
    (hf : ∀ k, ‖k‖ < r → f k = 0) :
    coherentMassAbove r f = (pairAmp f f).re := by
  rw [coherentMassAbove_eq_pair]
  have he : restrictAbove r f = f := by
    funext k
    by_cases hk : k ∈ radialAbove r
    · simp [restrictAbove, hk]
    · rw [restrictAbove, Set.indicator_of_notMem hk, hf k (lt_of_not_ge hk)]
  rw [he]

private theorem coherentEnergyProjection_wave {E : Set ℝ} (hE : MeasurableSet E)
    (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (x.F.energy.P E v) k =
      if (freeTotal c.hbar k).1 ∈ E then x.F.wave n v k else 0 := by
  rw [x.F.totalEnergy E hE]
  exact x.F.particles _ (measurable_fst hE) n v

private theorem freeTotal_ge_of_radialAbove {r : ℝ} {n : ℕ} (k : Shell n)
    (hk : ∀ i, k i ∈ radialAbove r) :
    (n : ℝ) * (c.hbar * r) ≤ (freeTotal c.hbar k).1 := by
  rw [freeTotal_time]
  calc
    _ = ∑ _ : Fin n, c.hbar * r := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hk i) c.quantum.le

private theorem exponential_norm_sq_integral (n : ℕ) {f : Amp} (hf : Amplitude f) :
    (∫ y : Modes n, ‖exponentialSector f n y.1 y.2‖ ^ 2 ∂dm n) =
      (pairAmp f f).re ^ n / n.factorial := by
  rw [sector_integral_sq (exponential_valid hf n), exponential_inner, pair_norm_sq hf]
  norm_cast

private theorem exponential_restrictAbove (r : ℝ) (f : Amp) {n : ℕ}
    (k : Shell n) (a : Spins n) :
    exponentialSector (restrictAbove r f) n k a =
      if ∀ i, k i ∈ radialAbove r then exponentialSector f n k a else 0 := by
  by_cases h : ∀ i, k i ∈ radialAbove r
  · simp [exponentialSector, restrictAbove, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : ∏ l, restrictAbove r f (k l) (a l) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [restrictAbove, hi]
    simp [exponentialSector, h, hz]

/-- Whenever the threshold lies below `n` times the one-particle
energy at radius `r`, the actual `n`-occupation above threshold contains
at least the full product of the one-particle mass at radii at least `r`. -/
theorem coherentEnergyTail_sector_lower {r D : ℝ} {n : ℕ} {f : Amp}
    (hf : Amplitude f) (hD : D < (n : ℝ) * (c.hbar * r)) :
    coherentMassAbove r f ^ n / n.factorial ≤
      ‖x.F.number.P {(n : ℝ)}
        (x.F.energy.P (Ioi D) ((visitSectors x).expVec f))‖ ^ 2 := by
  let v := (visitSectors x).expVec f
  let w := x.F.energy.P (Ioi D) v
  rw [← QG.Scalar.Scattering.sectorInner_projected x n w,
    ← sector_integral_sq (x.F.valid n w), coherentMassAbove_eq_pair,
    ← exponential_norm_sq_integral n (restrictAbove_amplitude r hf)]
  apply integral_mono_ae
    ((sector_memLp (exponential_valid (restrictAbove_amplitude r hf) n)).integrable_norm_pow
      (by decide : (2 : ℕ) ≠ 0))
    ((sector_memLp (x.F.valid n w)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  have he : ∀ᵐ y : Modes n ∂dm n, x.F.wave n w y.1 =
      if (freeTotal c.hbar y.1).1 ∈ Ioi D then x.F.wave n v y.1 else 0 :=
    Measure.quasiMeasurePreserving_fst.ae (coherentEnergyProjection_wave x measurableSet_Ioi n v)
  have hv : ∀ᵐ y : Modes n ∂dm n, x.F.wave n v y.1 = exponentialSector f n y.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((visitSectors x).exponential hf n)
  filter_upwards [he, hv] with y he hv
  rw [exponential_restrictAbove]
  by_cases hk : ∀ i, y.1 i ∈ radialAbove r
  · have hE : (freeTotal c.hbar y.1).1 ∈ Ioi D :=
      hD.trans_le (freeTotal_ge_of_radialAbove y.1 hk)
    rw [ite_eq_left hk, he, ite_eq_left hE, hv]
  · rw [ite_eq_right hk, norm_zero, zero_pow (by decide)]
    exact sq_nonneg _

/-- For an annular amplitude the entire sufficiently high occupation
lies beyond any prescribed finite energy cap. -/
theorem coherentEnergyTail_sector_eq {r D : ℝ} {n : ℕ} {f : Amp}
    (hf : Amplitude f) (hsupp : ∀ k, ‖k‖ < r → f k = 0)
    (hD : D < (n : ℝ) * (c.hbar * r)) :
    ‖x.F.number.P {(n : ℝ)}
        (x.F.energy.P (Ioi D) ((visitSectors x).expVec f))‖ ^ 2 =
      (pairAmp f f).re ^ n / n.factorial := by
  let v := (visitSectors x).expVec f
  let w := x.F.energy.P (Ioi D) v
  rw [← QG.Scalar.Scattering.sectorInner_projected x n w,
    ← sector_integral_sq (x.F.valid n w), ← exponential_norm_sq_integral n hf]
  apply integral_congr_ae
  have he : ∀ᵐ y : Modes n ∂dm n, x.F.wave n w y.1 =
      if (freeTotal c.hbar y.1).1 ∈ Ioi D then x.F.wave n v y.1 else 0 :=
    Measure.quasiMeasurePreserving_fst.ae (coherentEnergyProjection_wave x measurableSet_Ioi n v)
  have hv : ∀ᵐ y : Modes n ∂dm n, x.F.wave n v y.1 = exponentialSector f n y.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((visitSectors x).exponential hf n)
  filter_upwards [he, hv] with y he hv
  by_cases hk : ∀ i, y.1 i ∈ radialAbove r
  · have hE : (freeTotal c.hbar y.1).1 ∈ Ioi D :=
      hD.trans_le (freeTotal_ge_of_radialAbove y.1 hk)
    rw [he, ite_eq_left hE, hv]
  · obtain ⟨i, hi⟩ := not_forall.mp hk
    have hz : ∏ l, f (y.1 l) (y.2 l) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hsupp _ (lt_of_not_ge hi)]
      rfl
    have hZ : exponentialSector f n y.1 y.2 = 0 := by simp [exponentialSector, hz]
    rw [he]
    split_ifs
    · rw [hv]
    · rw [hZ]
      rfl


/-- Positive mass at radii bounded away from zero forces a positive
spectral mass above every finite original free-energy threshold. -/
theorem coherentEnergyTail_positive {r : ℝ} {f : Amp}
    (hf : Amplitude f) (hr : 0 < r) (hMass : 0 < coherentMassAbove r f) (D : ℝ) :
    0 < (x.F.energy.law ((visitSectors x).expVec f)).real (Ioi D) := by
  let v := (visitSectors x).expVec f
  have hscale : 0 < c.hbar * r := mul_pos c.quantum hr
  obtain ⟨n, hn⟩ := exists_nat_gt (D / (c.hbar * r))
  have hD : D < (n : ℝ) * (c.hbar * r) := (div_lt_iff₀ hscale).mp hn
  have hpos : 0 < coherentMassAbove r f ^ n / (n.factorial : ℝ) := by positivity
  have hs := hpos.trans_le (coherentEnergyTail_sector_lower x hf hD)
  rw [x.F.energy.mass _ _ measurableSet_Ioi]
  by_contra! h
  have hz : x.F.energy.P (Ioi D) v = 0 :=
    norm_eq_zero.mp ((sq_eq_zero_iff).mp (le_antisymm h (sq_nonneg _)))
  change 0 < ‖x.F.number.P {(n : ℝ)} (x.F.energy.P (Ioi D) v)‖ ^ 2 at hs
  simp [hz] at hs

/-- A sharp closed cut cannot fix a nonzero scalar multiple of the
original coherent vector if it has positive radial one-particle mass. -/
theorem coherentEnergyCut_not_fixed {r : ℝ} {f : Amp} {z : ℂ}
    (hf : Amplitude f) (hr : 0 < r) (hMass : 0 < coherentMassAbove r f)
    (hz : z ≠ 0) (D : ℝ) :
    x.F.energy.P (Iic D) (z • (visitSectors x).expVec f) ≠ z • (visitSectors x).expVec f := by
  intro h
  let v := (visitSectors x).expVec f
  have hFixed : x.F.energy.P (Iic D) v = v := by
    rw [map_smul] at h
    exact smul_right_injective x.H.E hz h
  have hZero : x.F.energy.P (Ioi D) v = 0 := by
    apply wave_eq_zero
    intro n
    filter_upwards [coherentEnergyProjection_wave x measurableSet_Ioi n v,
      (labEnergyCutoff_iff_wave x D v).mp hFixed n] with k hk hZero
    rw [hk]
    split_ifs with hE
    · exact hZero hE
    · rfl
  have hPos := coherentEnergyTail_positive x hf hr hMass D
  rw [x.F.energy.mass _ _ measurableSet_Ioi] at hPos
  change 0 < ‖x.F.energy.P (Ioi D) v‖ ^ 2 at hPos
  simp [hZero] at hPos

/-- The Weyl-displaced coherent seed has no finite original free-energy
cap when the shifted amplitude has positive mass away from zero. -/
theorem displacedCoherentEnergyCut_not_fixed {r : ℝ} {g f : Amp}
    (hg : Amplitude g) (hf : Amplitude f)
    (hr : 0 < r) (hMass : 0 < coherentMassAbove r (g + f)) (D : ℝ) :
    x.F.energy.P (Iic D) (x.F.D g (x.F.expVec f)) ≠ x.F.D g (x.F.expVec f) := by
  have hgf := amplitude_add hg hf
  rw [x.F.ordinary g f hg hf, ← visitSectors_expVec x _ hgf]
  exact coherentEnergyCut_not_fixed x hgf hr hMass (Complex.exp_ne_zero _) D

/-- The ordinary normalized displacement of the original vacuum by a
nonzero annular amplitude has no finite original free-energy cap. -/
theorem annularDisplacedVacuumEnergyCut_not_fixed {f : Amp}
    (hf : Annular f) (hMass : 0 < (pairAmp f f).re) (D : ℝ) :
    x.F.energy.P (Iic D) (x.F.D f x.F.o) ≠ x.F.D f x.F.o := by
  obtain ⟨hAmp, -, r, R, hr, -, hAnn⟩ := hf
  have hAbove : 0 < coherentMassAbove r f := by
    rw [coherentMassAbove_eq_full fun k hk => hAnn k fun h => hk.not_ge h.1]
    exact hMass
  have hAbove' : 0 < coherentMassAbove r (f + 0) := by simpa only [add_zero] using hAbove
  exact displacedCoherentEnergyCut_not_fixed x hAmp zero_amplitude hr hAbove' D


private theorem coherentVacuum_displace {f : Amp} (hf : Amplitude f) :
    x.F.D f x.F.o = Complex.exp (-pairAmp f f / 2) • (visitSectors x).expVec f := by
  have hz : pairAmp f 0 = 0 := by simp [pairAmp]
  rw [Fock.o, x.F.ordinary f 0 hf zero_amplitude, add_zero, hz, sub_zero,
    visitSectors_expVec x f hf]

/-- The exact Poisson mass of an occupation of the normalized displaced
vacuum survives the upper energy projection when all its momenta have a
sufficient positive lower radius. -/
theorem annularDisplacedVacuumEnergyTail_sector_eq {r D : ℝ} {n : ℕ} {f : Amp}
    (hf : Amplitude f) (hsupp : ∀ k, ‖k‖ < r → f k = 0)
    (hD : D < (n : ℝ) * (c.hbar * r)) :
    ‖x.F.number.P {(n : ℝ)} (x.F.energy.P (Ioi D) (x.F.D f x.F.o))‖ ^ 2 =
      Real.exp (-(pairAmp f f).re) * ((pairAmp f f).re ^ n / n.factorial) := by
  rw [coherentVacuum_displace x hf, map_smul, map_smul, norm_smul, mul_pow,
    coherentEnergyTail_sector_eq x hf hsupp hD, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 3
  rw [pair_norm_sq hf]
  norm_cast
  ring

private theorem annular_mass_pos {f : Amp} (hf : Annular f) (hne : f ≠ 0) :
    0 < (pairAmp f f).re := by
  classical
  have hpt : ∃ k a, f k a ≠ 0 := by
    by_contra! hz
    apply hne
    funext k a
    exact hz k a
  obtain ⟨k, a, hka⟩ := hpt
  let g : Space3 → ℝ := fun p => ‖f p a‖ ^ 2
  have hg : Continuous g := ((hf.2.1 a 0).continuous.norm).pow _
  have hgInt : Integrable g volume := (hf.1.1 a).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hs : IsOpen (Function.support g) :=
    isOpen_ne_fun hg continuous_const
  have hk : k ∈ Function.support g := pow_ne_zero _ (norm_ne_zero_iff.mpr hka)
  have hpos := (integral_pos_iff_support_of_nonneg (f := g) (fun _ => sq_nonneg _) hgInt).mpr
    (hs.measure_pos volume ⟨k, hk⟩)
  rw [pairAmp_self_re]
  apply hpos.trans_le
  exact integral_mono hgInt
    (integrable_finsetSum _ fun b _ => (hf.1.1 b).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    (fun p => Finset.single_le_sum (fun b _ => sq_nonneg ‖f p b‖) (Finset.mem_univ a))

/-- A nonzero smooth annular amplitude already supplies the positive
one-particle mass needed to test every original finite cap. -/
theorem nonzeroAnnularDisplacedVacuumEnergyCut_not_fixed {f : Amp}
    (hf : Annular f) (hne : f ≠ 0) (D : ℝ) :
    x.F.energy.P (Iic D) (x.F.D f x.F.o) ≠ x.F.D f x.F.o :=
  annularDisplacedVacuumEnergyCut_not_fixed x hf (annular_mass_pos hf hne) D

end QG.Scalar.Laboratory
