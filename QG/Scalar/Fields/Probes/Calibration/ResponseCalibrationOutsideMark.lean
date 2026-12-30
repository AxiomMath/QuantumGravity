import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsidePair
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue

/-! A signed unit-energy mark on either of the original outside rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Boson.TensorTests Removal Recognition Scattering
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private countContact_join_preserving from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountFockContact
open private wickVertexDyadic_finset_sectorMass
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSectorSum
open private countSingleVector_norm_sq from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private countOuterRow countOuterRow_continuous from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private outside_raw_screen outside_raw_rows outside_screen_pair from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideRow

/-- Cut the signed unit-energy multiplier to the outside annulus. Since the
row already has this support, the multiplier on the row is unchanged. -/
def responseCalibrationOutsideMark (c : Constants) (s : ℝ) (mark : Option Bool) : Space3 → ℝ :=
  (responseCalibrationOutsideAnnulus s).indicator (responseCalibrationEnergyMark c mark)

private theorem outsideMark_measurable (c : Constants) (s : ℝ) (mark : Option Bool) :
    Measurable (responseCalibrationOutsideMark c s mark) := by
  unfold responseCalibrationOutsideMark
  apply Measurable.indicator _ (responseCalibration_outsideAnnulus_measurable s)
  have h : Measurable (fun k : Space3 => c.hbar * ‖k‖) := measurable_norm.const_mul _
  rcases mark with _ | (_ | _)
  · exact measurable_const
  · exact h.neg
  · exact h

private theorem outsideMark_bound (c : Constants) {s : ℝ} (hs : 0 < s)
    (mark : Option Bool) (p : Space3) :
    |responseCalibrationOutsideMark c s mark p| ≤ responseCalibrationMarkCost c s mark := by
  unfold responseCalibrationOutsideMark
  by_cases hp : p ∈ responseCalibrationOutsideAnnulus s
  · rw [indicator_of_mem hp]
    have h := mul_le_mul_of_nonneg_left (show ‖p‖ ≤ 2*s from hp.2.le) c.quantum.le
    have hNonneg : 0 ≤ c.hbar * ‖p‖ := mul_nonneg c.quantum.le (norm_nonneg p)
    rcases mark with _ | (_ | _)
    · simp [responseCalibrationEnergyMark, responseCalibrationMarkCost]
    all_goals simpa [responseCalibrationEnergyMark, responseCalibrationMarkCost, abs_of_nonneg hNonneg] using h
  · rw [indicator_of_notMem hp, abs_zero]
    exact responseCalibrationMarkCost_nonneg c hs.le mark

/-- The marked physical mode uses the same projected Cartesian component
as the unmarked outside row. -/
def responseCalibrationOutsideMarkedProbe (c : Constants) (s r : ℝ) (B : Set Space3)
    (mark : Option Bool) (a : Component) : Amp :=
  weightedAmp (responseCalibrationOutsideProbe c.hbar s r B a) (responseCalibrationOutsideMark c s mark)

private theorem outsideMarkedProbe_amplitude (c : Constants) {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    {B : Set Space3} (hB : MeasurableSet B) (mark : Option Bool) (a : Component) :
    Amplitude (responseCalibrationOutsideMarkedProbe c s r B mark a) :=
  (calibration_weight_bound (responseCalibration_outsideProbe_amplitude c.quantum.le hs hr hB a)
    (outsideMark_measurable c s mark) (responseCalibrationMarkCost_nonneg c hs.le mark)
    (outsideMark_bound c hs mark)).1

/-- The screened marked annihilator on the original Hilbert space, with
unitary inverse Fourier normalization in the removed momentum. -/
def responseCalibrationOutsideMarkedRow {H : Hilbert} (S : Sectors H) (n : ℕ)
    (c : Constants) {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) {B : Set Space3} (hB : MeasurableSet B)
    (mark : Option Bool) (v : H.E) (a : Spins 1) (b : Space3) : H.E :=
  (fourierNormalization : ℂ) • countOuterRow S n (outsideMarkedProbe_amplitude c hs hr hB mark (a 0)) v (-b)

/-- Inverse Fourier column with the original spectator and Cartesian spin. -/
def responseCalibrationOutsideMarkedCartesian {n : ℕ} (c : Constants) (s r : ℝ) (B : Set Space3)
    (mark : Option Bool) (u : Sector (1+n)) (i : Spins 1) (p : Modes n × Space3) : ℂ :=
  responseCalibrationOutsideFourier
    (fun k => (((responseCalibrationOutsideMark c s mark k *
      responseCalibrationOutsideWeight c.hbar s r B k : ℝ) : ℂ) * raw u ((fun _ => k), i) p.1)) p.2

private theorem outsideMarkedCartesian_le {n : ℕ} (c : Constants) {s r : ℝ} (hs : 0 < s)
    (hr : 0 ≤ r) {B : Set Space3} (hB : MeasurableSet B)
    (mark : Option Bool) {u : Sector (1+n)} (hu : SymmetricSector u) :
    (∀ i : Spins 1, MemLp (responseCalibrationOutsideMarkedCartesian c s r B mark u i) 2 ((dm n).prod volume)) ∧
    (∑ i : Spins 1, ∫ p, ‖responseCalibrationOutsideMarkedCartesian c s r B mark u i p‖^2 ∂(dm n).prod volume) ≤
      (responseCalibrationMarkCost c s mark)^2 *
        (∑ i : Spins 1, ∫ p, ‖responseCalibrationOutsideCartesian c.hbar s r B u i p‖^2 ∂(dm n).prod volume) := by
  let f (p : Space3) : ℂ := (responseCalibrationOutsideWeight c.hbar s r B p : ℂ)
  let G (p : Space3) : ℂ := (responseCalibrationOutsideMark c s mark p : ℂ)
  let C := responseCalibrationMarkCost c s mark
  let D := 2 * c.hbar * (min 1 s⁻¹ * s) / r^2
  have hquantum := c.quantum.le
  have hD : 0 ≤ D := by positivity
  have hF : MemLp f 2 volume := responseCalibration_outsideWeight_memLp hquantum hs hr hB
  have hG : Measurable G := (outsideMark_measurable c s mark).complex_ofReal
  have hGle (p : Space3) : ‖G p‖ ≤ C := by
    simpa only [G, Complex.norm_real, Real.norm_eq_abs] using outsideMark_bound c hs mark p
  have hSup (p : Space3) : ‖f p‖ ≤ Real.sqrt D := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hD]
    simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (responseCalibration_outsideWeight_sq_le hquantum hs B p).trans
      (mul_le_of_le_one_right hD (by split <;> norm_num))
  have hGF : MemLp (fun p => G p * f p) 2 volume := by
    refine (hF.norm.const_mul C).mono' (hG.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hGle p) (norm_nonneg _)
  let U (p : (Modes n × Space3) × Spins 1) := raw u ((fun _ => p.1.2), p.2) p.1.1
  have huU : MemLp U 2 (((dm n).prod volume).prod Measure.count) :=
    ((sector_memLp hu).comp_measurePreserving (countContact_join_preserving n)).const_mul _
  have huI := huU.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have huRow (i : Spins 1) : MemLp (fun p => U (p,i)) 2 ((dm n).prod volume) :=
    (memLp_two_iff_integrable_sq_norm
      (Measure.ae_count_iff.mp huU.aestronglyMeasurable.prodMk_right i)).mpr
      (Measure.ae_count_iff.mp huI.prod_left_ae i)
  have hNormF (i : Spins 1) := responseCalibration_outsideFourier_plancherel hF (huRow i)
    (ae_of_all _ hSup)
  have hNormG (i : Spins 1) := responseCalibration_outsideFourier_plancherel hGF (huRow i)
    (ae_of_all _ fun p => by
      rw [norm_mul]
      exact mul_le_mul (hGle p) (hSup p) (norm_nonneg _) (responseCalibrationMarkCost_nonneg c hs.le mark))
  have hfreal (p : Space3) : conj (f p) = f p := Complex.conj_ofReal _
  have hGreal (p : Space3) : conj (G p) = G p := Complex.conj_ofReal _
  simp only [map_mul, hfreal, hGreal] at hNormG
  simp only [hfreal] at hNormF
  have hEqG (i : Spins 1) :
      (fun p => responseCalibrationOutsideFourier (fun k => (G k * f k) * U ((p.1,k),i)) p.2) =
        responseCalibrationOutsideMarkedCartesian c s r B mark u i := by
    funext p
    simp only [responseCalibrationOutsideMarkedCartesian, G, f, U, Complex.ofReal_mul]
  have hIq (i : Spins 1) :
      MemLp (fun p => f p.2 * U (p,i)) 2 ((dm n).prod volume) := by
    have hQ := Measure.quasiMeasurePreserving_snd (μ := dm n) (ν := (volume : Measure Space3))
    refine ((huRow i).norm.const_mul (Real.sqrt D)).mono'
      ((hF.aestronglyMeasurable.comp_quasiMeasurePreserving hQ).mul (huRow i).aestronglyMeasurable) ?_
    exact ae_of_all _ fun p => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hSup p.2) (norm_nonneg _)
  have hIp (i : Spins 1) :
      MemLp (fun p => (G p.2 * f p.2) * U (p,i)) 2 ((dm n).prod volume) := by
    have hQ := Measure.quasiMeasurePreserving_snd (μ := dm n) (ν := (volume : Measure Space3))
    refine ((hIq i).norm.const_mul C).mono'
      ((hGF.aestronglyMeasurable.comp_quasiMeasurePreserving hQ).mul (huRow i).aestronglyMeasurable) ?_
    exact ae_of_all _ fun p => by
      rw [mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_right (hGle p.2) (norm_nonneg _)
  refine ⟨fun i => hEqG i ▸ (hNormG i).1, ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← hEqG i, (hNormG i).2]
  change (∫ p, ‖(G p.2 * f p.2) * U (p,i)‖^2 ∂(dm n).prod volume) ≤
    C^2 * ∫ p, ‖responseCalibrationOutsideFourier (fun k => f k * U ((p.1,k),i)) p.2‖^2
      ∂(dm n).prod volume
  rw [(hNormF i).2, ← integral_const_mul]
  refine integral_mono_ae ((hIp i).integrable_norm_pow (by decide))
    (((hIq i).integrable_norm_pow (by decide)).const_mul _) ?_
  filter_upwards with p
  rw [mul_assoc, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hGle p.2) 2) (sq_nonneg _)

private theorem outsideMarked_screen_pair {n : ℕ} (c : Constants) {s r : ℝ} (hs : 0 < s)
    (B : Set Space3) (mark : Option Bool) {u : Sector (1+n)} (a : Spins 1) (x : Modes n) (k : Space3)
    (hS : Screen k (fun d => raw u ((fun _ => k), fun _ => d) x)) :
    (∑ i : Spins 1, conj (responseCalibrationOutsideMarkedProbe c s r B mark (a 0) k (i 0)) *
      raw u ((fun _ => k), i) x) =
      ((responseCalibrationOutsideMark c s mark k * responseCalibrationOutsideWeight c.hbar s r B k : ℝ) : ℂ) *
        raw u ((fun _ => k),a) x := by
  simp only [responseCalibrationOutsideMarkedProbe, weightedAmp, Pi.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal, mul_assoc, ← Finset.mul_sum]
  rw [outside_screen_pair hs B a x k hS, Complex.ofReal_mul, mul_assoc]

set_option maxHeartbeats 600000 in
/-- The screened marked annihilator has exactly the signed marked
Cartesian row on the unmodified spectator carrier. -/
theorem responseCalibration_outsideMarkedRow_wave {H : Hilbert} (S : Sectors H) (n : ℕ)
    (c : Constants) {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) {B : Set Space3} (hB : MeasurableSet B)
    (mark : Option Bool) (v : H.E) (a : Spins 1) (b : Space3) :
    ∀ᵐ x : Modes n ∂dm n, S.wave n (responseCalibrationOutsideMarkedRow S n c hs hr hB mark v a b) x.1 x.2 =
      responseCalibrationOutsideMarkedCartesian c s r B mark (S.wave (1+n) v) a (x,b) := by
  let u := S.wave (1+n) v
  let f := responseCalibrationOutsideMarkedProbe c s r B mark (a 0)
  let hf : Amplitude f := outsideMarkedProbe_amplitude c hs hr hB mark (a 0)
  let A := countOuterRow S n hf v (-b)
  have hφ : Measurable (fun k : Space3 => cis (-⟪k,-b⟫_ℝ)) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_id.inner measurable_const).neg))
  have hFour := relativeEntry_countAnnihilation_translated S n hf v (-b)
  have hS := Measure.ae_ae_of_ae_prod (outside_raw_screen (S.valid (1+n) v))
  let hp := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell n)))
    (ν := (Measure.count : Measure (Spins n)))
  filter_upwards [hp.ae (S.wave_smul n (fourierNormalization : ℂ) A), hp.ae hFour,
    hS, outside_raw_rows (S.valid (1+n) v)] with x hlin hx hScr hxRow
  change S.wave n ((fourierNormalization : ℂ) • A) x.1 x.2 = _
  rw [hlin]
  change (fourierNormalization : ℂ) * S.wave n A x.1 x.2 = _
  have hax : S.wave n A x.1 x.2 = _ := hx x.2
  rw [hax]
  change (fourierNormalization : ℂ) * (∑ i : Spins 1, ∫ k,
      cis (-⟪k,-b⟫_ℝ) * (conj (f k (i 0)) * raw u ((fun _ => k),i) x)) =
    (fourierNormalization : ℂ) * ∫ k,
      cis (-⟪k,-b⟫_ℝ) * (((responseCalibrationOutsideMark c s mark k *
        responseCalibrationOutsideWeight c.hbar s r B k : ℝ) : ℂ) * raw u ((fun _ => k),a) x)
  congr 1
  rw [← integral_finsetSum _ (fun i _ => ?_)]
  · apply integral_congr_ae
    filter_upwards [hScr] with k hk
    rw [← Finset.mul_sum, outsideMarked_screen_pair c hs B mark a x k hk]
  · exact ((hf.1 (i 0)).star.integrable_mul (hxRow i)).bdd_mul (c := 1)
      hφ.aestronglyMeasurable (ae_of_all _ fun k => by simp [cis, Complex.norm_exp_I_mul_ofReal])

private theorem outsideMarked_norm_sq {H : Hilbert} (S : Sectors H) (n : ℕ)
    (c : Constants) {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) {B : Set Space3} (hB : MeasurableSet B)
    (mark : Option Bool) (v : H.E) (a : Spins 1) (b : Space3) :
    ‖responseCalibrationOutsideMarkedRow S n c hs hr hB mark v a b‖^2 =
      ∫ x : Modes n, ‖responseCalibrationOutsideMarkedCartesian c s r B mark (S.wave (1+n) v) a (x,b)‖^2 ∂dm n := by
  let f := responseCalibrationOutsideMarkedProbe c s r B mark (a 0)
  let hf : Amplitude f := outsideMarkedProbe_amplitude c hs hr hB mark (a 0)
  let A := countOuterRow S n hf v (-b)
  let K := relativeEntry_countProbe f (-b)
  have hw : S.wave n A =ᵐ[volume] relativeEntry_countContract K (S.wave (1+n) v) :=
    relativeEntry_countAnnihilation_wave S n (relativeEntry_countProbe_memLp hf (-b)) v
  have hA : ‖A‖^2 = (sectorInner (S.wave n A) (S.wave n A)).re := by
    rw [sectorInner_congr hw hw]
    exact countSingleVector_norm_sq S (relativeEntry_countContract_valid (S.valid (1+n) v)
      (relativeEntry_countProbe_memLp hf (-b)))
  change ‖(fourierNormalization : ℂ) • A‖^2 = _
  rw [norm_smul, mul_pow, hA, ← sector_integral_sq (S.valid n A), ← integral_const_mul]
  apply integral_congr_ae
  let hp := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell n)))
    (ν := (Measure.count : Measure (Spins n)))
  filter_upwards [responseCalibration_outsideMarkedRow_wave S n c hs hr hB mark v a b,
    hp.ae (S.wave_smul n (fourierNormalization : ℂ) A)] with x hx hlin
  rw [← hx]
  change ‖(fourierNormalization : ℂ)‖^2 * ‖S.wave n A x.1 x.2‖^2 =
    ‖S.wave n ((fourierNormalization : ℂ) • A) x.1 x.2‖^2
  rw [hlin]
  change _ = ‖(fourierNormalization : ℂ) • S.wave n A x.1 x.2‖^2
  rw [norm_smul, mul_pow]

/-- A signed energy insertion on an outside column costs at most the
unit-energy upper endpoint of the same annulus. This bounds both choices
of sign and uses the original physical count and total-sector wave. -/
theorem responseCalibration_outsideMarkedRow_sector_sq_le {H : Hilbert} (S : Sectors H) (n K : ℕ)
    (c : Constants) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) {B : Set Space3} (hB : MeasurableSet B)
    (mark : Option Bool) (v : H.E)
    (hv : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
      (responseCalibration_outsideAnnulus_measurable s)).spectral S).P {(K : ℝ)} v = v) :
    let R := responseCalibrationOutsideMarkedRow S n c hs hr.le hB mark v
    (∀ i : Spins 1, MemLp (R i) 2 volume) ∧
      (∑ i : Spins 1, ∫ b, ‖R i b‖^2) ≤ (responseCalibrationMarkCost c s mark)^2 *
        ((2 * c.hbar * (min 1 s⁻¹ * s) / r^2) * K *
          (sectorInner (S.wave (1+n) v) (S.wave (1+n) v)).re) := by
  intro R
  let F := responseCalibrationOutsideMarkedCartesian c s r B mark (S.wave (1+n) v)
  obtain ⟨hCart, hLe⟩ := outsideMarkedCartesian_le c hs hr.le hB mark (S.valid (1+n) v)
  have hInt (i : Spins 1) := (hCart i).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hNorm (i : Spins 1) (b : Space3) : ‖R i b‖^2 = ∫ x, ‖F i (x,b)‖^2 ∂dm n :=
    outsideMarked_norm_sq S n c hs hr.le hB mark v i b
  refine ⟨fun i => ?_, ?_⟩
  · have hCont : Continuous (R i) := (continuous_const.smul
        ((countOuterRow_continuous S c.quantum.ne' n
          (outsideMarkedProbe_amplitude c hs hr.le hB mark (i 0)) v).comp continuous_neg))
    exact (memLp_two_iff_integrable_sq_norm hCont.aestronglyMeasurable).mpr
      (by simpa only [hNorm] using (hInt i).integral_prod_right)
  · have hE (i : Spins 1) : (∫ b, ‖R i b‖^2) = ∫ p, ‖F i p‖^2 ∂(dm n).prod volume := by
      simp_rw [hNorm]
      exact (integral_prod_symm _ (hInt i)).symm
    simp_rw [hE]
    exact hLe.trans (mul_le_mul_of_nonneg_left
      (responseCalibration_outsideCartesian_sector_le S n K c.quantum.le hs hr.le hB v hv) (sq_nonneg _))

/-- Both signed columns have the same price even after summing all total
occupations of the original annular count sector. -/
theorem responseCalibration_outsideMarkedRow_sq_le {H : Hilbert} (S : Sectors H) (K : ℕ)
    (c : Constants) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) {B : Set Space3} (hB : MeasurableSet B)
    (mark : Option Bool) (v : H.E)
    (hv : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
      (responseCalibration_outsideAnnulus_measurable s)).spectral S).P {(K : ℝ)} v = v) :
    let R (n : ℕ) := responseCalibrationOutsideMarkedRow S n c hs hr.le hB mark v
    let a (n : ℕ) := ∑ i : Spins 1, ∫ b, ‖R n i b‖^2
    (∀ n i, MemLp (R n i) 2 volume) ∧ Summable a ∧
      (∑' n, a n) ≤ (responseCalibrationMarkCost c s mark)^2 *
        ((2 * c.hbar * (min 1 s⁻¹ * s) / r^2) * K * ‖v‖^2) := by
  intro R a
  let C := (responseCalibrationMarkCost c s mark)^2 * ((2 * c.hbar * (min 1 s⁻¹ * s) / r^2) * K)
  have hbar := c.quantum.le
  have hC : 0 ≤ C := by positivity
  have hb (n : ℕ) := responseCalibration_outsideMarkedRow_sector_sq_le S n K c hs hr hB mark v hv
  have ha (n : ℕ) : 0 ≤ a n := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hFin (D : Finset ℕ) : (∑ n ∈ D, a n) ≤ C * ‖v‖^2 := by
    calc
      _ ≤ ∑ n ∈ D, C * (sectorInner (S.wave (1+n) v) (S.wave (1+n) v)).re := by
        apply Finset.sum_le_sum
        intro n _
        simpa only [C, mul_assoc] using (hb n).2
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (wickVertexDyadic_finset_sectorMass S v
          (f := fun n => 1+n) (fun _ _ h => Nat.add_left_cancel h) D) hC
  exact ⟨fun n => (hb n).1, summable_of_sum_le ha hFin,
    by simpa only [C, mul_assoc] using Real.tsum_le_of_sum_le ha hFin⟩

/-- The two outside placements in the seven-slot commutator now use the
same integrated pair budget, with the appropriate signed mark on the
selected side. A missing mark has cost one. -/
theorem responseCalibration_integrateMarkedOutsidePair {H : Hilbert} (S : Sectors H)
    (m n K K' : ℕ) (c : Constants) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    {B : Set Space3} (hB : MeasurableSet B) (x y : H.E) (markX markY : Option Bool)
    (hx : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
      (responseCalibration_outsideAnnulus_measurable s)).spectral S).P {(K : ℝ)} x = x)
    (hy : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
      (responseCalibration_outsideAnnulus_measurable s)).spectral S).P {(K' : ℝ)} y = y)
    {F : Spins 1 → Space3 → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hF : ∀ i, AEStronglyMeasurable (F i) volume)
    (hForm : ∀ i, ∀ᵐ b ∂volume, ‖F i b‖ ≤ D *
      (‖responseCalibrationOutsideMarkedRow S m c hs hr.le hB markX x i b‖ *
        ‖responseCalibrationOutsideMarkedRow S n c hs hr.le hB markY y i b‖)) :
    (∀ i, Integrable (F i)) ∧
      ‖∑ i : Spins 1, ∫ b, F i b‖ ≤
        (responseCalibrationMarkCost c s markX * responseCalibrationMarkCost c s markY) *
        (D * Real.sqrt ((2 * c.hbar * (min 1 s⁻¹ * s) / r^2) * K *
          (sectorInner (S.wave (1+m) x) (S.wave (1+m) x)).re) *
          Real.sqrt ((2 * c.hbar * (min 1 s⁻¹ * s) / r^2) * K' *
          (sectorInner (S.wave (1+n) y) (S.wave (1+n) y)).re)) := by
  have hX := responseCalibration_outsideMarkedRow_sector_sq_le S m K c hs hr hB markX x hx
  have hY := responseCalibration_outsideMarkedRow_sector_sq_le S n K' c hs hr hB markY y hy
  obtain ⟨hInt, hbound⟩ := responseCalibration_integrateOutsidePair hD hX.1 hY.1 hF hForm
  refine ⟨hInt, hbound.trans ?_⟩
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hX.2) hD)
    (Real.sqrt_le_sqrt hY.2) (Real.sqrt_nonneg _) (mul_nonneg hD (Real.sqrt_nonneg _))).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg (responseCalibrationMarkCost c s markX)),
    Real.sqrt_mul (sq_nonneg (responseCalibrationMarkCost c s markY)),
    Real.sqrt_sq (responseCalibrationMarkCost_nonneg c hs.le markX),
    Real.sqrt_sq (responseCalibrationMarkCost_nonneg c hs.le markY)]
  ring

private theorem outsideMarkedProbe_none (c : Constants) (s r : ℝ) (B : Set Space3) (a : Component) :
    responseCalibrationOutsideMarkedProbe c s r B none a =
      responseCalibrationOutsideProbe c.hbar s r B a := by
  funext p d
  change (responseCalibrationOutsideMark c s none p : ℂ) *
    responseCalibrationOutsideProbe c.hbar s r B a p d = _
  by_cases hp : p ∈ responseCalibrationOutsideAnnulus s
  · simp [responseCalibrationOutsideMark, responseCalibrationEnergyMark, indicator_of_mem hp]
  · have h : p ∉ responseCalibrationOutsideAnnulus s ∩ B := fun h => hp h.1
    simp [responseCalibrationOutsideProbe, responseCalibrationOutsideWeight, indicator_of_notMem h]

/-- When the other outside leg carries the sole insertion, the unmarked
leg is literally the previously checked physical row. -/
theorem responseCalibration_outsideMarkedRow_none {H : Hilbert} (S : Sectors H) (n : ℕ)
    (c : Constants) {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) {B : Set Space3} (hB : MeasurableSet B)
    (v : H.E) (a : Spins 1) (b : Space3) :
    responseCalibrationOutsideMarkedRow S n c hs hr hB none v a b =
      responseCalibrationOutsideRow S n c.quantum.le hs hr hB v a b := by
  have hEq {f f' : Amp} (hf : Amplitude f) (hf' : Amplitude f') (h : f = f') :
      countOuterRow S n hf v (-b) = countOuterRow S n hf' v (-b) := by
    subst f'
    rfl
  exact congrArg ((fourierNormalization : ℂ) • ·)
    (hEq (outsideMarkedProbe_amplitude c hs hr hB none (a 0))
      (responseCalibration_outsideProbe_amplitude c.quantum.le hs hr hB (a 0))
      (outsideMarkedProbe_none c s r B (a 0)))

end QG.Scalar.Fields
