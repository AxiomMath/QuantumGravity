import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideCartesian
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSectorSum

/-! The outside row as the original normalized physical annihilator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Boson.TensorTests Removal Recognition
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private countContact_join_preserving from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountFockContact
open private countOneMode countOneMode_preserving countSingleVector countSingleVector_norm_sq
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private countContract_rows from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private countOuterRow countOuterRow_continuous
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private wickVertexDyadic_finset_sectorMass
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSectorSum

/-- The screened physical annihilator includes the inverse angular Fourier normalization
and is evaluated at the negative translate, giving the positive inverse phase. -/
def responseCalibrationOutsideRow {H : Hilbert} (S : Sectors H) (n : ℕ)
    {hbar s r : ℝ} (hh : 0 ≤ hbar) (hs : 0 < s) (hr : 0 ≤ r)
    {B : Set Space3} (hB : MeasurableSet B) (v : H.E) (a : Spins 1) (b : Space3) : H.E :=
  (fourierNormalization : ℂ) • countOuterRow S n
    (responseCalibration_outsideProbe_amplitude hh hs hr hB (a 0)) v (-b)

private theorem outside_raw_screen {n : ℕ} {u : Sector (1+n)} (hu : SymmetricSector u) :
    ∀ᵐ p ∂(dm n).prod volume,
      Screen p.2 (fun d => raw u ((fun _ => p.2), fun _ => d) p.1) := by
  let a : Spins 1 := fun _ => sc
  have hs : ∀ᵐ p : (Modes n × Space3) × Spins 1 ∂((dm n).prod volume).prod Measure.count,
      ∀ i j, Screen ((join ((fun _ => p.1.2), p.2) p.1.1).1 j)
        (fun d => u (join ((fun _ => p.1.2), p.2) p.1.1).1 (Function.update i j d)) :=
    (countContact_join_preserving n).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae hu.2.2)
  have hs' := (Measure.ae_ae_of_ae_prod hs).mono fun _ h => Measure.ae_count_iff.mp h a
  filter_upwards [hs'] with p hp
  apply screen_smul
  let j := Fin.castAdd n (0 : Fin 1)
  let i := Fin.append a p.1.2
  have he (d : Component) : Function.update i j d = Fin.append (fun _ : Fin 1 => d) p.1.2 := by
    funext t
    refine Fin.addCases (motive := fun t => Function.update i j d t =
      Fin.append (fun _ : Fin 1 => d) p.1.2 t) ?_ ?_ t
    · intro t
      have ht : t = 0 := Subsingleton.elim _ _
      subst t
      simp [j]
    · intro t
      have ht : Fin.natAdd 1 t ≠ j := by
        intro ht
        have h := congrArg Fin.val ht
        simp [j] at h
      rw [Function.update_of_ne ht, Fin.append_right]
      exact Fin.append_right _ _ _
  have h := hp i j
  simp only [Removal.join, j, Fin.append_left, he] at h
  exact h

private theorem outside_raw_rows {n : ℕ} {u : Sector (1+n)} (hu : SymmetricSector u) :
    ∀ᵐ x ∂dm n, ∀ i : Spins 1, MemLp (fun k : Space3 => raw u ((fun _ => k),i) x) 2 volume := by
  have hQ := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell n)))
    (ν := (Measure.count : Measure (Spins n)))).ae (countContract_rows hu)
  filter_upwards [hQ] with x hx
  intro i
  have h := (hx x.2).comp_measurePreserving countOneMode_preserving
  have hInt := Measure.ae_count_iff.mp (h.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_left_ae i
  have hMeas := Measure.ae_count_iff.mp h.aestronglyMeasurable.prodMk_right i
  exact (memLp_two_iff_integrable_sq_norm hMeas).mpr hInt

private theorem outside_screen_pair {n : ℕ} {hbar s r : ℝ} (hs : 0 < s) (B : Set Space3)
    {u : Sector (1+n)} (a : Spins 1) (x : Modes n) (k : Space3)
    (hS : Screen k (fun d => raw u ((fun _ => k), fun _ => d) x)) :
    (∑ i : Spins 1, conj (responseCalibrationOutsideProbe hbar s r B (a 0) k (i 0)) *
      raw u ((fun _ => k), i) x) =
      (responseCalibrationOutsideWeight hbar s r B k : ℂ) * raw u ((fun _ => k), a) x := by
  let w := responseCalibrationOutsideWeight hbar s r B k
  by_cases hk : k = 0
  · subst k
    have hnot : (0 : Space3) ∉ responseCalibrationOutsideAnnulus s ∩ B := by
      intro h
      exact hs.not_ge (by simpa using h.1.1)
    simp [responseCalibrationOutsideProbe, responseCalibrationOutsideWeight, hnot]
  · simp only [responseCalibrationOutsideProbe, map_mul, Complex.conj_ofReal, mul_assoc, ← Finset.mul_sum]
    congr 1
    let e := (Equiv.funUnique (Fin 1) Component).symm
    rw [← e.sum_comp]
    have he (d : Component) : e d = fun _ => d := rfl
    simp only [he]
    have ha : (fun _ : Fin 1 => a 0) = a := by
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
    simpa only [ha] using screenCoordinate_pair hk hS (a 0)

set_option maxHeartbeats 600000 in
/-- On the original output wave, the normalized physical annihilator is
the Cartesian inverse Fourier row with the removed spin fixed. The screen
contraction acts identically on that physical leg. -/
theorem responseCalibration_outsideRow_wave {H : Hilbert} (S : Sectors H) (n : ℕ)
    {hbar s r : ℝ} (hh : 0 ≤ hbar) (hs : 0 < s) (hr : 0 ≤ r)
    {B : Set Space3} (hB : MeasurableSet B) (v : H.E) (a : Spins 1) (b : Space3) :
    ∀ᵐ x : Modes n ∂dm n, S.wave n (responseCalibrationOutsideRow S n hh hs hr hB v a b) x.1 x.2 =
      responseCalibrationOutsideCartesian hbar s r B (S.wave (1+n) v) a (x,b) := by
  let u := S.wave (1+n) v
  let f := responseCalibrationOutsideProbe hbar s r B (a 0)
  let hf : Amplitude f := responseCalibration_outsideProbe_amplitude hh hs hr hB (a 0)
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
      cis (-⟪k,-b⟫_ℝ) * ((responseCalibrationOutsideWeight hbar s r B k : ℂ) *
        raw u ((fun _ => k),a) x)
  congr 1
  rw [← integral_finsetSum _ (fun i _ => ?_)]
  · apply integral_congr_ae
    filter_upwards [hScr] with k hk
    rw [← Finset.mul_sum, outside_screen_pair hs B a x k hk]
  · exact ((hf.1 (i 0)).star.integrable_mul (hxRow i)).bdd_mul (c := 1)
      hφ.aestronglyMeasurable (ae_of_all _ fun k => by simp [cis, Complex.norm_exp_I_mul_ofReal])

private theorem outsideRow_norm_sq {H : Hilbert} (S : Sectors H) (n : ℕ)
    {hbar s r : ℝ} (hh : 0 ≤ hbar) (hs : 0 < s) (hr : 0 ≤ r)
    {B : Set Space3} (hB : MeasurableSet B) (v : H.E) (a : Spins 1) (b : Space3) :
    ‖responseCalibrationOutsideRow S n hh hs hr hB v a b‖^2 =
      ∫ x : Modes n, ‖responseCalibrationOutsideCartesian hbar s r B (S.wave (1+n) v) a (x,b)‖^2 ∂dm n := by
  let hf := responseCalibration_outsideProbe_amplitude hh hs hr hB (a 0)
  let A := countOuterRow S n hf v (-b)
  let K := relativeEntry_countProbe (responseCalibrationOutsideProbe hbar s r B (a 0)) (-b)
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
  filter_upwards [responseCalibration_outsideRow_wave S n hh hs hr hB v a b,
    hp.ae (S.wave_smul n (fourierNormalization : ℂ) A)] with x hx hlin
  rw [← hx]
  change ‖(fourierNormalization : ℂ)‖^2 * ‖S.wave n A x.1 x.2‖^2 =
    ‖S.wave n ((fourierNormalization : ℂ) • A) x.1 x.2‖^2
  rw [hlin]
  change _ = ‖(fourierNormalization : ℂ) • S.wave n A x.1 x.2‖^2
  rw [norm_smul, mul_pow]

/-- The physical outside-annihilator estimate on the original annular count sector. Both
rows of an adjoint pair use the same estimate, with all spectators retained and the unitary
Fourier normalization cancelled. -/
theorem responseCalibration_outsideRow_sector_sq_le {H : Hilbert} (S : Sectors H) (n K : ℕ)
    {hbar s r : ℝ} (hh : 0 < hbar) (hs : 0 < s) (hr : 0 < r)
    {B : Set Space3} (hB : MeasurableSet B) (v : H.E)
    (hv : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
      (responseCalibration_outsideAnnulus_measurable s)).spectral S).P {(K : ℝ)} v = v) :
    let R := responseCalibrationOutsideRow S n hh.le hs hr.le hB v
    (∀ i : Spins 1, MemLp (R i) 2 volume) ∧
      (∑ i : Spins 1, ∫ b, ‖R i b‖^2) ≤ (2 * hbar * (min 1 s⁻¹ * s) / r^2) * K *
        (sectorInner (S.wave (1+n) v) (S.wave (1+n) v)).re := by
  intro R
  let F := responseCalibrationOutsideCartesian hbar s r B (S.wave (1+n) v)
  have hCart := (responseCalibration_outsideCartesian_norm hh.le hs hr.le hB (S.valid (1+n) v)).1
  have hInt (i : Spins 1) := (hCart i).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hNorm (i : Spins 1) (b : Space3) : ‖R i b‖^2 = ∫ x, ‖F i (x,b)‖^2 ∂dm n :=
    outsideRow_norm_sq S n hh.le hs hr.le hB v i b
  refine ⟨fun i => ?_, ?_⟩
  · have hCont : Continuous (R i) := (continuous_const.smul
        ((countOuterRow_continuous S hh.ne' n
          (responseCalibration_outsideProbe_amplitude hh.le hs hr.le hB (i 0)) v).comp continuous_neg))
    exact (memLp_two_iff_integrable_sq_norm hCont.aestronglyMeasurable).mpr
      (by simpa only [hNorm] using (hInt i).integral_prod_right)
  · have hE (i : Spins 1) : (∫ b, ‖R i b‖^2) = ∫ p, ‖F i p‖^2 ∂(dm n).prod volume := by
      simp_rw [hNorm]
      exact (integral_prod_symm _ (hInt i)).symm
    simp_rw [hE]
    exact responseCalibration_outsideCartesian_sector_le S n K hh.le hs hr.le hB v hv

/-- The same estimate holds after summing all original spectator occupations.
The annular count shell can contain arbitrarily large total occupations. -/
theorem responseCalibration_outsideRow_sq_le {H : Hilbert} (S : Sectors H) (K : ℕ)
    {hbar s r : ℝ} (hh : 0 < hbar) (hs : 0 < s) (hr : 0 < r)
    {B : Set Space3} (hB : MeasurableSet B) (v : H.E)
    (hv : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
      (responseCalibration_outsideAnnulus_measurable s)).spectral S).P {(K : ℝ)} v = v) :
    let R (n : ℕ) := responseCalibrationOutsideRow S n hh.le hs hr.le hB v
    let a (n : ℕ) := ∑ i : Spins 1, ∫ b, ‖R n i b‖^2
    (∀ n i, MemLp (R n i) 2 volume) ∧ Summable a ∧
      (∑' n, a n) ≤ (2 * hbar * (min 1 s⁻¹ * s) / r^2) * K * ‖v‖^2 := by
  intro R a
  let C := (2 * hbar * (min 1 s⁻¹ * s) / r^2) * K
  have hC : 0 ≤ C := by positivity
  have hb (n : ℕ) := responseCalibration_outsideRow_sector_sq_le S n K hh hs hr hB v hv
  have ha (n : ℕ) : 0 ≤ a n := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hFin (D : Finset ℕ) : (∑ n ∈ D, a n) ≤ C * ‖v‖^2 := by
    calc
      _ ≤ ∑ n ∈ D, C * (sectorInner (S.wave (1+n) v) (S.wave (1+n) v)).re :=
        Finset.sum_le_sum fun n _ => (hb n).2
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (wickVertexDyadic_finset_sectorMass S v
          (f := fun n => 1+n) (fun _ _ h => Nat.add_left_cancel h) D) hC
  exact ⟨fun n => (hb n).1, summable_of_sum_le ha hFin, Real.tsum_le_of_sum_le ha hFin⟩

end QG.Scalar.Fields
