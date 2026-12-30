import QG.Scalar.Scattering.Reserves.FourReserveAxialBands
import QG.Scalar.Scattering.Reserves.ReserveHalfMeasurableColumns

/-! Normalized joint Borel rest columns in the ordinary four-leg reserve. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve
open private reserveIsLargest isOpen_reserveIsLargest reserveAxialColumn_eq reserveAxialUnitSpin
  from QG.Scalar.Scattering.Reserves.ReserveAxialColumns
open private measurable_reserveAxialUnitSpin_joint
  from QG.Scalar.Scattering.Reserves.ReserveHalfMeasurableColumns
open private reserveAxialUnitShapes_perm reserveAxialUnitSpin_perm
  from QG.Scalar.Scattering.Reserves.ReserveAxialBose

private def fourReserveRestRaw (P : Space3) (s : ℤ) (odd : Bool) (l : ℕ) :
    Shell 4 → ReserveSpinSpace 4 :=
  reserveAxialColumn (fourReserveAxialBand P (reserveAxialInterval l))
    P (reservePlaneE P) (reservePlaneF P) s odd

private def fourReserveBandMass (P : Space3) (l : ℕ) : ℝ :=
  (occupationRestMeasure 2).real (fourReserveAxialBand P (reserveAxialInterval l))

private def fourReserveBandScale (P : Space3) (l : ℕ) : ℝ := (Real.sqrt (fourReserveBandMass P l))⁻¹

private theorem measurable_fourReserveBandMass (l : ℕ) : Measurable (fun P => fourReserveBandMass P l) := by
  let G := {z : Space3 × Shell 4 | z.2 ∈ fourReserveAxialBand z.1 (reserveAxialInterval l)}
  have hG : MeasurableSet G := (isOpen_fourReserveAxialBand_joint isOpen_Ioo).measurableSet
  have hm := ((measurable_one.indicator hG).lintegral_prod_right' (ν := occupationRestMeasure 2))
  have he (P : Space3) : (∫⁻ q, G.indicator 1 (P,q) ∂occupationRestMeasure 2) =
      occupationRestMeasure 2 (fourReserveAxialBand P (reserveAxialInterval l)) :=
    lintegral_indicator_one (isOpen_fourReserveAxialBand P isOpen_Ioo).measurableSet
  simpa only [fourReserveBandMass, measureReal_def, he] using hm.ennreal_toReal

private theorem measurable_fourReserveRestRaw (s : ℤ) (odd : Bool) (l : ℕ) :
    Measurable (fun z : Space3 × Shell 4 => fourReserveRestRaw z.1 s odd l z.2) := by
  have hband : MeasurableSet {z : Space3 × Shell 4 |
      z.2 ∈ unitShapes 4 ∩ fourReserveAxialBand z.1 (reserveAxialInterval l)} :=
    ((measurable_reserveUnitShapes _).preimage measurable_snd).inter
      (isOpen_fourReserveAxialBand_joint isOpen_Ioo).measurableSet
  unfold fourReserveRestRaw reserveAxialColumn
  exact (Finset.measurable_sum _ fun i _ => (measurable_reserveAxialUnitSpin_joint s odd i).ite
      ((isOpen_reserveIsLargest i).measurableSet.preimage measurable_snd) measurable_const).ite
    hband measurable_const

def fourReserveRestColumn (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (P : Space3) (q : Shell 4) : ReserveSpinSpace 4 :=
  (fourReserveBandScale P (reserveHalfBandIndex right k) : ℂ) •
    fourReserveRestRaw P s odd (reserveHalfBandIndex right k) q

theorem measurable_fourReserveRestColumn (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
    Measurable (fun z : Space3 × Shell 4 => fourReserveRestColumn right s odd k z.1 z.2) := by
  unfold fourReserveRestColumn fourReserveBandScale
  exact (Complex.continuous_ofReal.measurable.comp ((Real.continuous_sqrt.measurable.comp
    ((measurable_fourReserveBandMass _).comp measurable_fst)).inv)).smul (measurable_fourReserveRestRaw _ _ _)

theorem fourReserveRestColumn_zero (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (P : Space3) (q : Shell 4)
    (hq : q ∉ unitShapes 4 ∩ fourReserveAxialBand P (reserveAxialInterval (reserveHalfBandIndex right k))) :
    fourReserveRestColumn right s odd k P q = 0 := by
  simp only [fourReserveRestColumn, fourReserveRestRaw, reserveAxialColumn_zero hq, smul_zero]

theorem fourReserveRestColumn_screen (right : Bool) (s : ℤ) (odd : Bool)
    (k : ℕ) (P : Space3) (q : Shell 4) :
    SpinScreened q (fourReserveRestColumn right s odd k P q).ofLp := by
  let U := fourReserveAxialBand P (reserveAxialInterval (reserveHalfBandIndex right k))
  by_cases hq : q ∈ unitShapes 4 ∩ U
  · obtain ⟨i,_,hi⟩ := hq.2.2
    unfold fourReserveRestColumn fourReserveRestRaw
    rw [reserveAxialColumn_eq hq hi]
    simp only [reserveAxialUnitSpin, WithLp.ofLp_smul]
    exact spinScreened_const_mul (fourReserveBandScale P (reserveHalfBandIndex right k) : ℂ)
      (spinScreened_const_mul _ (reserveAxialSpinColumn_screen P hq.1.1 odd i))
  · rw [fourReserveRestColumn_zero right s odd k P q hq]
    exact fun i _ => Boson.screen_zero (q i)

theorem fourReserveRestColumn_perm (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (P : Space3) (q : Shell 4) (a : Spins 4) (σ : Equiv.Perm (Fin 4)) :
    (fourReserveRestColumn right s odd k P (q ∘ σ)).ofLp (a ∘ σ) =
      (fourReserveRestColumn right s odd k P q).ofLp a := by
  let U := fourReserveAxialBand P (reserveAxialInterval (reserveHalfBandIndex right k))
  have hU : q ∘ σ ∈ unitShapes 4 ∩ U ↔ q ∈ unitShapes 4 ∩ U :=
    and_congr (reserveAxialUnitShapes_perm q σ) (fourReserveAxialBand_perm P q _ σ)
  by_cases hq : q ∈ unitShapes 4 ∩ U
  · obtain ⟨i, _, hi⟩ := hq.2.2
    have hi' : reserveIsLargest (q ∘ σ) (σ.symm i) := by
      intro r hr
      have he : σ r ≠ i := fun h => hr (σ.injective (h.trans (σ.apply_symm_apply i).symm))
      simpa only [Function.comp_apply, σ.apply_symm_apply] using hi (σ r) he
    unfold fourReserveRestColumn fourReserveRestRaw
    rw [reserveAxialColumn_eq (hU.2 hq) hi', reserveAxialColumn_eq hq hi]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, reserveAxialUnitSpin_perm]
  · rw [fourReserveRestColumn_zero right s odd k P (q ∘ σ) (mt hU.mp hq),
      fourReserveRestColumn_zero right s odd k P q hq]
    rfl

private theorem fourReserveRestRaw_norm {P : Space3} (hP : P ≠ 0)
    (s : ℤ) (odd : Bool) (l : ℕ) (q : Shell 4) :
    ‖fourReserveRestRaw P s odd l q‖ =
      (unitShapes 4 ∩ fourReserveAxialBand P (reserveAxialInterval l)).indicator (fun _ => 1) q := by
  let U := fourReserveAxialBand P (reserveAxialInterval l)
  by_cases hq : q ∈ unitShapes 4 ∩ U
  · obtain ⟨i, _, hi⟩ := hq.2.2
    have hplane := (reservePlaneFrame_spec hP).2.2.2
    have hPhase := reserveAxialPhase_norm (s := s) (reserveAxialCoordinate_ne_zero hplane (hq.2.1 i))
    have hSpin := reserveAxialSpinColumn_nonzero P hq.1.1 hq.2.1 odd i
    have hv : (WithLp.toLp 2 (reserveAxialSpinColumn P q odd i) : ReserveSpinSpace 4) ≠ 0 :=
      fun h => hSpin (congrArg WithLp.ofLp h)
    rw [fourReserveRestRaw, reserveAxialColumn_eq hq hi, indicator_of_mem hq]
    simp [reserveAxialUnitSpin, norm_smul, hPhase, norm_inv, Complex.norm_real, norm_ne_zero_iff.mpr hv]
  · unfold fourReserveRestRaw
    rw [reserveAxialColumn_zero hq, norm_zero, indicator_of_notMem hq]

private theorem fourReserveRestRaw_memLp {P : Space3} (hP : P ≠ 0) (s : ℤ) (odd : Bool) (l : ℕ) :
    MemLp (fourReserveRestRaw P s odd l) 2 (occupationRestMeasure 2) := by
  have hU := isOpen_fourReserveAxialBand P (D := reserveAxialInterval l) isOpen_Ioo
  let : IsFiniteMeasure (occupationRestMeasure 2) := finite_occupationRestMeasure 2
  have hm : Measurable (fourReserveRestRaw P s odd l) :=
    measurable_reserveAxialColumn hU.measurableSet _ _ _ _ _
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  exact ae_of_all _ fun q => (fourReserveRestRaw_norm hP s odd l q).trans_le
    (indicator_le_self' (fun _ _ => zero_le_one) _)

theorem fourReserveRestColumn_memLp {P : Space3} (hP : P ≠ 0) (right : Bool) (s : ℤ)
    (odd : Bool) (k : ℕ) :
    MemLp (fourReserveRestColumn right s odd k P) 2 (occupationRestMeasure 2) := by
  change MemLp ((fourReserveBandScale P (reserveHalfBandIndex right k) : ℂ) •
    fourReserveRestRaw P s odd (reserveHalfBandIndex right k)) 2 (occupationRestMeasure 2)
  exact (fourReserveRestRaw_memLp hP s odd _).const_smul _

theorem fourReserveRestColumn_component_memLp {P : Space3} (hP : P ≠ 0) (right : Bool)
    (s : ℤ) (odd : Bool) (k : ℕ) (i : Spins 4) :
    MemLp (fun q => (fourReserveRestColumn right s odd k P q).ofLp i) 2 (occupationRestMeasure 2) :=
  (PiLp.proj 2 (fun _ : Spins 4 => ℂ) (𝕜 := ℂ) i).comp_memLp'
    (fourReserveRestColumn_memLp hP right s odd k)

private theorem fourReserveRestColumn_sq {P : Space3} (hP : P ≠ 0) (c : Constants)
    (ϑ : Cutoff) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
    (∫ q, ‖fourReserveRestColumn right s odd k P q‖ ^ 2 ∂occupationRestMeasure 2) = 1 := by
  let l := reserveHalfBandIndex right k
  let U := fourReserveAxialBand P (reserveAxialInterval l)
  let : IsFiniteMeasure (occupationRestMeasure 2) := finite_occupationRestMeasure 2
  have hμ : 0 < fourReserveBandMass P l :=
    ENNReal.toReal_pos (fourReserveAxialBand_measure_pos c ϑ hP l).ne'
      (measure_ne_top _ _)
  have hu : ∀ᵐ q ∂occupationRestMeasure 2, q ∈ unitShapes 4 := by
    filter_upwards [ae_occupationRestMeasure_total 2, ae_occupationRestMeasure_massShell 2] with q hq hm
    exact ⟨hm.1,hq⟩
  have he : (∫ q, ‖fourReserveRestColumn right s odd k P q‖ ^ 2 ∂occupationRestMeasure 2) =
      ∫ q, U.indicator (fun _ => (fourReserveBandMass P l)⁻¹) q ∂occupationRestMeasure 2 := by
    apply integral_congr_ae
    filter_upwards [hu] with q hq
    change ‖(fourReserveBandScale P l : ℂ) • fourReserveRestRaw P s odd l q‖ ^ 2 = _
    rw [norm_smul, fourReserveRestRaw_norm hP]
    by_cases hqU : q ∈ U
    · have hqu : q ∈ unitShapes 4 ∩ U := ⟨hq, hqU⟩
      rw [indicator_of_mem hqu, indicator_of_mem hqU, mul_one]
      simp [fourReserveBandScale, Complex.norm_real, Real.norm_eq_abs, inv_pow, Real.sq_sqrt hμ.le]
    · rw [indicator_of_notMem (fun h : q ∈ unitShapes 4 ∩ U => hqU h.2),
        indicator_of_notMem hqU, mul_zero, zero_pow (by decide : 2 ≠ 0)]
  have hU : MeasurableSet U := (isOpen_fourReserveAxialBand P isOpen_Ioo).measurableSet
  rw [he, integral_indicator_const _ hU]
  change fourReserveBandMass P l * (fourReserveBandMass P l)⁻¹ = 1
  exact mul_inv_cancel₀ hμ.ne'

/-- The raw rest pairings of the ordinary reserve in one half are the
identity on the column indices with the original four-body measure. -/
theorem fourReserveRestColumn_inner {P : Space3} (hP : P ≠ 0) (c : Constants) (ϑ : Cutoff)
    (right : Bool) (s : ℤ) (odd : Bool) (k l : ℕ) :
    (∫ q, spinPair (fourReserveRestColumn right s odd k P q).ofLp
      (fourReserveRestColumn right s odd l P q).ofLp ∂occupationRestMeasure 2) =
      if k = l then 1 else 0 := by
  by_cases hkl : k = l
  · subst l
    rw [ite_eq_left rfl]
    calc
      _ = ∫ q, ((‖fourReserveRestColumn right s odd k P q‖ ^ 2 : ℝ) : ℂ) ∂occupationRestMeasure 2 := by
        apply integral_congr_ae
        refine ae_of_all _ fun q => ?_
        let w := fourReserveRestColumn right s odd k P q
        change spinPair w.ofLp w.ofLp = ((‖w‖ ^ 2 : ℝ) : ℂ)
        calc
          _ = ⟪w, w⟫_ℂ := by simp only [spinPair, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
          _ = _ := by
            rw [Complex.ofReal_pow]
            exact inner_self_eq_norm_sq_to_K w
      _ = 1 := by rw [integral_complex_ofReal, fourReserveRestColumn_sq hP c ϑ right s odd k, Complex.ofReal_one]
  · rw [ite_eq_right hkl, ← integral_zero (Shell 4) ℂ (μ := occupationRestMeasure 2)]
    apply integral_congr_ae
    refine ae_of_all _ fun q => ?_
    have hidx : reserveHalfBandIndex right k ≠ reserveHalfBandIndex right l := by
      intro h
      apply hkl
      unfold reserveHalfBandIndex at h
      omega
    by_cases hq : q ∈ unitShapes 4 ∩ fourReserveAxialBand P (reserveAxialInterval (reserveHalfBandIndex right k))
    · have hr : q ∉ unitShapes 4 ∩ fourReserveAxialBand P (reserveAxialInterval (reserveHalfBandIndex right l)) :=
        fun hr => Set.disjoint_left.mp (fourReserveAxialBand_disjoint P hidx) hq.2 hr.2
      simp [spinPair, fourReserveRestColumn_zero right s odd l P q hr]
    · simp [spinPair, fourReserveRestColumn_zero right s odd k P q hq]

theorem fourReserveRestColumn_cross_inner_zero (P : Space3) (s t : ℤ) (odd even : Bool) (k l : ℕ) :
    (∫ q, spinPair (fourReserveRestColumn false s odd k P q).ofLp
      (fourReserveRestColumn true t even l P q).ofLp ∂occupationRestMeasure 2) = 0 := by
  rw [← integral_zero (Shell 4) ℂ (μ := occupationRestMeasure 2)]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  have hidx : reserveHalfBandIndex false k ≠ reserveHalfBandIndex true l := by
    simp [reserveHalfBandIndex]
    omega
  by_cases hq : q ∈ unitShapes 4 ∩ fourReserveAxialBand P (reserveAxialInterval (reserveHalfBandIndex false k))
  · have hr : q ∉ unitShapes 4 ∩ fourReserveAxialBand P (reserveAxialInterval (reserveHalfBandIndex true l)) :=
      fun hr => Set.disjoint_left.mp (fourReserveAxialBand_disjoint P hidx) hq.2 hr.2
    simp [spinPair, fourReserveRestColumn_zero true t even l P q hr]
  · simp [spinPair, fourReserveRestColumn_zero false s odd k P q hq]

end QG.Scalar.Scattering
