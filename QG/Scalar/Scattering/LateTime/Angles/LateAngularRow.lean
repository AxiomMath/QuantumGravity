import QG.Scalar.Scattering.Transport.FieldSlotDecay
import QG.Scalar.Scattering.Shifts.HardShiftReversePairing
import QG.Scalar.Scattering.Collision.Generators.OrdinaryConservation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.WithDensity

/-! The Cartesian active slot operator is represented by its outgoing fixed-total row. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cartesianMeasure from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private LowerClockSlotBound lowerClock_slotForm_apply lowerClock_slot_coords_quasi
  lowerClock_slotMeasure lowerClock_slotTerm lowerClock_slotLeft lowerClock_slotRight
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private occupationPacketMeasure_eq_scaled_spectral
  from QG.Scalar.Scattering.Shifts.HardShiftReversePairing
open private occupationFibreMeasure_finite
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure

private abbrev LateAngularInput (m l n : ℕ) := Shell n × (Shell (2+m) × Shell (2+l))
private abbrev LateAngularOutput (l n : ℕ) := Shell n × Shell (2+l)

private def lateAngularFibre (c : Constants) (m l n : ℕ) :
    ProbabilityTheory.Kernel (LateAngularOutput l n) (Shell (2+m)) :=
  ⟨fun z => occupationFibreMeasure m (total (c.hbar • z.2)),
    (measurable_occupationFibreMeasure m).comp (by unfold total nullVec; fun_prop)⟩

private instance lateAngularFibre_sFinite (c : Constants) (m l n : ℕ) :
    IsSFiniteKernel (lateAngularFibre c m l n) := by
  let κ := lateAngularFibre c m l n
  let M (z : LateAngularOutput l n) : ℝ≥0∞ := 1 + κ z univ
  have hM : Measurable M := measurable_const.add
    ((Measure.measurable_coe MeasurableSet.univ).comp κ.measurable)
  have hM₀ (z : LateAngularOutput l n) : M z ≠ 0 :=
    (one_pos.trans_le (le_add_right le_rfl)).ne'
  have hMtop (z : LateAngularOutput l n) : M z ≠ ⊤ := by
    let : IsFiniteMeasure (κ z) := occupationFibreMeasure_finite m (total (c.hbar • z.2))
    exact (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, measure_lt_top (κ z) _⟩).ne
  let η : ProbabilityTheory.Kernel (LateAngularOutput l n) (Shell (2+m)) :=
    ⟨fun z => (M z)⁻¹ • κ z, Measure.measurable_of_measurable_coe _ fun s hs => by
      simp only [Measure.smul_apply, smul_eq_mul]
      exact hM.inv.mul ((Measure.measurable_coe hs).comp κ.measurable)⟩
  have : IsFiniteKernel η := ⟨⟨1, ENNReal.one_lt_top, fun z => by
    change (M z)⁻¹ * κ z univ ≤ 1
    calc
      _ ≤ (M z)⁻¹ * M z := by gcongr; exact le_add_left le_rfl
      _ = _ := ENNReal.inv_mul_cancel (hM₀ z) (hMtop z)⟩⟩
  have he : η.withDensity (fun z _ => M z) = κ := by
    ext z : 1
    have hm : Measurable (Function.uncurry (fun z (_ : Shell (2+m)) => M z)) :=
      hM.comp measurable_fst
    rw [Kernel.withDensity_apply η hm, withDensity_const]
    change M z • ((M z)⁻¹ • κ z) = κ z
    rw [smul_smul, ENNReal.mul_inv_cancel (hM₀ z) (hMtop z), one_smul]
  change IsSFiniteKernel κ
  rw [← he]
  exact Kernel.IsSFiniteKernel.withDensity η fun z _ => hMtop z

private def lateAngularCoords (c : Constants) {m l n : ℕ} (z : LateAngularInput m l n) :
    LateAngularOutput l n × Shell (2+m) :=
  ((z.1, c.hbar⁻¹ • z.2.2), z.2.1)

private theorem measurable_lateAngularCoords (c : Constants) (m l n : ℕ) :
    Measurable (lateAngularCoords (m := m) (l := l) (n := n) c) := by
  unfold lateAngularCoords
  fun_prop

private def lateAngularWeight (c : Constants) {m l n : ℕ} (z : LateAngularInput m l n) : ℝ≥0∞ :=
  ENNReal.ofReal (jac c z.2.2 ^ 2)

private theorem measurable_lateAngularWeight (c : Constants) (m l n : ℕ) :
    Measurable (lateAngularWeight (m := m) (l := l) (n := n) c) := by
  unfold lateAngularWeight jac
  fun_prop

private theorem lateAngularMeasure {c : Constants} {x : Realized c} (p : Packets x) (m l n : ℕ) :
    ((lowerClock_slotMeasure p m l n).withDensity (lateAngularWeight c)).map
      (lateAngularCoords c) =
    (lowerClock_cartesianMeasure l n) ⊗ₘ lateAngularFibre c m l n := by
  let := conservation_sigmaFinite (p.coarea (2+m) (2+l) (by omega) (by omega))
  let : SigmaFinite (lowerClock_cartesianMeasure l n) := by
    unfold lowerClock_cartesianMeasure
    infer_instance
  apply Measure.ext_of_lintegral
  intro F hF
  let H (z : LateAngularOutput l n) := ∫⁻ w, F (z,w) ∂lateAngularFibre c m l n z
  have hH : Measurable H := hF.lintegral_kernel_prod_right'
  let G (z : LateAngularInput m l n) := lateAngularWeight c z * F (lateAngularCoords c z)
  have hG : Measurable G := (measurable_lateAngularWeight c m l n).mul
    (hF.comp (measurable_lateAngularCoords c m l n))
  rw [lintegral_map hF (measurable_lateAngularCoords c m l n), Measure.lintegral_compProd hF]
  refine (lintegral_withDensity_eq_lintegral_mul _ (measurable_lateAngularWeight c m l n)
    (hF.comp (measurable_lateAngularCoords c m l n))).trans ?_
  change (∫⁻ z, G z ∂(volume : Measure (Shell n)).prod (p.measure (2+m) (2+l))) =
    ∫⁻ z, H z ∂(volume : Measure (Shell n)).prod volume
  rw [lintegral_prod _ hG.aemeasurable, lintegral_prod _ hH.aemeasurable]
  apply lintegral_congr
  intro k
  refine (lintegral_packets_measure_outgoing p m l
    (hG.comp (measurable_prodMk_left (x := k)))).trans ?_
  have he (q : Shell (2+l)) :
      (∫⁻ w, G (k, w, q) ∂occupationFibreMeasure m (total q)) =
        ENNReal.ofReal (jac c q ^ 2) * H (k, c.hbar⁻¹ • q) := by
    change (∫⁻ w, ENNReal.ofReal (jac c q ^ 2) *
      F ((k, c.hbar⁻¹ • q), w) ∂occupationFibreMeasure m (total q)) = _
    refine (lintegral_const_mul _
      (hF.comp (measurable_prodMk_left (x := (k, c.hbar⁻¹ • q))))).trans ?_
    simp only [Function.comp_apply, H, lateAngularFibre, Kernel.coe_mk,
      smul_inv_smul₀ c.quantum.ne']
  change conservingNormalization * (∫⁻ q, ∫⁻ w, G (k,w,q)
    ∂occupationFibreMeasure m (total q) ∂occupationSpectralMeasure l) = _
  simp_rw [he]
  change conservingNormalization • (∫⁻ q, ENNReal.ofReal (jac c q ^ 2) *
    H (k, c.hbar⁻¹ • q) ∂occupationSpectralMeasure l) = _
  rw [← lintegral_smul_measure, show conservingNormalization = ENNReal.ofReal (((2*Real.pi)^4)⁻¹) from rfl,
    ← occupationPacketMeasure_eq_scaled_spectral]
  exact lintegral_occupationPacketMeasure_cartesian c l (hH.comp measurable_prodMk_left)

private def lateAngularNumerator (c : Constants) {m l n : ℕ}
    (K : KernelRS (2+m) (2+l)) (i : Spins (2+m)) (j : Spins (2+l))
    (U : Shell n × Shell (2+m) → ℂ) (z : LateAngularOutput l n × Shell (2+m)) : ℂ :=
  K z.2 (c.hbar • z.1.2) i j * ((jac c z.2 : ℂ) * U (z.1.1, c.hbar⁻¹ • z.2))

/-- The outgoing Cartesian row of a single active spin entry. -/
def lateAngularRow (c : Constants) {m l n : ℕ}
    (K : KernelRS (2+m) (2+l)) (i : Spins (2+m)) (j : Spins (2+l))
    (U : Shell n × Shell (2+m) → ℂ) (z : Shell n × Shell (2+l)) : ℂ :=
  let q := c.hbar • z.2
  (∫ w, K w q i j * ((jac c w : ℂ) * U (z.1, c.hbar⁻¹ • w))
    ∂occupationFibreMeasure m (total q)) / (jac c q : ℂ)

private theorem lateAngular_jac_cancel (a : ℝ) (b : ℂ) :
    (a ^ 2) • (b / (a : ℂ)) = (a : ℂ) * b := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Algebra.smul_def]
    change ((a ^ 2 : ℝ) : ℂ) * (b / (a : ℂ)) = _
    rw [Complex.ofReal_pow]
    field_simp

/-- The Cartesian operator agrees almost everywhere with its outgoing fibre integral. -/
theorem late_angular_row {c : Constants} {x : Realized c} (p : Packets x) {m l : ℕ}
    (K : KernelRS (2+m) (2+l)) (n : ℕ) (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ}
    (hC : LowerClockSlotBound p K n i j C)
    (hK : Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j))
    {u : LowerClockCartesianL2 m n} {U : Shell n × Shell (2+m) → ℂ}
    (hU : Measurable U) (hu : ⇑u =ᵐ[(volume : Measure (Shell n)).prod volume] U) :
    ⇑(fieldSlotOperator p K n i j hC u) =ᵐ[(volume : Measure (Shell n)).prod volume]
      lateAngularRow c K i j U := by
  let ν := lowerClock_cartesianMeasure l n
  let : SigmaFinite ν := by
    unfold ν lowerClock_cartesianMeasure
    infer_instance
  let μ := lowerClock_slotMeasure p m l n
  let κ := lateAngularFibre c m l n
  let R := lateAngularRow c K i j U
  let A := fieldSlotOperator p K n i j hC u
  change ⇑A =ᵐ[ν] R
  let J (z : LateAngularOutput l n) : ℂ := jac c (c.hbar • z.2)
  have hJ : Measurable J := by unfold J jac; fun_prop
  let F (z : LateAngularOutput l n × Shell (2+m)) := lateAngularNumerator c K i j U z / J z.1
  have hF : Measurable F := by
    apply Measurable.div _ (hJ.comp measurable_fst)
    unfold lateAngularNumerator
    have hk : Measurable (fun z : LateAngularOutput l n × Shell (2+m) =>
        K z.2 (c.hbar • z.1.2) i j) :=
      hK.comp (show Measurable (fun z : LateAngularOutput l n × Shell (2+m) =>
        (z.2, c.hbar • z.1.2)) by fun_prop)
    have hU' : Measurable (fun z : LateAngularOutput l n × Shell (2+m) =>
        U (z.1.1, c.hbar⁻¹ • z.2)) :=
      hU.comp (show Measurable (fun z : LateAngularOutput l n × Shell (2+m) =>
        (z.1.1, c.hbar⁻¹ • z.2)) by fun_prop)
    exact hk.mul ((by unfold jac; fun_prop : Measurable
      (fun z : LateAngularOutput l n × Shell (2+m) => (jac c z.2 : ℂ))).mul hU')
  obtain ⟨hLeft, hRight⟩ := lowerClock_slot_coords_quasi p m l n
  have hW := measurable_lateAngularWeight c m l n
  have hWtop : ∀ᵐ z ∂μ, lateAngularWeight c z < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hcoords := measurable_lateAngularCoords c m l n
  have hLocal (s : Set (LateAngularOutput l n)) (hs : MeasurableSet s) (hfin : ν s < ⊤) :
      IntegrableOn R s ν ∧ (∫ z in s, A z ∂ν) = ∫ z in s, R z ∂ν := by
    let v : LowerClockCartesianL2 l n := indicatorConstLp 2 hs hfin.ne (1 : ℂ)
    let T (z : LateAngularOutput l n × Shell (2+m)) := (s.indicator 1 z.1 : ℂ) * F z
    have hT : Measurable T := ((measurable_one.indicator hs).comp measurable_fst).mul hF
    have hv : (⇑v : LateAngularOutput l n → ℂ) =ᵐ[ν] s.indicator 1 := indicatorConstLp_coeFn
    have he : (fun z => (lateAngularWeight c z).toReal • T (lateAngularCoords c z)) =ᵐ[μ]
        lowerClock_slotTerm c K i j u v := by
      filter_upwards [hLeft.ae hu, hRight.ae hv] with z hz hvz
      unfold lowerClock_slotTerm
      rw [hz, hvz]
      simp only [T, F, J, lateAngularNumerator, lateAngularCoords, lateAngularWeight,
        lowerClock_slotRight, lowerClock_slotLeft, smul_inv_smul₀ c.quantum.ne',
        ENNReal.toReal_ofReal (sq_nonneg _)]
      by_cases hz' : (z.1, c.hbar⁻¹ • z.2.2) ∈ s
      · simp only [indicator_of_mem hz', Pi.one_apply, mul_one, one_mul, lateAngular_jac_cancel,
          Complex.conj_ofReal, mul_assoc]
      · simp only [indicator_of_notMem hz', mul_zero, map_zero, zero_mul, smul_zero]
    have hTm : Integrable T (ν ⊗ₘ κ) := by
      rw [← lateAngularMeasure p m l n]
      apply (integrable_map_measure hT.aestronglyMeasurable hcoords.aemeasurable).2
      apply (integrable_withDensity_iff_integrable_smul' hW hWtop).2
      exact (integrable_congr he).2 (hC u v).1
    have hRow (z : LateAngularOutput l n) :
        (∫ w, T (z,w) ∂κ z) = s.indicator R z := by
      change (∫ w, s.indicator 1 z * (lateAngularNumerator c K i j U (z,w) / J z)
        ∂κ z) = _
      rw [integral_const_mul]
      simp_rw [div_eq_inv_mul, integral_const_mul]
      by_cases hz : z ∈ s
      · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, one_mul]
        simp only [R, J, κ, lateAngularRow, lateAngularFibre, Kernel.coe_mk,
          lateAngularNumerator, div_eq_inv_mul]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    have hOuter : Integrable (fun z => ∫ w, T (z,w) ∂κ z) ν := by
      change Integrable T ((Kernel.const Unit ν ⊗ₖ Kernel.prodMkLeft Unit κ) ()) at hTm
      simpa only [Kernel.const_apply, Kernel.prodMkLeft_apply] using hTm.integral_compProd
    simp_rw [hRow] at hOuter
    refine ⟨(integrable_indicator_iff hs).mp hOuter, ?_⟩
    calc
      _ = ⟪v, A⟫_ℂ := (L2.inner_indicatorConstLp_one hs hfin.ne A).symm
      _ = ∫ z, lowerClock_slotTerm c K i j u v z ∂μ := by
        rw [fieldSlotOperator_inner, lowerClock_slotForm_apply]
      _ = ∫ z, T z ∂(ν ⊗ₘ κ) := by
        rw [← lateAngularMeasure p m l n,
          integral_map hcoords.aemeasurable hT.aestronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul hW hWtop]
        exact integral_congr_ae he.symm
      _ = ∫ z in s, R z ∂ν := by rw [Measure.integral_compProd hTm, ← integral_indicator hs]; simp_rw [hRow]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite ?_
    (fun s hs hfin => (hLocal s hs hfin).1)
    (fun s hs hfin => (hLocal s hs hfin).2)
  intro s _ hfin
  exact integrableOn_Lp_of_measure_ne_top A (by norm_num) hfin.ne

end QG.Scalar.Scattering
