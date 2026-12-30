import QG.Scalar.Scattering.Reserves.ReserveSpatialNorm

/-! The normalized rest-profile wave in the physical spatial fibre. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n l : ℕ}

/-- The normalized reserve wave at fixed physical momentum, in the free
`l` Cartesian wave vectors and the full spin fibre at occupation `2+n`. -/
def reserveSpatialEmbedding (p : Profile c M ϑ j) (h : l + 1 = 2 + n)
    (u : ShapeField (2+n)) (P : Space3) (q : Shell l) (i : Spins (2+n)) : ℂ :=
  (Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
    cartesian c (transportedProfile p u) (spatialShell c P h q) i

private def profileAmplitude (p : Profile c M ϑ j) (u : ShapeField (2+n))
    (z : OccupationLogMassSpace n) (i : Spins (2+n)) : ℂ :=
  (p.value z.1.1 z.2 : ℂ) * u z.1.1 z.1.2 i

private theorem profileAmplitude_measurable (p : Profile c M ϑ j) (u : ShapeField (2+n))
    (hu : ∀ i, Measurable (fun z : Space3 × Shell (2+n) => u z.1 z.2 i)) (i : Spins (2+n)) :
    Measurable (fun z => profileAmplitude p u z i) :=
  (Complex.continuous_ofReal.measurable.comp (p.measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul ((hu i).comp measurable_fst)

private theorem profileAmplitude_return (p : Profile c M ϑ j) (u : ShapeField (2+n))
    {k : Shell (2+n)} (hk : massShell k) : occupationRadialReturn ϑ (profileAmplitude p u) k =
      transportedProfile p u k := by
  funext i
  simp only [occupationRadialReturn, radialReconstruct, occupationLogMassCoordinates,
    transportedProfile, ite_eq_left hk]
  change transport _ _ (fun r => (p.value _ _ : ℂ) * u _ _ r) i / _ = _
  rw [transport_const_mul]

private theorem profileAmplitude_integrate (p : Profile c M ϑ j) (u : ShapeField (2+n))
    {P : Space3} (hP : eligible c M j P) (q : Shell (2+n)) :
    (∫⁻ y : ℝ, ENNReal.ofReal (∑ i, ‖profileAmplitude p u ((P,q),y) i‖ ^ 2)) =
      ENNReal.ofReal (∑ i, ‖u P q i‖ ^ 2) := by
  have hJ := (p.normalized P hP).1.integrable_norm_pow (by decide)
  have hm : Integrable (fun y => p.value P y ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using hJ
  have hn : 0 ≤ ∑ i : Spins (2+n), ‖u P q i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg ‖u P q i‖
  have hterm (y : ℝ) : ENNReal.ofReal (∑ i, ‖profileAmplitude p u ((P,q),y) i‖ ^ 2) =
      ENNReal.ofReal (∑ i, ‖u P q i‖ ^ 2) * ENNReal.ofReal (p.value P y ^ 2) := by
    simp only [profileAmplitude, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ← Finset.mul_sum]
    rw [mul_comm, ENNReal.ofReal_mul hn]
  simp_rw [hterm]
  rw [lintegral_const_mul'' _ hm.aemeasurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ fun y => sq_nonneg (p.value P y)),
    (p.normalized P hP).2, ENNReal.ofReal_one, mul_one]

/-- The same physical rest norm appears in the normalized spatial fibre.
The identity holds almost everywhere in physical spatial momentum and with
Lebesgue measure on the free Cartesian wave vectors. -/
theorem ae_reserveSpatialEmbedding_norm_sq (p : Profile c M ϑ j) (h : l + 1 = 2 + n)
    (u : ShapeField (2+n))
    (hu : ∀ i, Measurable (fun z : Space3 × Shell (2+n) => u z.1 z.2 i))
    (hs : ∀ P q, SpinScreened q (u P q)) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      (∫⁻ q : Shell l, ENNReal.ofReal (∑ i, ‖reserveSpatialEmbedding p h u P q i‖ ^ 2)) =
        ∫⁻ q, ENNReal.ofReal (∑ i, ‖u P q i‖ ^ 2) ∂occupationRestMeasure n := by
  have hsA : ∀ᵐ z : OccupationLogMassSpace n ∂occupationLogMassProduct n,
      SpinScreened z.1.2 (profileAmplitude p u z) :=
    ae_of_all _ fun z => spinScreened_const_mul _ (hs z.1.1 z.1.2)
  have hcart : ∀ᵐ k : Shell (2+n) ∂volume, massShell (c.hbar • k) :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n))) c.quantum.ne').ae
      (ae_shell_massShell c (by omega))
  have hnorm := ae_lintegral_spatialShell_radialReturn_norm_sq c ϑ h
    (profileAmplitude_measurable p u hu) hsA
  filter_upwards [hnorm, ae_spatialShell_of_ae c h hcart] with P hP hk hPE
  have hprof : (∫⁻ q, (∫⁻ y : ℝ, ENNReal.ofReal (∑ i, ‖profileAmplitude p u ((P,q),y) i‖ ^ 2))
      ∂occupationRestMeasure n) = ∫⁻ q, ENNReal.ofReal (∑ i, ‖u P q i‖ ^ 2) ∂occupationRestMeasure n :=
    lintegral_congr fun q => profileAmplitude_integrate p u hPE q
  rw [hprof] at hP
  rw [← hP]
  have hmeas : Measurable (fun q : Shell l => ENNReal.ofReal
      (∑ i, ‖cartesian c (occupationRadialReturn ϑ (profileAmplitude p u)) (spatialShell c P h q) i‖ ^ 2)) := by
    have hg : Measurable (fun q : Shell l => spatialShell c P h q) :=
      (measurable_spatialShell c h).comp (measurable_const.prodMk measurable_id)
    exact (Finset.measurable_sum _ fun i _ =>
      ((measurable_cartesian_component c (measurable_occupationRadialReturn ϑ
        (profileAmplitude_measurable p u hu) i)).comp hg).norm.pow_const _).ennreal_ofReal
  rw [← lintegral_const_mul'' _ hmeas.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hk] with q hq
  have he := profileAmplitude_return p u hq
  simp only [reserveSpatialEmbedding, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg c.quantum.le _)),
    ← Finset.mul_sum, ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg c.quantum.le _))]
  unfold cartesian
  rw [he]

end QG.Scalar.Scattering
