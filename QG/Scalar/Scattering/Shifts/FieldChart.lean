import QG.Scalar.Scattering.Transport.FieldSlotPhase
import QG.Scalar.Scattering.Transport.FieldRadialAction
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp

/-! Cartesian columns in spectral charts at fixed spatial total and spectators. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private LowerClockCartesian lowerClock_cartesianMeasure
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private spectralNormalization lintegral_occupationSpectralMeasure_cartesian
  from QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian

/-- A chart for the active spectral measure with its spatial total as the first coordinate. -/
structure FieldChart {X : Type} [MeasurableSpace X] (μ : Measure X) (m : ℕ) where
  domain : Set (Space3 × X)
  point : Space3 × X → Shell (2+m)
  meas : MeasurableSet domain
  measurable : Measurable point
  law : (((volume : Measure Space3).prod μ).restrict domain).map point =
    occupationSpectralMeasure m
  total_eq : ∀ z ∈ domain, (total (point z)).2 = z.1

abbrev fieldChartBase (n : ℕ) := (volume : Measure (Shell n)).prod (volume : Measure Space3)

namespace FieldChart

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {m : ℕ} (d : FieldChart μ m)

private abbrev ChartSpace (n : ℕ) (X : Type) := (Shell n × Space3) × X

private def chartDomain (n : ℕ) : Set (ChartSpace n X) :=
  (fun z => (z.1.2, z.2)) ⁻¹' d.domain

private theorem chartDomain_measurable (n : ℕ) : MeasurableSet (d.chartDomain n) :=
  (measurable_snd.comp measurable_fst |>.prodMk measurable_snd) d.meas

private def shellPoint (n : ℕ) (z : ChartSpace n X) : Shell n × Shell (2+m) :=
  (z.1.1, d.point (z.1.2, z.2))

private theorem shellPoint_preserving [SFinite μ] (n : ℕ) :
    MeasurePreserving (d.shellPoint n) (((fieldChartBase n).prod μ).restrict (d.chartDomain n))
      ((volume : Measure (Shell n)).prod (occupationSpectralMeasure m)) := by
  let ν : Measure (Shell n) := volume
  let ξ : Measure (Space3 × X) := (volume : Measure Space3).prod μ
  have h := (measurePreserving_prodAssoc ν (volume : Measure Space3) μ).restrict_preimage
    (measurable_snd d.meas)
  rw [show Prod.snd ⁻¹' d.domain = univ ×ˢ d.domain by
    ext z
    simp] at h
  have hdom : (MeasurableEquiv.prodAssoc : ChartSpace n X ≃ᵐ Shell n × (Space3 × X))
      ⁻¹' (univ ×ˢ d.domain) = d.chartDomain n := by
    ext z
    simp [chartDomain]
    rfl
  rw [hdom, ← Measure.prod_restrict, Measure.restrict_univ] at h
  have hd : MeasurePreserving d.point (ξ.restrict d.domain) (occupationSpectralMeasure m) :=
    ⟨d.measurable, d.law⟩
  exact ((MeasurePreserving.id ν).prod hd).comp h

private def cartPoint (c : Constants) (n : ℕ) (z : ChartSpace n X) :
    LowerClockCartesian m n :=
  (z.1.1, c.hbar⁻¹ • d.point (z.1.2, z.2))

private theorem cartPoint_measurable (c : Constants) (n : ℕ) :
    Measurable (d.cartPoint c n) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_const_smul _).comp (d.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

private theorem cartPoint_quasi [SFinite μ] (c : Constants) (n : ℕ) :
    QuasiMeasurePreserving (d.cartPoint c n)
      (((fieldChartBase n).prod μ).restrict (d.chartDomain n))
      (lowerClock_cartesianMeasure m n) := by
  let : SFinite (occupationSpectralMeasure m) := by
    unfold occupationSpectralMeasure
    infer_instance
  let ν : Measure (Shell n) := volume
  have hs : occupationSpectralMeasure m ≪ (volume : Measure (Shell (2+m))) :=
    withDensity_absolutelyContinuous _ _
  have hp : ν.prod (occupationSpectralMeasure m) ≪
      ν.prod (volume : Measure (Shell (2+m))) :=
    Measure.AbsolutelyContinuous.prod AbsolutelyContinuous.rfl hs
  have h := (d.shellPoint_preserving n).quasiMeasurePreserving.mono_right hp
  exact (MeasureTheory.QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id ν)
    (quasiMeasurePreserving_smul (volume : Measure (Shell (2+m)))
      (inv_ne_zero c.quantum.ne'))).comp h

private theorem lintegral_cartPoint [SFinite μ] (c : Constants) (n : ℕ)
    {F : LowerClockCartesian m n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z in d.chartDomain n, ENNReal.ofReal (jac c (d.shellPoint n z).2 ^ 2) *
        F (d.cartPoint c n z) ∂(fieldChartBase n).prod μ) =
      spectralNormalization * ∫⁻ z, F z ∂lowerClock_cartesianMeasure m n := by
  let W (p : Shell (2+m)) := ENNReal.ofReal (jac c p ^ 2)
  have hW : Measurable W := by unfold W jac; fun_prop
  let G (z : Shell n × Shell (2+m)) := W z.2 * F (z.1, c.hbar⁻¹ • z.2)
  have hG : Measurable G := (hW.comp measurable_snd).mul
    (hF.comp (measurable_fst.prodMk ((measurable_const_smul _).comp measurable_snd)))
  let : SFinite (occupationSpectralMeasure m) := by
    unfold occupationSpectralMeasure
    infer_instance
  change (∫⁻ z in d.chartDomain n, G (d.shellPoint n z) ∂(fieldChartBase n).prod μ) = _
  rw [(d.shellPoint_preserving n).lintegral_comp hG, lintegral_prod _ hG.aemeasurable]
  change (∫⁻ k, ∫⁻ p, W p * F (k, c.hbar⁻¹ • p) ∂occupationSpectralMeasure m) = _
  calc
    _ = ∫⁻ k, spectralNormalization * ∫⁻ p, F (k, p) :=
      lintegral_congr fun k => lintegral_occupationSpectralMeasure_cartesian c m
        (F := fun p => F (k, p)) (hF.comp (measurable_const.prodMk measurable_id))
    _ = _ := by
      rw [lintegral_const_mul _ hF.lintegral_prod_right', lowerClock_cartesianMeasure,
        lintegral_prod _ hF.aemeasurable]

private def coordRep (c : Constants) (n : ℕ) (u : LowerClockCartesianL2 m n)
    (z : ChartSpace n X) : ℂ :=
  (d.chartDomain n).indicator (fun z => (jac c (d.shellPoint n z).2 : ℂ) * u (d.cartPoint c n z)) z

private theorem coordRep_measurable [SFinite μ] (c : Constants) (n : ℕ)
    (u : LowerClockCartesianL2 m n) : Measurable (d.coordRep c n u) := by
  have hJ : Measurable (fun p : Shell (2+m) => (jac c p : ℂ)) := by
    unfold jac
    fun_prop
  have hJ' := hJ.comp (measurable_snd.comp (d.shellPoint_preserving n).measurable)
  exact (hJ'.mul ((Lp.stronglyMeasurable u).measurable.comp (d.cartPoint_measurable c n))).indicator
    (d.chartDomain_measurable n)

private theorem lintegral_norm_sq_toLp {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {f : Y → ℂ} (hf : MemLp f 2 ν) :
    (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂ν) = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  rw [← Recognition.sqRepEq (μ := ν) (f := f) hf, Recognition.sqNorm hf]
  exact (ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by decide))
    (Eventually.of_forall fun z => sq_nonneg ‖f z‖)).symm

private theorem coordRep_norm_sq [SFinite μ] (c : Constants) (n : ℕ)
    (u : LowerClockCartesianL2 m n) :
    (∫⁻ z, ENNReal.ofReal (‖d.coordRep c n u z‖ ^ 2) ∂(fieldChartBase n).prod μ) =
      ENNReal.ofReal ((2 * Real.pi)^4 * ‖u‖ ^ 2) := by
  let F (z : LowerClockCartesian m n) := ENNReal.ofReal (‖u z‖ ^ 2)
  have hF : Measurable F := ((Lp.stronglyMeasurable u).measurable.norm.pow_const _).ennreal_ofReal
  let G (z : ChartSpace n X) := ENNReal.ofReal (jac c (d.shellPoint n z).2 ^ 2) *
    F (d.cartPoint c n z)
  calc
    _ = ∫⁻ z, (d.chartDomain n).indicator G z ∂(fieldChartBase n).prod μ := by
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ d.chartDomain n
      · simp only [coordRep, indicator_of_mem hz, G, F, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
      · simp [coordRep, hz]
    _ = _ := by
      rw [lintegral_indicator (d.chartDomain_measurable n), d.lintegral_cartPoint c n hF]
      change spectralNormalization * (∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2)
        ∂lowerClock_cartesianMeasure m n) = _
      rw [lintegral_norm_sq_toLp (Lp.memLp u), Lp.toLp_coeFn, spectralNormalization,
        ← ENNReal.ofReal_mul (by positivity)]

private theorem coordRep_memLp [SFinite μ] (c : Constants) (n : ℕ)
    (u : LowerClockCartesianL2 m n) : MemLp (d.coordRep c n u) 2 ((fieldChartBase n).prod μ) := by
  rw [memLp_two_iff_ofReal_sq (d.coordRep_measurable c n u), d.coordRep_norm_sq c n u]
  exact ENNReal.ofReal_lt_top

private def coordLp [SFinite μ] (c : Constants) (n : ℕ) (u : LowerClockCartesianL2 m n) :
    Lp ℂ 2 ((fieldChartBase n).prod μ) :=
  (d.coordRep_memLp c n u).toLp _

private theorem coordLp_ae [SFinite μ] (c : Constants) (n : ℕ) (u : LowerClockCartesianL2 m n) :
    (d.coordLp c n u : ChartSpace n X → ℂ) =ᵐ[(fieldChartBase n).prod μ] d.coordRep c n u :=
  (d.coordRep_memLp c n u).coeFn_toLp

private theorem coordLp_norm_sq [SFinite μ] (c : Constants) (n : ℕ)
    (u : LowerClockCartesianL2 m n) :
    ‖d.coordLp c n u‖ ^ 2 = (2 * Real.pi)^4 * ‖u‖ ^ 2 := by
  have h := (lintegral_norm_sq_toLp (d.coordRep_memLp c n u)).symm.trans
    (d.coordRep_norm_sq c n u)
  have hnonneg : 0 ≤ (2 * Real.pi)^4 * ‖u‖ ^ 2 := by positivity
  simpa only [coordLp, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hnonneg]
    using congrArg ENNReal.toReal h

private def coordLinear [SFinite μ] (c : Constants) (n : ℕ) :
    LowerClockCartesianL2 m n →ₗ[ℂ] Lp ℂ 2 ((fieldChartBase n).prod μ) where
  toFun := d.coordLp c n
  map_add' u v := by
    apply Lp.ext
    have h := (ae_restrict_iff' (d.chartDomain_measurable n)).mp
      ((d.cartPoint_quasi c n).ae (Lp.coeFn_add u v))
    filter_upwards [d.coordLp_ae c n (u+v), d.coordLp_ae c n u, d.coordLp_ae c n v,
      Lp.coeFn_add (d.coordLp c n u) (d.coordLp c n v), h] with z huv hu hv hab hz
    change d.coordLp c n (u+v) z = (d.coordLp c n u + d.coordLp c n v) z
    rw [huv, hab, Pi.add_apply, hu, hv]
    by_cases hmem : z ∈ d.chartDomain n
    · simp only [coordRep, indicator_of_mem hmem, hz hmem, Pi.add_apply, mul_add]
    · simp [coordRep, hmem]
  map_smul' b u := by
    apply Lp.ext
    have h := (ae_restrict_iff' (d.chartDomain_measurable n)).mp
      ((d.cartPoint_quasi c n).ae (Lp.coeFn_smul b u))
    filter_upwards [d.coordLp_ae c n (b • u), d.coordLp_ae c n u,
      Lp.coeFn_smul b (d.coordLp c n u), h] with z hbu hu hb hz
    change d.coordLp c n (b • u) z = (b • d.coordLp c n u) z
    rw [hbu, hb, Pi.smul_apply, hu]
    by_cases hmem : z ∈ d.chartDomain n
    · simp only [coordRep, indicator_of_mem hmem, hz hmem, Pi.smul_apply, smul_eq_mul]
      ac_rfl
    · simp [coordRep, hmem]

/-- The Jacobian-weighted pullback of an active Cartesian column on the chart domain. -/
def coord [SFinite μ] (c : Constants) (n : ℕ) :
    LowerClockCartesianL2 m n →L[ℂ] Lp ℂ 2 ((fieldChartBase n).prod μ) :=
  (d.coordLinear c n).mkContinuous ((2 * Real.pi)^2) (by
    intro u
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖d.coordLp c n u‖ ^ 2 ≤ _
    rw [d.coordLp_norm_sq c n u]
    exact le_of_eq (by ring))

theorem coord_ae [SFinite μ] (c : Constants) (n : ℕ) (u : LowerClockCartesianL2 m n) :
    (d.coord c n u : ChartSpace n X → ℂ) =ᵐ[(fieldChartBase n).prod μ] fun z =>
      d.domain.indicator (fun y => (jac c (d.point y) : ℂ) *
        u (z.1.1, c.hbar⁻¹ • d.point y)) (z.1.2, z.2) := by
  filter_upwards [d.coordLp_ae c n u] with z hz
  change d.coordLp c n u z = _
  rw [hz]
  by_cases h : (z.1.2,z.2) ∈ d.domain
  · have h' : z ∈ d.chartDomain n := h
    simp only [coordRep, indicator_of_mem h, indicator_of_mem h', shellPoint, cartPoint]
  · have h' : z ∉ d.chartDomain n := h
    simp only [coordRep, indicator_of_notMem h, indicator_of_notMem h']

/-- The chart pullback preserves the inner product up to the spectral normalization. -/
theorem coord_inner [SFinite μ] (c : Constants) (n : ℕ) (u v : LowerClockCartesianL2 m n) :
    ⟪d.coord c n u, d.coord c n v⟫_ℂ = (((2 * Real.pi)^4 : ℝ) : ℂ) * ⟪u,v⟫_ℂ := by
  let T := d.coord c n
  have h (w : LowerClockCartesianL2 m n) :
      ‖T w‖ ^ 2 = (2 * Real.pi)^4 * ‖w‖ ^ 2 :=
    d.coordLp_norm_sq c n w
  change ⟪T u, T v⟫_ℂ = _ * ⟪u,v⟫_ℂ
  rw [inner_eq_sum_norm_sq_div_four (T u), inner_eq_sum_norm_sq_div_four u]
  simp only [← map_smul, ← map_add, ← map_sub, RCLike.ofReal_eq_complex_ofReal]
  simp only [← Complex.ofReal_pow, h, Complex.ofReal_mul]
  ring

/-- The rescaled active momenta followed by the spectator momenta. -/
def momentum (c : Constants) (n : ℕ) (z : ChartSpace n X) : Shell (2+m+n) :=
  Fin.append (c.hbar⁻¹ • d.point (z.1.2,z.2)) z.1.1

theorem momentum_measurable (c : Constants) (n : ℕ) : Measurable (d.momentum c n) :=
  (fin_append_volume_preserving (V := Space3) (2+m) n).measurable.comp
    (measurable_swap.comp (d.cartPoint_measurable c n))

theorem coord_phase [SFinite μ] (c : Constants) (n : ℕ)
    (π : SignedPhasePartition (2+m+n)) (t : ℝ) (u : LowerClockCartesianL2 m n) :
    d.coord c n (fieldSlotPhase c π t u) =
      fieldPacketPhase _ c (d.momentum_measurable c n) π t (d.coord c n u) := by
  apply Lp.ext
  have h := (ae_restrict_iff' (d.chartDomain_measurable n)).mp
    ((d.cartPoint_quasi c n).ae (fieldSlotPhase_ae c π t u))
  filter_upwards [d.coordLp_ae c n (fieldSlotPhase c π t u), d.coordLp_ae c n u,
    fieldPacketPhase_ae _ c (d.momentum_measurable c n) π t (d.coord c n u), h]
    with z hphase hu hpacket hslot
  change d.coordLp c n (fieldSlotPhase c π t u) z =
    (fieldPacketPhase _ c (d.momentum_measurable c n) π t (d.coord c n u)) z
  rw [hphase, hpacket]
  change d.coordRep c n (fieldSlotPhase c π t u) z =
    signedPhaseFactor c π t (d.momentum c n z) * d.coordLp c n u z
  rw [hu]
  by_cases hmem : z ∈ d.chartDomain n
  · simp only [coordRep, indicator_of_mem hmem]
    rw [hslot hmem]
    change (jac c (d.shellPoint n z).2 : ℂ) *
        (signedPhaseFactor c π t (d.momentum c n z) * u (d.cartPoint c n z)) =
      signedPhaseFactor c π t (d.momentum c n z) *
        ((jac c (d.shellPoint n z).2 : ℂ) * u (d.cartPoint c n z))
    ac_rfl
  · simp [coordRep, hmem]

theorem coord_adjoint_phase [SFinite μ] (c : Constants) (n : ℕ)
    (π : SignedPhasePartition (2+m+n)) (t : ℝ) (u : Lp ℂ 2 ((fieldChartBase n).prod μ)) :
    (d.coord c n).adjoint (fieldPacketPhase _ c (d.momentum_measurable c n) π t u) =
      fieldSlotPhase c π t ((d.coord c n).adjoint u) := by
  let T := d.coord c n
  let S := fieldSlotPhase c π t
  let P := fieldPacketPhase ((fieldChartBase n).prod μ) c (d.momentum_measurable c n) π t
  have hinv (v : LowerClockCartesianL2 m n) : P.symm (T v) = T (S.symm v) := by
    apply P.injective
    rw [P.apply_symm_apply, ← d.coord_phase c n π t (S.symm v)]
    change T v = T (S (S.symm v))
    rw [S.apply_symm_apply]
  change T.adjoint (P u) = S (T.adjoint u)
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, P.inner_map_eq_flip, hinv,
    S.inner_map_eq_flip, ContinuousLinearMap.adjoint_inner_left]

end FieldChart

end QG.Scalar.Scattering
