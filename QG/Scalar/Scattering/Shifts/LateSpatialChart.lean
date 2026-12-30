import QG.Scalar.Scattering.Shifts.LateSpatialMeasure
import QG.Scalar.Scattering.UpperClock.TrialRows.FieldFibreOperator

/-! Return a fixed-spatial-total chart operator to its Cartesian row. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private FieldChart.chartDomain FieldChart.chartDomain_measurable FieldChart.cartPoint
  FieldChart.cartPoint_quasi from QG.Scalar.Scattering.Shifts.FieldChart

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000

private theorem late_spatial_coord_ae {X : Type} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {m n : ℕ} (d : FieldChart μ m) (c : Constants)
    {u : LowerClockCartesianL2 m n} {g : Shell n × Shell (2+m) → ℂ}
    (hu : ⇑u =ᵐ[(volume : Measure (Shell n)).prod volume] g) :
    ⇑(d.coord c n u) =ᵐ[(fieldChartBase n).prod μ] fun z =>
      d.domain.indicator (fun p => (jac c (d.point p) : ℂ) *
        g (z.1.1,c.hbar⁻¹ • d.point p)) (z.1.2,z.2) := by
  have h := (ae_restrict_iff' (FieldChart.chartDomain_measurable d n)).mp
    ((FieldChart.cartPoint_quasi d c n).ae hu)
  filter_upwards [d.coord_ae c n u,h] with z hz hgz
  rw [hz]
  by_cases hdom : (z.1.2,z.2) ∈ d.domain
  · have hEq : u (z.1.1,c.hbar⁻¹ • d.point (z.1.2,z.2)) =
        g (z.1.1,c.hbar⁻¹ • d.point (z.1.2,z.2)) := hgz hdom
    rw [indicator_of_mem hdom, indicator_of_mem hdom, hEq]
  · rw [indicator_of_notMem hdom, indicator_of_notMem hdom]

/-- When a chart kernel factors through Cartesian momenta, its adjoint
return is the corresponding spatial row with the two spectral factors. -/
theorem late_spatial_chart {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {m l n r : ℕ}
    (c : Constants) (d : FieldChart μ m) (f : FieldChart ν l)
    (e : Space3 × Shell r ≃ᵐ Shell (2+m))
    (he : MeasurePreserving e ((volume : Measure Space3).prod volume) volume)
    (hsum : ∀ v y, ∑ i, e (v,y) i = v)
    {H : (Shell n × Space3) × Y × X → ℂ}
    (h : FieldFibreBound (fieldChartBase n) μ ν H)
    (K : Shell (2+l) → Shell (2+m) → ℂ) (hKm : ∀ q, Measurable (K q))
    (hSupport : ∀ b y z, H (b,y,z) ≠ 0 → (b.2,z) ∈ d.domain ∧ (b.2,y) ∈ f.domain)
    (hFactor : ∀ b y z, (b.2,z) ∈ d.domain → (b.2,y) ∈ f.domain →
      H (b,y,z) = (jac c (f.point (b.2,y)) : ℂ) * (jac c (d.point (b.2,z)) : ℂ) *
        K (c.hbar⁻¹ • f.point (b.2,y)) (c.hbar⁻¹ • d.point (b.2,z)))
    (u : LowerClockCartesianL2 m n) (g : Shell n × Shell (2+m) → ℂ)
    (hg : Measurable g) (hu : ⇑u =ᵐ[(volume : Measure (Shell n)).prod volume] g)
    (v : LowerClockCartesianL2 l n)
    (hv : ⇑v =ᵐ[(volume : Measure (Shell n)).prod volume] fun q =>
      ∫ a : Shell r, K q.2 (e (∑ j, q.2 j,a)) * g (q.1,e (∑ j, q.2 j,a))) :
    (f.coord c n).adjoint (h.operator (d.coord c n u)) =
      ((((2*Real.pi)^8/c.hbar^3 : ℝ) : ℂ)) • v := by
  let R := ((2*Real.pi)^4 : ℝ)/c.hbar^3
  have hR : 0 ≤ R := by dsimp only [R]; positivity [c.quantum]
  let D (p : Space3) := {z : X | (p,z) ∈ d.domain}
  let Q (p : Space3) (z : X) := c.hbar⁻¹ • d.point (p,z)
  let J (p : Space3) (z : X) := jac c (d.point (p,z))
  let U (q : Shell n × Shell (2+l)) :=
    ∫ a : Shell r, K q.2 (e (∑ j, q.2 j,a)) * g (q.1,e (∑ j, q.2 j,a))
  have hInt : ∀ᵐ p : Space3 ∂volume, ∀ F : Shell (2+m) → ℂ, Measurable F →
      (∫ z in D p, (J p z : ℂ)^2 * F (Q p z) ∂μ) =
        (R : ℂ) * ∫ a : Shell r, F (e (c.hbar⁻¹ • p,a)) := by
    filter_upwards [late_spatial_measure d c e he hsum] with p hp
    intro F hF
    let W (z : X) := ENNReal.ofReal (J p z ^ 2)
    let ρ := (μ.restrict (D p)).withDensity W
    have hP := d.measurable.comp
      (measurable_const.prodMk measurable_id : Measurable (fun z : X => (p,z)))
    have hQ : Measurable (Q p) := (measurable_const_smul _).comp hP
    have hW : Measurable W := by
      have hJ : Measurable (fun k : Shell (2+m) => jac c k) := by unfold jac; fun_prop
      exact ((hJ.comp hP).pow_const 2).ennreal_ofReal
    have hE : Measurable (fun a : Shell r => e (c.hbar⁻¹ • p,a)) :=
      e.measurable.comp (measurable_const.prodMk measurable_id)
    have hMap : ρ.map (Q p) = ENNReal.ofReal R •
        (volume : Measure (Shell r)).map (fun a => e (c.hbar⁻¹ • p,a)) := hp
    calc
      _ = ∫ z, F (Q p z) ∂ρ := by
        rw [integral_withDensity_eq_integral_toReal_smul hW
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        simp only [W, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, Complex.ofReal_pow]
      _ = ∫ q, F q ∂ρ.map (Q p) :=
        (integral_map_of_stronglyMeasurable hQ hF.stronglyMeasurable).symm
      _ = _ := by
        rw [hMap, integral_smul_measure, ENNReal.toReal_ofReal hR,
          integral_map_of_stronglyMeasurable hE hF.stronglyMeasurable, Complex.real_smul]
  have hIntBase := (quasiMeasurePreserving_snd
    (μ := (volume : Measure (Shell n))) (ν := (volume : Measure Space3))).ae hInt
  have huChart := ae_ae_of_ae_prod (late_spatial_coord_ae d c hu)
  have hvChart := late_spatial_coord_ae f c (g := U) hv
  have hOp : h.operator (d.coord c n u) = (R : ℂ) • f.coord c n v := by
    apply Lp.ext
    filter_upwards [h.operator_ae (d.coord c n u), hvChart, Lp.coeFn_smul (R : ℂ) (f.coord c n v),
      (quasiMeasurePreserving_fst (ν := ν)).ae huChart,
      (quasiMeasurePreserving_fst (ν := ν)).ae hIntBase] with p hop hvp hsmul hup hip
    rw [hop, hsmul, Pi.smul_apply, hvp, smul_eq_mul]
    by_cases hp : (p.1.2,p.2) ∈ f.domain
    · let q := c.hbar⁻¹ • f.point (p.1.2,p.2)
      let Jf := (jac c (f.point (p.1.2,p.2)) : ℂ)
      let F (k : Shell (2+m)) := K q k * g (p.1.1,k)
      have hFm : Measurable F :=
        (hKm q).mul (hg.comp (measurable_const.prodMk measurable_id))
      have hD : MeasurableSet (D p.1.2) := (measurable_const.prodMk measurable_id) d.meas
      have hTotal : (∑ i, q i) = c.hbar⁻¹ • p.1.2 := by
        have ht := f.total_eq (p.1.2,p.2) hp
        simp only [total, Prod.snd_sum, nullVec] at ht
        simp only [q, Pi.smul_apply, ← Finset.smul_sum, ht]
      have hU : U (p.1.1,q) = ∫ a : Shell r, F (e (c.hbar⁻¹ • p.1.2,a)) := by
        dsimp only [U, F]
        rw [hTotal]
      rw [indicator_of_mem hp]
      change (∫ z, H (p.1,p.2,z) * d.coord c n u (p.1,z) ∂μ) =
        (R : ℂ) * (Jf * U (p.1.1,q))
      calc
        _ = ∫ z, (D p.1.2).indicator (fun z =>
            Jf * ((J p.1.2 z : ℂ)^2 * F (Q p.1.2 z))) z ∂μ := by
          apply integral_congr_ae
          filter_upwards [hup] with z hz
          by_cases hDmem : (p.1.2,z) ∈ d.domain
          · rw [indicator_of_mem (show z ∈ D p.1.2 from hDmem), hz, indicator_of_mem hDmem,
              hFactor p.1 p.2 z hDmem hp]
            dsimp only [F, Jf, J, Q, q]
            ring
          · rw [indicator_of_notMem (show z ∉ D p.1.2 from hDmem), hz, indicator_of_notMem hDmem,
              mul_zero]
        _ = _ := by
          rw [integral_indicator hD, integral_const_mul, hip F hFm, hU, mul_left_comm]
    · have hZero (z : X) : H (p.1,p.2,z) = 0 := by
        by_contra hn
        exact hp (hSupport p.1 p.2 z hn).2
      simp only [hZero, zero_mul, integral_zero, indicator_of_notMem hp, mul_zero]
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, hOp, inner_smul_right, f.coord_inner,
    inner_smul_right, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  dsimp only [R]
  ring

end QG.Scalar.Scattering
