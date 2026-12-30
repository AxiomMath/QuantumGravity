import QG.Scalar.Scattering.Shifts.FieldChart
import QG.Scalar.Scattering.Transport.FieldJointFibrePhase
import QG.Scalar.Scattering.UpperClock.TrialRows.FieldFibreOperator
import QG.Scalar.Scattering.Products.FieldSpatialTransport
import QG.Scalar.Scattering.Transport.FieldPackets

/-! Spatially conserving Hilbert-Schmidt rows between two charts. The base
retains the spectator legs. Both row directions have the same proof. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private FieldChart.chartDomain FieldChart.chartDomain_measurable
  from QG.Scalar.Scattering.Shifts.FieldChart

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {m l n : ℕ}
  (d : FieldChart μ m) (f : FieldChart ν l) (c : Constants)
  {K : (Shell n × Space3) × Y × X → ℂ} (hK : FieldFibreBound (fieldChartBase n) μ ν K)

private theorem fieldChart_ac {π : SignedPhasePartition (2+m+n)}
    (h : ∀ w : Shell n, (volume : Measure (Shell (2+m))).map (fun u =>
      ((total u).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w))) ≪
        (volume : Measure Space3).prod (volume : Measure ℝ)) :
    ∀ᵐ b ∂fieldChartBase n, (μ.restrict {x | (b,x) ∈ FieldChart.chartDomain d n}).map
      (fun x => signedPhaseEnergy c π (d.momentum c n (b,x))) ≪ (volume : Measure ℝ) := by
  apply fieldJointFibrePhase_ac (volume : Measure (Shell n)) (volume : Measure Space3) μ
    d.meas ((signedPhaseEnergy_continuous c π).measurable.comp (d.momentum_measurable c n))
  intro w
  let P : Shell (2+m) → Space3 × ℝ :=
    fun u => ((total u).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w))
  have ht : Measurable (fun u : Shell (2+m) => (total u).2) := by
    unfold total nullVec
    fun_prop
  have hP : Measurable P := ht.prodMk ((signedPhaseEnergy_continuous c π).measurable.comp
    ((fin_append_volume_preserving (V := Space3) (2+m) n).measurable.comp
      ((measurable_const_smul _).prodMk measurable_const)))
  have he : (fun z : Space3 × X =>
      (z.1, signedPhaseEnergy c π (d.momentum c n ((w,z.1),z.2)))) =ᵐ[
        ((volume : Measure Space3).prod μ).restrict d.domain] P ∘ d.point := by
    filter_upwards [ae_restrict_mem d.meas] with z hz
    exact Prod.ext (d.total_eq z hz).symm rfl
  simp only [Function.comp_apply]
  rw [Measure.map_congr he, ← Measure.map_map hP d.measurable, d.law]
  have hd : occupationSpectralMeasure m ≪ (volume : Measure (Shell (2+m))) :=
    withDensity_absolutelyContinuous _ _
  exact (hd.map hP).trans (h w)

variable (hs : ∀ b y x, K (b,y,x) ≠ 0 →
  (b.2,x) ∈ d.domain ∧ (b.2,y) ∈ f.domain)

include hs in
private theorem fieldChart_transport {π : SignedPhasePartition (2+m+n)}
    {ρ : SignedPhasePartition (2+l+n)}
    (he : ∀ (u : Shell (2+m)) (v : Shell (2+l)) (w : Shell n), (total u).2 = (total v).2 →
      signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w) =
        signedPhaseEnergy c ρ (Fin.append (c.hbar⁻¹ • v) w))
    (t : ℝ) (u : Lp ℂ 2 ((fieldChartBase n).prod μ)) :
    hK.operator (fieldPacketPhase _ c (d.momentum_measurable c n) π t u) =
      fieldPacketPhase _ c (f.momentum_measurable c n) ρ t (hK.operator u) := by
  let U := fieldPacketPhase ((fieldChartBase n).prod μ) c (d.momentum_measurable c n) π t
  have hU := ae_ae_of_ae_prod (fieldPacketPhase_ae _ c (d.momentum_measurable c n) π t u)
  apply Lp.ext
  filter_upwards [hK.operator_ae (U u), hK.operator_ae u,
    fieldPacketPhase_ae _ c (f.momentum_measurable c n) ρ t (hK.operator u),
    (quasiMeasurePreserving_fst (ν := ν)).ae hU] with z ho h hu hz
  change hK.operator (U u) z = _
  rw [ho,hu,h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  by_cases hk : K (z.1,z.2,x) = 0
  · simp only [hk, zero_mul, mul_zero]
  obtain ⟨h₁,h₂⟩ := hs z.1 z.2 x hk
  have hp : signedPhaseEnergy c π (d.momentum c n (z.1,x)) =
      signedPhaseEnergy c ρ (f.momentum c n z) :=
    he _ _ z.1.1 ((d.total_eq _ h₁).trans (f.total_eq _ h₂).symm)
  rw [hx]
  unfold signedPhaseFactor
  rw [hp, mul_left_comm]

include hs in
/-- Both possible contributions to the output belong to the same closed
packet space. This applies also to the adjoint by transposing the row. -/
theorem fieldChart_action (out : Bool) :
    FieldAction out (fieldPackets c m n) (fieldPackets c l n)
      ((f.coord c n).adjoint.comp (hK.operator.comp (d.coord c n))) := by
  apply FieldAction.packets
  intro π hp u
  simp only [ContinuousLinearMap.comp_apply, d.coord_phase]
  rcases fieldSpatialTransport c (b := l) hp with h | ⟨ρ,hρ,he⟩
  · have ha := hK.decay c (FieldChart.chartDomain_measurable d n)
      ((signedPhaseEnergy_continuous c π).measurable.comp (d.momentum_measurable c n))
      (fieldChart_ac d c h) (fun b y x hk => (hs b y x hk).1) (d.coord c n u)
    have ht := ((f.coord c n).adjoint.continuous.tendsto 0).comp
      (ha.mono_left (times_le_cocompact out))
    rw [map_zero] at ht
    exact fieldClose_zero _ ht
  · simp only [fieldChart_transport d f c hK hs he, f.coord_adjoint_phase]
    exact fieldClose_base out (fieldPackets_mem c hρ _)

end QG.Scalar.Scattering
