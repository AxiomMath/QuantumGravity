import QG.Scalar.Scattering.Transport.FieldRadialGap
import QG.Scalar.Scattering.Transport.FieldRadialRead
import QG.Scalar.Scattering.Radial.RadialHardDilation

/-! The free date drives decay even for a constant split gap. After
squaring a radial read the two log masses move under one dilation, with
an energy difference and a gap difference of the same sign. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay
open private shellAt_smul_total from QG.Scalar.Scattering.Radial.RadialHardDilation

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

def oppositePhase (c : Constants) (ϑ : Cutoff) (p : SignedPhasePartition (2+n))
    (r s : ℝ) (z : OccupationLogMassSpace n) : ℝ :=
  -(r / c.hbar) * (momentumAt ϑ z.1.1 z.2).1 +
    s * splitGap c p (c.hbar⁻¹ • occupationLogMassShell ϑ z)

theorem oppositePhase_measurable (c : Constants) (ϑ : Cutoff)
    (p : SignedPhasePartition (2+n)) (r s : ℝ) : Measurable (oppositePhase c ϑ p r s) := by
  have he : Measurable (fun z : OccupationLogMassSpace n => (momentumAt ϑ z.1.1 z.2).1) := by
    unfold momentumAt massAt
    fun_prop
  have hg := (splitGap_continuous c p).measurable.comp
    ((measurable_occupationLogMassShell ϑ n).const_smul c.hbar⁻¹)
  exact (he.const_mul _).add (hg.const_mul _)

private theorem oppositePhase_scale (c : Constants) (ϑ : Cutoff)
    (p : SignedPhasePartition (2+n)) (r s a : ℝ) (ha : 0 < a) (z : OccupationLogMassSpace n) :
    oppositePhase c ϑ p r s ((a • z.1.1, z.1.2), z.2 + Real.log a) =
      a * oppositePhase c ϑ p r s z := by
  simp only [oppositePhase, occupationLogMassShell]
  rw [shellAt_smul_total ϑ ha, smul_comm c.hbar⁻¹ a, splitGap_smul c p a ha,
    momentumAt_smul_add_log ϑ ha, Prod.smul_fst, smul_eq_mul]
  ring

private theorem phase_distance (c : Constants) {r s E F g h : ℝ} (hrs : r*s ≤ 0)
    (horder : 0 ≤ (E-F)*(g-h)) :
    ‖r‖ * (‖E-F‖ / c.hbar) ≤ ‖(-(r/c.hbar)*E + s*g) - (-(r/c.hbar)*F + s*h)‖ := by
  rw [← mul_div_assoc, ← norm_mul, ← Real.norm_of_nonneg c.quantum.le, ← norm_div,
    Real.norm_eq_abs, Real.norm_eq_abs, ← sq_le_sq]
  have ha := mul_nonneg (div_nonneg (neg_nonneg.mpr hrs) c.quantum.le) horder
  have hb : 0 ≤ (-(r / c.hbar) * (E-F)) * (s * (g-h)) := by
    convert ha using 1
    ring
  rw [Real.norm_of_nonneg c.quantum.le, show r*(E-F)/c.hbar = (r/c.hbar)*(E-F) by ring]
  nlinarith only [hb, sq_nonneg (s * (g-h))]

private theorem oppositePhase_escape {ι : Type} {l : Filter ι} (c : Constants) (ϑ : Cutoff)
    {p : SignedPhasePartition (2+n)} (hp : IsSignedPhasePartition p)
    {r s : ι → ℝ} (hr : Tendsto r l (cocompact ℝ)) (hrs : ∀ᶠ t in l, r t*s t ≤ 0) :
    ∀ᵐ z : FieldRadialDouble n ∂(reserveBaseMeasure n).prod (volume : Measure (ℝ × ℝ)),
      Tendsto (fun t => oppositePhase c ϑ p (r t) (s t) (z.1,z.2.1) -
        oppositePhase c ϑ p (r t) (s t) (z.1,z.2.2)) l (cocompact ℝ) := by
  let _ : IsFiniteMeasure (occupationRestMeasure n) := finite_occupationRestMeasure n
  let _ : SFinite (reserveBaseMeasure n) := Measure.prod.instSFinite
  have hne : ∀ᵐ y : ℝ × ℝ ∂volume, y.1 ≠ y.2 := by
    rw [Measure.volume_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet).2
    exact .of_forall fun x => (Measure.ae_ne volume x).mono fun _ h => Ne.symm h
  have hshape : ∀ᵐ z ∂reserveBaseMeasure n, total z.2 = (1,0) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_occupationRestMeasure_total n)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hshape,
    Measure.quasiMeasurePreserving_snd.ae hne] with z hq hzy
  let E (y : ℝ) := (momentumAt ϑ z.1.1 y).1
  have hE : Monotone E := by
    intro x y hxy
    have hm : massAt ϑ x ≤ massAt ϑ y :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) ϑ.massUnit_pos.le
    exact Real.sqrt_le_sqrt (add_le_add le_rfl
      ((sq_le_sq₀ (massAt_pos ϑ x).le (massAt_pos ϑ y).le).mpr hm))
  have hg := splitGap_radial_mono c ϑ hp z.1.2 hq z.1.1
  have hd : 0 < ‖E z.2.1 - E z.2.2‖ / c.hbar :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
      ((momentumAt_energy_injective ϑ z.1.1).ne hzy))) c.quantum
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
  refine tendsto_atTop_mono' l ?_ ((tendsto_norm_cocompact_atTop.comp hr).atTop_mul_const hd)
  filter_upwards [hrs] with t ht
  apply phase_distance c ht
  rcases le_total z.2.1 z.2.2 with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hE h)) (sub_nonpos.mpr (hg h))
  · exact mul_nonneg (sub_nonneg.mpr (hE h)) (sub_nonneg.mpr (hg h))

/-- The varying angular vector may be tested against the read after
either choice of sign. Only the free date has to diverge. -/
theorem opposite_read_tendsto {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    (p : Profile c M ϑ j) {b : SignedPhasePartition (2+n)} (hb : IsSignedPhasePartition b)
    (f : Lp ℂ 2 (occupationLogMassProduct n)) {r s : ι → ℝ}
    (hr : Tendsto r l (cocompact ℝ)) (hrs : ∀ᶠ t in l, r t*s t ≤ 0) :
    Tendsto (fun t => ∫ z, ‖∫ y, cis (oppositePhase c ϑ b (r t) (s t) (z,y)) *
      ((p.value z.1 y : ℂ) * f (z,y))‖^2 ∂reserveBaseMeasure n) l (𝓝 0) :=
  field_radial_read_tendsto p f (fun t => oppositePhase c ϑ b (r t) (s t))
    (fun _ => oppositePhase_measurable _ _ _ _ _) (fun _ => oppositePhase_scale _ _ _ _ _)
    (oppositePhase_escape c ϑ hb hr hrs)

end QG.Scalar.Scattering
