import QG.Scalar.Scattering.UpperClock.Operators.CellReferencePacket
import QG.Scalar.Scattering.UpperClock.Operators.CellReferenceRead
import QG.Scalar.Scattering.Delay.DelayPairChart
import Mathlib.MeasureTheory.Group.Prod

/-! The all-scalar reference projection in the physical two-particle sector. -/
noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate Topology ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialDelay Canonical.CellFrame

namespace ReferencePair

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {M : UpperMesh} {x : Realized c} {massFloor high : ℝ}

abbrev pairVolume := (volume : Measure Space3).prod (volume : Measure Space3)
abbrev ReadL2 := Lp ℂ 2 (volume : Measure Space3)
abbrev PairL2 := Lp ℂ 2 pairVolume
abbrev scalarSpin := Canonical.CellFrame.allScalar

def shear : (Space3 × Space3) ≃ᵐ (Space3 × Space3) where
  toEquiv :=
    { toFun := fun z => (z.2, z.1 - z.2)
      invFun := fun z => (z.2 + z.1, z.1)
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp }
  measurable_toFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)
  measurable_invFun := (measurable_snd.add measurable_fst).prodMk measurable_fst

def pairChart : Space3 × Space3 ≃ᵐ Shell 2 := shear.trans MeasurableEquiv.finTwoArrow.symm

@[simp] theorem chart_apply (P q : Space3) : pairChart (P,q) = delayCartesianPair P q := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem chart_symm (k : Shell 2) : pairChart.symm k = (k 0 + k 1,k 0) := by
  change (k 1 + k 0,k 0) = _
  rw [add_comm]

theorem chart_preserving : MeasurePreserving pairChart pairVolume volume := by
  have hs : MeasurePreserving shear pairVolume pairVolume := by
    simpa only [shear, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, sub_eq_add_neg, add_comm] using
      (measurePreserving_prod_neg_add_swap (volume : Measure Space3) volume)
  exact ((volume_preserving_finTwoArrow Space3).symm MeasurableEquiv.finTwoArrow).comp hs

private def legChart : Shell 1 ≃ᵐ Space3 := MeasurableEquiv.piUnique _

private theorem legChart_preserving : MeasurePreserving legChart volume volume :=
  volume_preserving_piUnique _

theorem physical_chart (P : Space3) (q : Shell 1) :
    atSpatial c P q = pairChart (c.hbar⁻¹ • P,legChart q) := by
  funext i
  fin_cases i
  · rfl
  · change c.hbar⁻¹ • P - (∑ i, q i) = _
    rw [Fin.sum_univ_one]
    rfl

/-- The physical total rescales three outer Lebesgue coordinates, leaving each
Shell 1 fibre with the same first-leg measure. -/
theorem physical_map_volume (c : Constants) :
    Measure.map (fun z : Space3 × Shell 1 => atSpatial c z.1 z.2)
      ((volume : Measure Space3).prod (volume : Measure (Shell 1))) =
        ENNReal.ofReal (c.hbar ^ 3) • (volume : Measure (Shell 2)) := by
  let F := Prod.map (fun P : Space3 => c.hbar⁻¹ • P) legChart
  have hf : Measurable (fun P : Space3 => c.hbar⁻¹ • P) := measurable_const_smul _
  have hg : MeasurePreserving legChart volume volume := legChart_preserving
  have he : (fun z : Space3 × Shell 1 => atSpatial c z.1 z.2) = pairChart ∘ F := by
    funext z
    exact physical_chart z.1 z.2
  rw [he]
  rw [← Measure.map_map pairChart.measurable (hf.prodMap legChart.measurable),
    ← Measure.map_prod_map _ _ hf legChart.measurable, hg.map_eq,
    Measure.map_addHaar_smul _ (inv_ne_zero c.quantum.ne')]
  have hd : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  rw [hd, inv_pow, inv_inv, abs_of_nonneg (pow_nonneg c.quantum.le _),
    Measure.prod_smul_left, Measure.map_smul _ pairChart.measurable.aemeasurable,
    chart_preserving.map_eq]
theorem ae_physical_chart {p : Shell 2 → Prop} (hp : ∀ᵐ k ∂volume, p k) :
    ∀ᵐ P : Space3 ∂volume, ∀ᵐ q : Shell 1 ∂volume, p (atSpatial c P q) := by
  have ha := Measure.ae_ae_of_ae_prod (chart_preserving.quasiMeasurePreserving.ae hp)
  exact (Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
    (inv_ne_zero c.quantum.ne')).ae (ha.mono fun P hP =>
      legChart_preserving.quasiMeasurePreserving.ae hP) |>.mono fun P hP =>
        hP.mono fun q hq => physical_chart P q ▸ hq

theorem physical_fibre_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Shell 2 → E) (P : Space3) :
    (∫ q : Shell 1, F (atSpatial c P q)) =
      ∫ q : Space3, F (pairChart (c.hbar⁻¹ • P,q)) := by
  simp only [physical_chart]
  exact legChart_preserving.integral_comp legChart.measurableEmbedding (fun q : Space3 => F (pairChart (c.hbar⁻¹ • P,q)))

def frameSectors (x : Realized c) : Boson.Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

def pairWave (x : Realized c) : x.H.E →L[ℂ] PairL2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ pairChart chart_preserving).toContinuousLinearMap.comp
    (Fields.spinCoord (frameSectors x) 2 scalarSpin)

theorem pairWave_ae (x : Realized c) (v : x.H.E) :
    pairWave x v =ᵐ[pairVolume] fun z => x.F.wave 2 v (pairChart z) scalarSpin :=
  (Lp.coeFn_compMeasurePreserving (Fields.spinCoord (frameSectors x) 2 scalarSpin v)
      chart_preserving).trans
    (chart_preserving.quasiMeasurePreserving.ae (Fields.spinCoord_ae (frameSectors x) v scalarSpin))

variable (r : Reference x M massFloor high)

def val (z : Space3 × Space3) : ℝ := r.profile (pairChart z)

def denom (P : Space3) : ℝ := ∫ q, val r (P,q) ^ 2

theorem val_measurable : Measurable (val r) := (r.smooth 0).continuous.measurable.comp pairChart.measurable

theorem val_continuous (P : Space3) : Continuous (fun q => val r (P,q)) := by
  refine (r.smooth 0).continuous.comp ?_
  change Continuous (delayCartesianPair P)
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_const.sub continuous_id

theorem val_l2 (P : Space3) : MemLp (fun q => val r (P,q)) 2 volume := by
  obtain ⟨a, b, ha, hab, hr⟩ := r.annular
  have hcomp : HasCompactSupport (fun q => val r (P,q)) := by
    refine (isCompact_closedBall (0 : Space3) b).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ Metric.isClosed_closedBall)
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := (r.support _ hq).1 0
    rw [hr] at h
    exact h.2
  exact (val_continuous r P).memLp_of_hasCompactSupport hcomp

private theorem denom_nonneg (P : Space3) : 0 ≤ denom r P := integral_nonneg fun _ => sq_nonneg _

def field : ReferenceFibre.Profile (volume : Measure Space3) (volume : Measure Space3) where
  value := fun z => val r z / Real.sqrt (denom r z.1)
  measurable := (val_measurable r).div
    (Real.continuous_sqrt.measurable.comp
      (((val_measurable r).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.comp
        measurable_fst))
  l2 P := by
    simpa only [div_eq_mul_inv] using (val_l2 r P).mul_const (Real.sqrt (denom r P))⁻¹
  bound P := by
    by_cases hP : denom r P = 0
    · simp [hP]
    · simp only [div_pow, Real.sq_sqrt (denom_nonneg r P)]
      rw [integral_div]
      exact (div_self hP).le

def read (r : Reference x M massFloor high) : x.H.E →L[ℂ] ReadL2 :=
  (field r).read.comp (pairWave x)

def waveWrite (g : ReadL2) (k : Shell 2) (s : Spins 2) : ℂ :=
  if s = scalarSpin then (field r).writeValue g (pairChart.symm k) else 0

private theorem waveWrite_valid (g : ReadL2) (hg : MemLp ((field r).writeValue g) 2 pairVolume) :
    SymmetricSector (waveWrite r g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    by_cases hs : s = scalarSpin
    · simp only [waveWrite, hs, ite_true]
      change MemLp ((field r).writeValue g ∘ pairChart.symm) 2 (volume : Measure (Shell 2))
      exact hg.comp_measurePreserving (chart_preserving.symm pairChart)
    · simp [waveWrite, hs]
  · intro σ
    refine Eventually.of_forall fun k s => ?_
    have hs : s ∘ σ = scalarSpin ↔ s = scalarSpin := by
      refine ⟨fun h => ?_, fun h => by subst s; rfl⟩
      funext i
      simpa [scalarSpin, Canonical.CellFrame.allScalar] using congrFun h (σ.symm i)
    have hP : (pairChart.symm (k ∘ σ)).1 = (pairChart.symm k).1 := by
      simp only [chart_symm, Function.comp_apply]
      simpa only [Fin.sum_univ_two] using Equiv.sum_comp σ k
    simp only [waveWrite, hs, ReferenceFibre.Profile.writeValue, field, val,
      MeasurableEquiv.apply_symm_apply, hP, r.exchange]
  · refine Eventually.of_forall fun k i j => ?_
    have hz (a b : Axis) : Function.update i j (tt a b) ≠ scalarSpin := by
      intro h
      have hj := congrFun h j
      simp [tt, sc, scalarSpin, Canonical.CellFrame.allScalar] at hj
    simp [Screen, waveWrite, hz]

theorem readAdjoint_wave (g : ReadL2) :
    x.F.wave 2 ((read r).adjoint g) =ᵐ[volume] waveWrite r g ∧
      ∀ n, n ≠ 2 → x.F.wave n ((read r).adjoint g) =ᵐ[volume] 0 := by
  have ha := (field r).adjoint_ae g
  have hmem : MemLp ((field r).writeValue g) 2 pairVolume :=
    (memLp_congr_ae ha).mp (Lp.memLp ((field r).read.adjoint g))
  obtain ⟨u, hu, huz⟩ := Fields.single_sector (frameSectors x) (waveWrite_valid r g hmem)
  have hW : pairWave x u = (field r).read.adjoint g := by
    apply Lp.ext
    filter_upwards [pairWave_ae x u, chart_preserving.quasiMeasurePreserving.ae hu, ha]
      with z h₁ h₂ h₃
    change pairWave x u z = (field r).read.adjoint g z
    have h₂' : x.F.wave 2 u (pairChart z) scalarSpin = waveWrite r g (pairChart z) scalarSpin :=
      congrFun h₂ scalarSpin
    rw [h₁, h₃, h₂']
    simp only [waveWrite, ite_true, MeasurableEquiv.symm_apply_apply]
  suffices he : (read r).adjoint g = u by rw [he]; exact ⟨hu, huz⟩
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, Fields.sector_only_pairing (frameSectors x) huz,
    Fields.sector_pairing]
  change ⟪(field r).read (pairWave x v),g⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right, ← hW]
  have hiso := (Lp.compMeasurePreservingₗᵢ ℂ pairChart (p := 2) chart_preserving).inner_map_map
    (Fields.spinCoord (frameSectors x) 2 scalarSpin v) (Fields.spinCoord (frameSectors x) 2 scalarSpin u)
  change ⟪pairWave x v,pairWave x u⟫_ℂ = _ at hiso
  rw [hiso, Finset.sum_eq_single scalarSpin]
  · intro i _ hi
    have hz : Fields.spinCoord (frameSectors x) 2 i u = 0 := by
      apply Lp.ext
      filter_upwards [Fields.spinCoord_ae (frameSectors x) u i, hu,
        Lp.coeFn_zero ℂ (2 : ℝ≥0∞) (volume : Measure (Shell 2))] with k h₁ h₂ h₃
      simp only [h₁, congrFun h₂ i, h₃, Pi.zero_apply, waveWrite, ite_eq_right hi]
    simp [hz]
  · simp

/-- The reference-span operator is the Gram operator of the measured fibre read. -/
def Pb (r : Reference x M massFloor high) : Op x.H := (read r).adjoint.comp (read r)

theorem Pb_wave (v : x.H.E) :
    x.F.wave 2 (Pb r v) =ᵐ[volume] waveWrite r (read r v) :=
  (readAdjoint_wave r (read r v)).1

theorem Pb_other (v : x.H.E) (n : ℕ) (hn : n ≠ 2) :
    x.F.wave n (Pb r v) =ᵐ[volume] 0 :=
  (readAdjoint_wave r (read r v)).2 n hn

end ReferencePair
end QG.Scalar.Scattering
