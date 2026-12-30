import QG.Scalar.Scattering.Delay.FieldColumnForward
import QG.Scalar.Scattering.Transport.FieldPacketAdjoint
import QG.Scalar.Scattering.Transport.FieldReserve
import QG.Scalar.Scattering.Radial.OccupationRadialAdjoint

/-! The full radial carrier preserves field families up to errors vanishing at the chosen end. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private fieldManyPartitions mem_fieldManyPartitions
  from QG.Scalar.Scattering.Delay.FieldColumnForward
open private fieldReserve_restLp_phase from QG.Scalar.Scattering.Transport.FieldReserve
open private fieldReserveRadial_analytic from QG.Scalar.Scattering.Transport.FieldReserveRadial
open private reserve_sector_coord_le from QG.Scalar.Scattering.Reserves.ReserveProjectionDecay

variable {c : Constants} {x : Realized c} {ϑ : Cutoff} {w : ℕ → Option ℝ}

private def fieldTotalRadial_coord (x : Realized c) (ϑ : Cutoff) (n : ℕ) (i : Spins (2+n)) :
    x.H.E →L[ℂ] Lp ℂ 2 (occupationLogMassProduct n) :=
  (occupationFockRestLp c ϑ x.F n i).mkContinuous 1 fun v => by
    simpa only [one_mul] using reserve_sector_coord_le x ϑ n v i

private def fieldTotalRadial_operator (ϑ : Cutoff) (width : Option ℝ) (n : ℕ) :
    Lp ℂ 2 (occupationLogMassProduct n) →L[ℂ] Lp ℂ 2 (occupationLogMassProduct n) :=
  radialProductOperator ((volume : Measure Space3).prod (occupationRestMeasure n))
    (radialWidthOperator ϑ width)

private theorem fieldTotalRadial_chart_measurable (c : Constants) (ϑ : Cutoff) (n : ℕ) :
    Measurable (fun z : OccupationLogMassSpace n => c.hbar⁻¹ • occupationLogMassShell ϑ z) :=
  (measurable_occupationLogMassShell ϑ n).const_smul c.hbar⁻¹

private theorem fieldTotalRadial_cells (x : Realized c) (ϑ : Cutoff) {n : ℕ}
    (e : FieldEnergy c (2+n)) (v : x.H.E) (i : Spins (2+n)) :
    ∃ a : SignedPhasePartition (2+n) → Lp ℂ 2 (occupationLogMassProduct n),
      ∀ t, fieldTotalRadial_coord x ϑ n i (e.family x v t) =
        ∑ π ∈ fieldManyPartitions (2+n), fieldPacketPhase _ c
          (fieldTotalRadial_chart_measurable c ϑ n) π t (a π) := by
  classical
  obtain ⟨B, hB, hphase, hpartition⟩ := fieldSectorPhase_cells c e.measurable e.select
  let q (z : OccupationLogMassSpace n) := c.hbar⁻¹ • occupationLogMassShell ϑ z
  let D (π : SignedPhasePartition (2+n)) := q ⁻¹' B π
  let u := fieldTotalRadial_coord x ϑ n i v
  let s := fieldManyPartitions (2+n)
  have hcut (π : SignedPhasePartition (2+n)) : MemLp ((D π).indicator u) 2
      (occupationLogMassProduct n) :=
    (Lp.memLp u).indicator ((fieldTotalRadial_chart_measurable c ϑ n) (hB π)).nullMeasurableSet
  let a (π : SignedPhasePartition (2+n)) := (hcut π).toLp _
  refine ⟨a, fun t => ?_⟩
  let U (π : SignedPhasePartition (2+n)) :=
    fieldPacketPhase (occupationLogMassProduct n) c
      (fieldTotalRadial_chart_measurable c ϑ n) π t (a π)
  change fieldTotalRadial_coord x ϑ n i (e.family x v t) = ∑ π ∈ s, U π
  apply Lp.ext
  refine (fieldReserve_restLp_phase (ϑ := ϑ) x e.measurable e.symm i t v).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_fun_finsetSum s U).symm
  have hU (π : SignedPhasePartition (2+n)) :
      ⇑(U π) =ᵐ[occupationLogMassProduct n] fun z =>
        signedPhaseFactor c π t (q z) * (D π).indicator u z := by
    refine (fieldPacketPhase_ae _ c (fieldTotalRadial_chart_measurable c ϑ n) π t (a π)).trans ?_
    exact (hcut π).coeFn_toLp.mono fun z hz => congrArg (signedPhaseFactor c π t (q z) * ·) hz
  filter_upwards [ae_all_iff.mpr hU] with z hz
  obtain ⟨π, hπ, huniq⟩ := hpartition (q z)
  have hs : π ∈ s := mem_fieldManyPartitions.mpr ⟨e.g, (hphase π _ hπ).1, e.two, e.split⟩
  change cis (-(t / c.hbar) * e.value (q z)) * u z = ∑ ρ ∈ s, U ρ z
  rw [Finset.sum_eq_single_of_mem π hs]
  · rw [hz, indicator_of_mem (show z ∈ D π from hπ), (hphase π _ hπ).2]
    rfl
  · intro ρ _ hρ
    rw [hz, indicator_of_notMem (show z ∉ D ρ from fun h => hρ (huniq ρ h)), mul_zero]

private theorem fieldTotalRadial_other (T : Carrier x ϑ w) {k : ℕ}
    (e : FieldEnergy c k) (u : x.H.E) (t : ℝ) {l : ℕ} (hl : l ≠ k) :
    x.F.wave l (T.op (e.family x u t)) =ᵐ[volume] 0 := by
  by_cases h : 2 ≤ l
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    let v := e.family x u t
    have hzero : x.F.wave (2+m) (0 : x.H.E) =ᵐ[volume] 0 := Fields.wave_zero S _
    have he := (e.other x u t hl).trans hzero.symm
    have ho : Ordered (x.F.wave (2+m) v) := ⟨(x.F.valid _ v).1, (x.F.valid _ v).2.2⟩
    have hc := occupationCartesianRadialTransform_congr c ϑ (T.widthValid (2+m)) ho he
    exact (T.wave (2+m) v).trans (hc.trans ((T.wave (2+m) 0).symm.trans (by
      rw [map_zero]
      exact hzero)))
  · exact T.wave_small (Nat.lt_of_not_ge h) _

private theorem fieldTotalRadial_synthesis (T : Carrier x ϑ w) {n : ℕ}
    (e : FieldEnergy c (2+n)) (u : x.H.E) (t : ℝ) :
    T.op (e.family x u t) =
      ∑ i, (fieldTotalRadial_coord x ϑ n i).adjoint
        (fieldTotalRadial_operator ϑ (w (2+n)) n (fieldTotalRadial_coord x ϑ n i (e.family x u t))) := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply ext_inner_left ℂ
  intro v
  rw [Fields.sector_only_pairing S (fun _ => fieldTotalRadial_other T e u t), inner_sum]
  change sectorInner (x.F.wave (2+n) v) (x.F.wave (2+n) (T.op (e.family x u t))) = _
  rw [occupationFockRestLp_sector_inner c ϑ x.F]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjoint_inner_right]
  exact congrArg (fun z => ⟪occupationFockRestLp c ϑ x.F n i v, z⟫_ℂ)
    (occupationFockRestLp_carrier T (occupationRadialCarrier_restScreen x ϑ w) n i (e.family x u t))

private theorem fieldTotalRadial_packet_limit (T : Carrier x ϑ w) {n : ℕ}
    (π : SignedPhasePartition (2+n)) (out : Bool) (u : Lp ℂ 2 (occupationLogMassProduct n)) :
    ∃ v, Tendsto (fun t =>
      fieldTotalRadial_operator ϑ (w (2+n)) n
        (fieldPacketPhase _ c (fieldTotalRadial_chart_measurable c ϑ n) π t u) -
      fieldPacketPhase _ c (fieldTotalRadial_chart_measurable c ϑ n) π t v) (times out) (𝓝 0) := by
  let μ := (volume : Measure Space3).prod (occupationRestMeasure n)
  let R := fieldTotalRadial_operator ϑ (w (2+n)) n
  let U (t : ℝ) := fieldPacketPhase (occupationLogMassProduct n) c
    (fieldTotalRadial_chart_measurable c ϑ n) π t
  obtain ⟨v, hv⟩ := fieldRadialAction μ c ϑ (T.widthValid (2+n))
    (fieldTotalRadial_chart_measurable c ϑ n) π (fieldReserveRadial_analytic c ϑ π) out u
  let b : Lp ℂ 2 (occupationLogMassProduct n) := v
  refine ⟨b, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  refine (tendsto_iff_dist_tendsto_zero.mp hv).congr fun t => ?_
  change dist ((U t).symm (R (U t u))) b = ‖R (U t u) - U t b‖
  rw [← (U t).isometry.dist_eq, (U t).apply_symm_apply, dist_eq_norm]

/-- The radial carrier sends every finite physical field family into the
asymptotic norm closure of the same families. -/
theorem fieldTotalRadial (T : Carrier x ϑ w) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) T.op := by
  apply FieldAction.families
  intro k e u
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (e.two.trans e.split.le)
  let R := fieldTotalRadial_operator ϑ (w (2+n)) n
  let A (i : Spins (2+n)) := fieldTotalRadial_coord x ϑ n i
  let s := fieldManyPartitions (2+n)
  let U (π : SignedPhasePartition (2+n)) (t : ℝ) :=
    fieldPacketPhase (occupationLogMassProduct n) c
      (fieldTotalRadial_chart_measurable c ϑ n) π t
  have hcoord (i : Spins (2+n)) :
      (fun t => (A i).adjoint (R (A i (e.family x u t)))) ∈ fieldClose out (fieldFamilies x) := by
    obtain ⟨a, ha⟩ := fieldTotalRadial_cells x ϑ e u i
    have hbranch (π : SignedPhasePartition (2+n)) (hπ : π ∈ s) :
        (fun t => (A i).adjoint (R (U π t (a π)))) ∈ fieldClose out (fieldFamilies x) := by
      obtain ⟨b, hb⟩ := fieldTotalRadial_packet_limit T π out (a π)
      have hmem : (fun t => (A i).adjoint (U π t b)) ∈ fieldFamilies x :=
        fieldPacketAdjoint x (fieldTotalRadial_chart_measurable c ϑ n) (A i)
          (fun hm he t v => fieldReserve_restLp_phase (ϑ := ϑ) x hm he i t v)
          (mem_fieldManyPartitions.mp hπ) b
      apply fieldClose_of_sub (fieldClose_base out hmem)
      have h := ((A i).adjoint.continuous.tendsto 0).comp hb
      change Tendsto (fun t => (A i).adjoint (R (U π t (a π)) - U π t b))
        (times out) (𝓝 ((A i).adjoint 0)) at h
      simpa only [map_zero, map_sub] using h
    have hsum : (fun t => (A i).adjoint (R (A i (e.family x u t)))) =
        ∑ π ∈ s, (fun t => (A i).adjoint (R (U π t (a π)))) := by
      funext t
      rw [Finset.sum_apply]
      change (A i).adjoint (R (fieldTotalRadial_coord x ϑ n i (e.family x u t))) = _
      rw [ha t, map_sum, map_sum]
    rw [hsum]
    exact (fieldClose out (fieldFamilies x)).sum_mem hbranch
  have hsum : (fun t => T.op (e.family x u t)) =
      ∑ i, (fun t => (A i).adjoint (R (A i (e.family x u t)))) := by
    funext t
    rw [Finset.sum_apply]
    exact fieldTotalRadial_synthesis T e u t
  rw [hsum]
  exact (fieldClose out (fieldFamilies x)).sum_mem fun i _ => hcoord i

end QG.Scalar.Scattering
