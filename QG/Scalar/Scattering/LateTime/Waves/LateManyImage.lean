import QG.Scalar.Scattering.Shifts.LateSpatialRow
import QG.Scalar.Scattering.LateTime.Waves.LateManyTrim
import QG.Scalar.Scattering.LateTime.Waves.LateManyApprox

/-! Return either branch of the spatial estimate to the same Hilbert
space. A discarded phase is estimated before screening. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000

open private lowerClock_rawColumn LowerClockCartesianL2
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private FieldChart.lintegral_norm_sq_toLp from QG.Scalar.Scattering.Shifts.FieldChart

private theorem late_cartesian_box (l n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {D : ℝ}, 0 ≤ D → ∀ g : Shell n × Shell (2+l) → ℂ,
      Measurable g → (∀ k, g k ≠ 0 → ‖Fin.append k.2 k.1‖ ≤ 1) → (∀ k, ‖g k‖ ≤ D) →
      ∃ z : LowerClockCartesianL2 l n, ⇑z =ᵐ[(volume : Measure (Shell n)).prod volume] g ∧
        ‖z‖ ≤ C*D := by
  let μ := (volume : Measure (Shell n)).prod (volume : Measure (Shell (2+l)))
  let Q (k : Shell n × Shell (2+l)) := Fin.append k.2 k.1
  let U := Metric.closedBall (0 : Shell (2+l+n)) 1
  let V := (volume : Measure (Shell (2+l+n))).real U
  have hU : MeasurableSet U := Metric.isClosed_closedBall.measurableSet
  have hQ : MeasurePreserving Q μ volume := append_swap_volume_preserving (2+l) n
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨Real.sqrt V,Real.sqrt_nonneg _,?_⟩
  intro D hD g hg hs hb
  have hsq : (∫⁻ k, ENNReal.ofReal (‖g k‖^2) ∂μ) ≤ ENNReal.ofReal ((Real.sqrt V * D)^2) := by
    calc
      _ ≤ ∫⁻ k, (Q ⁻¹' U).indicator (fun _ => ENNReal.ofReal (D^2)) k ∂μ := by
        refine lintegral_mono fun k => ?_
        by_cases hk : k ∈ Q ⁻¹' U
        · rw [indicator_of_mem hk]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb k) 2)
        have hz : g k = 0 := not_ne_iff.mp (fun hn => hk (mem_closedBall_zero_iff.mpr (hs _ hn)))
        simp only [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero,zero_le]
      _ = ENNReal.ofReal (D^2) * volume U := by
        rw [lintegral_indicator_const (hQ.measurable hU),hQ.measure_preimage hU.nullMeasurableSet]
      _ = _ := by
        rw [mul_pow,Real.sq_sqrt hV,mul_comm V,ENNReal.ofReal_mul (sq_nonneg _)]
        exact congrArg (ENNReal.ofReal (D^2) * ·)
          (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  have hm := (memLp_two_iff_ofReal_sq (μ:=μ) hg).mpr (hsq.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hm.toLp g,hm.coeFn_toLp,(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  rw [FieldChart.lintegral_norm_sq_toLp hm] at hsq
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hsq

theorem late_many_image (c : Constants) (l n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {x : Realized c} (ϑ : Cutoff) (a : Spins n) (j : Spins (2+l))
      {t E η D L B : ℝ} {N J : ℕ}, η ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → 0 ≤ L → E < B →
      E ≤ c.mass * Real.exp (-(((2+l+n : ℕ) : ℝ)^2)) → 2+l+n ≤ N → 2+l+n ≤ J →
      ∀ g : Shell n × Shell (2+l) → ℂ, Measurable g → LateManyImage c t E (D*η) D L g →
        ∃ z : LowerClockCartesianL2 l n, ⇑z =ᵐ[(volume : Measure (Shell n)).prod volume] g ∧
          LateManyApprox x J t E (C*D*η) D (C*(D+L)/η^4)
            ((Canonical.LowerClock.cut x B N).adjoint
              ((lowerClock_rawColumn ϑ l n a j).adjoint z)) := by
  obtain ⟨A,hA,hbox⟩ := late_cartesian_box l n
  obtain ⟨K,hK,htrim⟩ := late_many_trim c l n
  let C := max A K
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro x ϑ a j t E η D L B N J hη hD hL hE hcap hN hJ g hg h
  obtain ⟨hs,hsma | ⟨ρ,hρ,f,he,hsize,hlip⟩⟩ := h
  · obtain ⟨z,hz,hn⟩ := hbox (mul_nonneg hD hη.1.le) g hg (fun k hk => (hs k hk).1) hsma
    refine ⟨z,hz,LateManyApprox.small ?_ hD (by positivity [hη.1])⟩
    let T := lowerClock_rawColumn (x := x) ϑ l n a j
    have hT : ‖T.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simpa only [one_mul] using lateRawColumn_le ϑ l n a j v
    rw [lowerClock_cut_adjoint]
    refine (lowerClock_cut_contract _ _ _).trans ((T.adjoint.le_opNorm _).trans ?_)
    refine (mul_le_of_le_one_left (norm_nonneg _) hT).trans (hn.trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hD) hη.1.le
  have hnorm (k) : ‖g k‖ = ‖f k‖ := by rw [he,norm_mul,signedPhaseFactor_norm,one_mul]
  obtain ⟨z,hz,_⟩ := hbox hD g hg (fun k hk => (hs k hk).1)
    (fun k => (hnorm k).trans_le (hsize k))
  have hf (k) (hk : f k ≠ 0) := hs k (norm_ne_zero_iff.mp
    ((hnorm k).trans_ne (norm_ne_zero_iff.mpr hk)))
  have hw : LateManyApprox x J t E (K*D*η) D (K*(D+L)/η^4)
      ((Canonical.LowerClock.cut x B N).adjoint ((lowerClock_rawColumn ϑ l n a j).adjoint z)) :=
    htrim ϑ a j hη hD hL hE hcap hN hJ ρ hρ f z (hz.trans (.of_forall he)) hf hsize hlip
  have hKC : K ≤ C := le_max_right _ _
  refine ⟨z,hz,hw.mono le_rfl ?_ le_rfl ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hD) hη.1.le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKC (by positivity)) (by positivity)

end QG.Scalar.Scattering
