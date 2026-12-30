import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketSpin
import QG.Scalar.Scattering.SoftLimits.Packets.SoftWeightedPull
import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentEntry
import QG.Scalar.Scattering.Radial.SoftRadialComponent

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Canonical.LogMass

open private softMomentEntryFrame softMomentEntryFrame_preserving softMomentEntryFrame_shell
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentEntry
open private packet_ac_volume from QG.Scalar.Scattering.AnnularFrames.CellAnnularCartesianCarrier
open private weightedPull_congr_ae from QG.Scalar.Scattering.SoftLimits.Packets.SoftWeightedPull
open private ordered_cartesian_labTimed from QG.Scalar.Scattering.Radial.FastRadialRescale
open private fastTimed_norm_labTimed from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private lintegral_sector_norm_sq_eq_diag from QG.Scalar.Scattering.Radial.OccupationRadialSector

theorem softMoment_test (c : Constants) (ϑ : Cutoff)
    {v : Sector 2} (hv : Ordered (cartesian c v)) (j : Spins 2) :
    ∃ Y : RadialProductL2 ((volume : Measure Space3).prod phaseTwo),
      ‖Y‖ ≤ normSector (cartesian c v) ∧
      ∀ᵐ z ∂(((volume : Measure Space3).prod phaseTwo).prod (volume : Measure ℝ)),
        Y z = (halfDensity 2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1 : ℂ) *
          v (boostedRestPair (momentumAt ϑ z.1.1 z.2) z.1.2) j := by
  let F := Recognition.sqRep volume (fun k => cartesian c v k j)
  let G := AnnularFrame.cartesianPacketLp c 0 F
  have hG : (G : Shell 2 → ℂ) =ᵐ[occupationPacketMeasure 0] fun q => v q j := by
    refine (AnnularFrame.ae_cartesianPacketLp (n := 0) c F).trans ?_
    have hF := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2))
      (inv_ne_zero c.quantum.ne')).ae (Recognition.sqCoe (hv.1 j))
    filter_upwards [hF.filter_mono (packet_ac_volume 0).ae_le, ae_invariant_cartesian c 0 v]
      with q hq he
    change (jac c q : ℂ) • F (c.hbar⁻¹ • q) = v q j
    have hValue : F (c.hbar⁻¹ • q) = cartesian c v (c.hbar⁻¹ • q) j := hq
    rw [hValue]
    exact congrFun he j
  let d (z : OccupationLogMassSpace 0) :=
    halfDensity 2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1
  have hd : Measurable d := by
    dsimp only [d, halfDensity, momentumAt, massAt]
    fun_prop
  have hp := measurePreserving_occupationLogMassShell ϑ 0
  let Y₀ := softWeightedPull (ν := occupationLogMassProduct 0) hd hp G
  let Y := Lp.compMeasurePreserving softMomentEntryFrame softMomentEntryFrame_preserving Y₀
  refine ⟨Y, ?_, ?_⟩
  · change ‖Lp.compMeasurePreserving softMomentEntryFrame softMomentEntryFrame_preserving Y₀‖ ≤ _
    rw [Lp.norm_compMeasurePreserving]
    change ‖softWeightedPull (ν := occupationLogMassProduct 0) hd hp
      (AnnularFrame.cartesianPacketLp c 0 F)‖ ≤ _
    rw [(softWeightedPull hd hp).norm_map, (AnnularFrame.cartesianPacketLp c 0).norm_map,
      normSector, sectorInner_diag_re]
    apply Real.le_sqrt_of_sq_le
    change ‖Recognition.sqRep volume (fun k => cartesian c v k j)‖ ^ 2 ≤ _
    rw [Recognition.sqNorm (hv.1 j), integral_finsetSum _ (fun b _ => Recognition.sqInt (hv.1 b))]
    exact Finset.single_le_sum (f := fun b : Spins 2 => ∫ k, ‖cartesian c v k b‖ ^ 2)
      (fun b _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
  · have hY₀ : (Y₀ : OccupationLogMassSpace 0 → ℂ) =ᵐ[occupationLogMassProduct 0]
        fun z => (d z : ℂ) * v (occupationLogMassShell ϑ z) j :=
      (softWeightedPull_ae hd hp G).trans (weightedPull_congr_ae hd hp hG)
    filter_upwards [Lp.coeFn_compMeasurePreserving Y₀ softMomentEntryFrame_preserving,
      softMomentEntryFrame_preserving.quasiMeasurePreserving.ae hY₀] with z h₁ h₂
    change Y z = _
    exact h₁.trans (h₂.trans (by rw [softMomentEntryFrame_shell]; rfl))

theorem softMoment_test_pv (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    {c : Constants} {v : Sector 2} (hv : Ordered (cartesian c v)) (s : ℝ) :
    let y := labTimedSector (-s) (Canonical.LogMass.transform ϑ (some w) (labTimedSector s v))
    Ordered (cartesian c y) ∧
      normSector (cartesian c y) ≤ occupationRadialBound ϑ * normSector (cartesian c v) := by
  intro y
  let u := labTimedSector s v
  let T := Canonical.LogMass.transform ϑ (some w) u
  have hu : Ordered (cartesian c u) := ordered_cartesian_labTimed c s hv
  refine ⟨?_, ?_⟩
  · simpa only [timedActiveRadialResidual, zero_smul, sub_zero] using
      (softLabResidual_ordered (n := 0) ϑ hw hv s (0 : ℂ))
  · obtain ⟨hT, hbound⟩ := occupationRadialTransform_memLp_norm c ϑ hw (n := 0) hu
    rw [lintegral_sector_norm_sq_eq_diag hT, lintegral_sector_norm_sq_eq_diag hu.1,
      ← ENNReal.ofReal_mul (sq_nonneg _)] at hbound
    have hsq := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (sq_nonneg _) (sectorInner_diag_nonneg _))).mp hbound
    have hyn : normSector (cartesian c T) ≤ occupationRadialBound ϑ *
        normSector (cartesian c u) := by
      unfold normSector
      exact (Real.sqrt_le_sqrt hsq).trans_eq (by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (occupationRadialBound_nonneg ϑ)])
    change normSector (cartesian c (labTimedSector (-s) T)) ≤ _
    rw [fastTimed_norm_labTimed]
    exact hyn.trans_eq (congrArg (occupationRadialBound ϑ * ·) (fastTimed_norm_labTimed c v s))

end QG.Scalar.Scattering
