import QG.Scalar.Scattering.SoftLimits.Packets.SoftChartBand
import QG.Scalar.Scattering.SoftLimits.Packets.SoftChartColumn
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkedPrice
import QG.Scalar.Scattering.SoftLimits.Packets.SoftOccupation
import QG.Scalar.Scattering.SoftLimits.Packets.SoftOccupationBound
import QG.Scalar.Scattering.Shifts.SoftShiftAE
import QG.Scalar.Scattering.Shifts.SoftShiftImage

/-! Schur estimate for one divided shift, restricted only on the output.
The annulus has fixed logarithmic length at every scale. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain

private theorem softShift_scaled_square {a : ℝ} (ha : 0 < a) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) :
    (∫⁻ p, hardShiftSpinSquare (rescalePacket a u) p ∂occupationSpectralMeasure 0) =
      ∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0 := by
  have hm (i) : Measurable (fun p => rescalePacket a u p i) :=
    measurable_const.mul ((hu i).comp (measurable_const_smul _))
  simp_rw [hardShiftSpinSquare, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [lintegral_finsetSum _ (fun i _ => ((hm i).norm.pow_const 2).ennreal_ofReal),
    lintegral_finsetSum _ (fun i _ => ((hu i).norm.pow_const 2).ennreal_ofReal)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rescalePacket,inv_pow]
  exact softOccupation_pair_rescale ha (fun p => u p i)

variable {U V : Set (Shell 2)} {r R : ℝ}

set_option maxHeartbeats 1400000 in
/-- One constant works for all incoming ordered labels, positive mask widths
up to half the Planck mass, truncation energies and signed dates. -/
theorem hardShift_soft_schur (c : Constants) (hUV : Hard U V) (hr : 0 < r) (hrR : r ≤ R) :
    let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∃ C ≥ (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ {B : ℝ}, 0 < B → B ≤ c.mass / 2 →
      ∀ D t : ℝ, ∀ {u : Sector 2}, Ordered (cartesian c u) →
        let w := cartesian c (P.indicator (softShiftImage c B D a t u))
        (∀ j, MemLp (fun k => w k j) 2 volume) ∧
          normSector w ≤ C * normSector (cartesian c u) := by
  intro P
  have hP : MeasurableSet P := (softBand_data (R := R) hUV hr).1.measurableSet
  obtain ⟨K,hK,hcone,d,hd,E,hE,hband,hcut⟩ := softChartBand hUV hr hrR
  obtain ⟨C,hC,hsq⟩ := hardShift_soft_marked_sq c hE hr hrR
  refine ⟨Real.sqrt ((Fintype.card (Spins 3) : ℝ) * C.toReal), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [self_mem_nhdsWithin,hcut,hardShift_soft_chart c hK hcone hd hE
    (hr.trans_le hrR) hband] with a ha hcut' hchart B hB hsmall D t u hu w
  have ha' : 0 < a := ha
  obtain ⟨v,huv,hv,hs,hV⟩ := softShift_representative c hu
  have hM (i) : Measurable (fun p => rescalePacket a v p i) :=
    measurable_const.mul ((hv i).comp (measurable_const_smul _))
  have hS (p) : SpinScreened p (rescalePacket a v p) :=
    spinScreened_const_mul _ ((spinScreened_smul_momenta_iff (inv_ne_zero ha'.ne')).mp
      (hs (a⁻¹ • p)))
  let Y := {z : Four | a⁻¹ • z ∈ K}
  have hY : MeasurableSet Y := (measurable_const_smul _) hK.measurableSet
  obtain ⟨henergy,hset⟩ := hcut' ha'
  have htest := hsq ha' hB hsmall D t hY henergy (fun i p q hq =>
    hchart i p q (norm_pos_iff.mp ((mul_pos (pow_pos ha' 6) hr).trans_le hq.1)) hq.2) hM hS
  have hZ (j : Spins 3) :
      (∫⁻ k in P, ENNReal.ofReal (‖softShiftImage c B D a t v k j‖^2)
        ∂occupationSpectralMeasure 1) ≤
        C * ∫⁻ p, hardShiftSpinSquare v p ∂occupationSpectralMeasure 0 := by
    let f := fun k => hardShiftFreeMarked c B D t (rescalePacket a v) k j
    rw [softShiftImage_dilation c ha']
    refine (softOccupation_divided ha' P hP f).trans_le ?_
    refine (mul_le_mul_right ((lintegral_mono_set hset).trans (htest j)) _).trans_eq ?_
    rw [softShift_scaled_square ha' hv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (pow_ne_zero 2 ha'.ne'), ENNReal.ofReal_one,one_mul]
  obtain ⟨hlp,hprice⟩ := softOccupation_bound c hC.ne P hP v (softShiftImage c B D a t v)
    hv (fun j => (softShift_measurable c B D a t hv j).1) hV hZ
  have hpull : softShiftImage c B D a t u =ᵐ[volume] softShiftImage c B D a t v := by
    rw [softShiftImage_dilation c ha',softShiftImage_dilation c ha']
    exact softShift_ae c ha' hB hsmall D t huv
  have heq : w =ᵐ[volume] cartesian c (P.indicator (softShiftImage c B D a t v)) := by
    apply hardShift_cartesian_congr c
    filter_upwards [hpull] with k hk
    by_cases h : k ∈ P <;> simp [hk,h]
  have hx := hardShift_cartesian_congr c huv
  refine ⟨fun j => MemLp.ae_eq (heq.symm.mono fun k hk => congrFun hk j) (hlp j),?_⟩
  rw [normSector, Boson.sectorInner_congr heq heq,normSector,Boson.sectorInner_congr hx hx]
  exact hprice

end QG.Scalar.Scattering
