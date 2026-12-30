import QG.Scalar.Scattering.LowerClock.LowerClockOrdinaryContraction
import QG.Scalar.Scattering.Radial.FockRadialAssembly

/-! Uniform Cartesian square bounds for raw and transformed spectator columns. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections
open private lintegral_cartesian_spectator_norm from QG.Scalar.Scattering.Radial.RadialSpectator

private theorem fullSectorLIntegral_le (m : ℕ) (v : x.H.E) :
    (∫⁻ z : Shell m, ENNReal.ofReal (∑ i, ‖x.F.wave m v z i‖^2)) ≤
      ENNReal.ofReal (‖v‖^2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal, ← sectorInner_diag_re]
  · exact ENNReal.ofReal_le_ofReal ((fock_sector_diagonal_hasSum x.F v).summable.le_tsum
      m (fun i _ => sectorInner_diag_nonneg _)
      |>.trans_eq (fock_sector_diagonal_hasSum x.F v).tsum_eq)
  · exact integrable_finsetSum _ fun i _ => ((x.F.valid m v).1 i).integrable_norm_pow (by decide)
  · exact ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem spectatorComponent_le {r n : ℕ} (F : Shell n → Sector r)
    (i : Spins r) (S : ℝ) (hS : 0 ≤ S)
    (hF : MemLp (fun z : Shell n × Shell r => cartesian c (F z.1) z.2 i) 2
      ((volume : Measure (Shell n)).prod volume))
    (hbound : (∫⁻ k : Shell n, ∫⁻ p : Shell r,
      ENNReal.ofReal (∑ j, ‖cartesian c (F k) p j‖^2)) ≤ ENNReal.ofReal (S^2)) :
    Real.sqrt (∫ z : Shell n × Shell r, ‖cartesian c (F z.1) z.2 i‖^2
      ∂(volume : Measure (Shell n)).prod volume) ≤ S := by
  apply (Real.sqrt_le_left hS).2
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg S)).1
  rw [ofReal_integral_eq_lintegral_ofReal (hF.integrable_norm_pow (by decide))
    (ae_of_all _ fun _ => sq_nonneg _)]
  calc
    _ = ∫⁻ k : Shell n, ∫⁻ p : Shell r, ENNReal.ofReal (‖cartesian c (F k) p i‖^2) :=
      lintegral_prod _ (hF.aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
    _ ≤ _ := (lintegral_mono fun k => lintegral_mono fun p => ENNReal.ofReal_le_ofReal
      (Finset.single_le_sum (f := fun j => ‖cartesian c (F k) p j‖^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))).trans hbound

theorem lowerClock_rawSpectator_sqrtIntegral_le {r n : ℕ} (v : x.H.E)
    (e : Spins n) (i : Spins r) :
    Real.sqrt (∫ z : Shell n × Shell r, ‖cartesian c (spectator x v z.1 e) z.2 i‖^2
      ∂(volume : Measure (Shell n)).prod volume) ≤ ‖v‖ := by
  have hv := (wave_append_cartesian_memLp v (Fin.append i e)).ae_eq
    ((cartesian_spectator_eq v e).mono fun z hz => (congrFun hz i).symm)
  refine spectatorComponent_le (fun k => spectator x v k e) i _ (norm_nonneg _) hv ?_
  calc
    _ ≤ ∑ b : Spins n, ∫⁻ k : Shell n, ∫⁻ p : Shell r,
        ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k b) p j‖^2) :=
      Finset.single_le_sum (f := fun b : Spins n => ∫⁻ k : Shell n, ∫⁻ p : Shell r,
        ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k b) p j‖^2))
        (fun _ _ => bot_le) (Finset.mem_univ e)
    _ = _ := lintegral_cartesian_spectator_norm r n v
    _ ≤ _ := fullSectorLIntegral_le (r+n) v

theorem lowerClock_radialSpectator_sqrtIntegral_le (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) (m n : ℕ) (v : x.H.E) (e : Spins n) (i : Spins (2+m)) :
    Real.sqrt (∫ z : Shell n × Shell (2+m),
      ‖cartesian c (transform ϑ w (spectator x v z.1 e)) z.2 i‖^2
      ∂(volume : Measure (Shell n)).prod volume) ≤ occupationRadialBound ϑ * ‖v‖ := by
  refine spectatorComponent_le (fun k => transform ϑ w (spectator x v k e)) i _
    (mul_nonneg (occupationRadialBound_nonneg ϑ) (norm_nonneg _))
    (memLp_spectator_radial_cartesian ϑ hw m n v e i) ?_
  calc
    _ ≤ ∑ b : Spins n, ∫⁻ k : Shell n, ∫⁻ p : Shell (2+m),
        ENNReal.ofReal (∑ j, ‖cartesian c (transform ϑ w (spectator x v k b)) p j‖^2) :=
      Finset.single_le_sum (f := fun b : Spins n => ∫⁻ k : Shell n, ∫⁻ p : Shell (2+m),
        ENNReal.ofReal (∑ j, ‖cartesian c (transform ϑ w (spectator x v k b)) p j‖^2))
        (fun _ _ => bot_le) (Finset.mem_univ e)
    _ ≤ ENNReal.ofReal (occupationRadialBound ϑ ^ 2) *
        ∫⁻ z : Shell (2+m+n), ENNReal.ofReal (∑ j, ‖x.F.wave (2+m+n) v z j‖^2) :=
      lintegral_spectator_radial_norm_sq_le ϑ hw m n v
    _ ≤ ENNReal.ofReal (occupationRadialBound ϑ ^ 2) * ENNReal.ofReal (‖v‖^2) :=
      by gcongr; exact fullSectorLIntegral_le (2+m+n) v
    _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]

end QG.Scalar.Scattering
