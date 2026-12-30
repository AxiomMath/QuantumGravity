import QG.Scalar.Fields.Newton.Spin.NewtonSpinComponents
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledProfileBounds

/-! `sp:I:qu:anchors`. Factor the two exterior columns from the measured five remaining
slots. The physical annuli are half open. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private einsteinOutsideWeight_measurable einsteinOutsideWeight_bound
  einsteinInteriorCoefficient_bound stageLegSet_finite
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledProfileBounds
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {j : ℕ} (B : Assignment j) {ℓ : ℝ} (e : {e // e ∈ terms c B})

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

def orbitExterior (c : Constants) (a : Index j) (f : Amp) (s : Component) (k : Space3) : ℂ :=
  (einsteinOutsideWeight c a k : ℂ) * f k s

theorem orbit_exterior_mem (a : Index j) {f : Amp} (hf : Amplitude f) (s : Component) :
    MemLp (orbitExterior c a f s) 2 volume ∧ Integrable (orbitExterior c a f s) := by
  have h : MemLp (orbitExterior c a f s) 2 volume := by
    refine ((hf.1 s).norm.const_mul (Real.sqrt (c.hbar * width j))).mono'
      ((einsteinOutsideWeight_measurable c a).aestronglyMeasurable.mul (hf.1 s).aestronglyMeasurable)
      (.of_forall fun k => ?_)
    rw [orbitExterior,norm_mul]
    exact mul_le_mul_of_nonneg_right (einsteinOutsideWeight_bound c a k) (norm_nonneg _)
  have hFin : (volume : Measure Space3) (annulus a) < ⊤ := by
    refine (measure_mono (t := Metric.closedBall 0 (width j)) ?_).trans_lt
      (isCompact_closedBall (0 : Space3) (width j)).measure_lt_top
    exact fun k hk => mem_closedBall_zero_iff.mpr ((annulus_subset_unitBand a hk).2.le)
  let : IsFiniteMeasure ((volume : Measure Space3).restrict (annulus a)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  refine ⟨h,((integrable_indicator_iff (annulus_measurable a)).2
    ((h.restrict (annulus a)).integrable (by norm_num))).congr ?_⟩
  exact .of_forall fun k => by by_cases hk : k ∈ annulus a <;>
    simp [orbitExterior,einsteinOutsideWeight,hk]

def orbitInteriorInput {m : ℕ} (j : ℕ) (f : Amp) (a : Spins m) (x : Shell m) : ℂ :=
  (trialLegSet (unitBand j) m).indicator (fun u => ∏ t, f (u t) (a t)) x

theorem orbit_interior_input {m : ℕ} (j : ℕ) {f : Amp} (hf : Amplitude f) (a : Spins m) :
    Integrable (orbitInteriorInput j f a) := by
  let : IsFiniteMeasure ((volume : Measure (Shell m)).restrict (trialLegSet (unitBand j) m)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact stageLegSet_finite m⟩
  exact (integrable_indicator_iff (trialLegSet_measurable (unitBand_measurable j) m)).2
    (((product_mem (fun _ => hf) a).restrict _).integrable (by norm_num))

def orbitInterior (ℓ : ℝ) (f : Amp) (a : Spins (o+2)) (b : Spins (i+2))
    (x : Shell (o+1) × Shell (i+1)) : ℂ :=
  conj (orbitInteriorInput j f (Fin.tail a) x.1) *
    orbitInteriorInput j f (Fin.tail b) x.2 *
    einsteinInteriorCoefficient (c := c) B (L := ℓ) e a b x.1 x.2

theorem orbit_interior_integrable (hℓ : 0 < ℓ) {f : Amp} (hf : Amplitude f)
    (a : Spins (o+2)) (b : Spins (i+2)) :
    Integrable (orbitInterior B e ℓ f a b) := by
  obtain ⟨C,hM,hB,_⟩ := einsteinInteriorCoefficient_bound B e hℓ a b
  have h := orbit_interior_input j hf (Fin.tail a)
  have g := orbit_interior_input j hf (Fin.tail b)
  refine ((h.norm.mul_prod g.norm).mul_const C).mono'
    ((h.aestronglyMeasurable.comp_fst.star.mul g.aestronglyMeasurable.comp_snd).mul
      hM.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [orbitInterior,norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (hB x.1 x.2) (by positivity)

theorem orbit_calibration_exterior (hℓ : 0 < ℓ) (f : Amp)
    (a : Spins (o+2)) (b : Spins (i+2))
    (u : Shell (o+1)) (v : Shell (i+1)) (k l : Space3) :
    conj (∏ s, f ((Fin.cons k u : Shell (o+2)) s) (a s)) *
        (einsteinKernel c B hℓ e).K a b (Fin.cons k u, Fin.cons l v) *
        (∏ t, f ((Fin.cons l v : Shell (i+2)) t) (b t)) =
      conj (orbitExterior c B.1 f (a 0) k) * orbitExterior c B.1 f (b 0) l *
        orbitInterior B e ℓ f a b (u,v) := by
  let P := einsteinKernel c B hℓ e
  by_cases h : u ∈ trialLegSet (unitBand j) (o+1) ∧ v ∈ trialLegSet (unitBand j) (i+1)
  · rw [einsteinKernel_outsideFactor B e hℓ a b u v k l,
      Fin.prod_univ_succ, Fin.prod_univ_succ (fun t => f ((Fin.cons l v : Shell (i+2)) t) (b t))]
    simp only [orbitExterior,orbitInterior,orbitInteriorInput,indicator_of_mem h.1,
      indicator_of_mem h.2,Fin.cons_zero,Fin.cons_succ,Fin.tail,map_mul,Complex.conj_ofReal]
    ring
  have hz : P.K a b (Fin.cons k u,Fin.cons l v) = 0 := by
    by_contra hn
    exact h ⟨fun t => (P.support a b hn).1 t.succ, fun t => (P.support a b hn).2 t.succ⟩
  rw [show (einsteinKernel c B hℓ e).K a b (Fin.cons k u,Fin.cons l v) = 0 from hz]
  rcases not_and_or.mp h with hu|hv
  · simp [orbitInterior,orbitInteriorInput,hu]
  · simp [orbitInterior,orbitInteriorInput,hv]

end QG.Scalar.Dynamics.Einstein
