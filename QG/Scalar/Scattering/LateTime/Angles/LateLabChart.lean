import QG.Scalar.Scattering.LateTime.Angles.LateLabJet
import QG.Scalar.Scattering.LateTime.Angles.LateLabSupport
import QG.Scalar.Scattering.LateTime.Angles.LateLabWeight
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationChart

/-! A fixed integration space for the Cartesian row. The incident
shape may depend on the output. Its change of variables must reproduce
the exact conditional measure with the physical coarea factor. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private measurable_jac from QG.Scalar.Scattering.LowerClock.LiftIntegrability

variable {c : Constants} {ϑ : Cutoff} {w t μ E D : ℝ} {m l n : ℕ}
    {K : KernelRS (2+m) (2+l)} {U : Sector (2+m+n)}

def LateLabMeasure (p : Shell (2+m) → Shell (2+m)) (P : Four) : Prop :=
  occupationFibreMeasure m P = ENNReal.ofReal (invariantMass P ^ (2*m)) •
    Measure.map p (occupationRestMeasure m)

theorem late_lab_measure {P : Four} (hP : P ∈ futureCone)
    {R : Shell (2+m) → Shell (2+m)}
    (hR : MeasurePreserving R (occupationRestMeasure m) (occupationRestMeasure m)) :
    LateLabMeasure (fun u => shellAt (R u) (invariantMass P) P) P := by
  have he : (fun u => shellAt (R u) (invariantMass P) P) = fixedTotalShellEquiv m P hP ∘ R :=
    funext fun _ => (fixedTotalShellEquiv_apply m P hP _).symm
  rw [LateLabMeasure,he,← Measure.map_map (fixedTotalShellEquiv m P hP).measurable
    hR.measurable,hR.map_eq,occupationFibreMeasure_shellEquiv m P hP]

/-- The bound J is uniform on the moving momenta. The scalar bound G
may depend on the fixed shape, so an arbitrarily narrow band is allowed. -/
def LateLabTrack (K : KernelRS (2+m) (2+l)) (δ J G : ℝ)
    (p : Shell (2+l) → Shell (2+m)) (q : Shell (2+l)) : Prop :=
  total (p q) = total q ∧ LateMotion (fun z => (p z,z)) q J ∧
  ((∀ a, δ ≤ ‖p q a‖) → ∀ i j, LateLabJet (fun z => K (p z) z i j) q G)

def LateLabChart (K : KernelRS (2+m) (2+l)) (δ e J : ℝ) : Prop :=
  ∀ q : Shell (2+l), LateLabRegion δ e q →
    ∃ V ∈ 𝓝 q, ∃ p : Shell (2+m) → Shell (2+l) → Shell (2+m),
      (∀ z, Measurable (fun u => p u z)) ∧
      (∀ z ∈ V, LateLabRegion δ e z → LateLabMeasure (fun u => p u z) (total z)) ∧
      ∃ g : Shell (2+m) → ℝ, Integrable g (occupationRestMeasure m) ∧
        (∫ u, g u ∂occupationRestMeasure m) ≤ J ∧
        ∀ᵐ u ∂occupationRestMeasure m, 0 ≤ g u ∧
          ∀ z ∈ V, LateLabRegion δ e z → LateLabTrack K δ J (g u) (p u) z

def lateLabTerm (c : Constants) (ϑ : Cutoff) (w t : ℝ) (K : KernelRS (2+m) (2+l))
    (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) (U : Sector (2+m+n))
    (p : Shell (2+l) → Shell (2+m)) (z : Shell n × Shell (2+l)) : ℂ :=
  let q := c.hbar • z.2
  lateLabWeight c ϑ w t m l (p q,q) * K (p q) q i j *
    lateSlotInput U a i (z.1,c.hbar⁻¹ • p q)

theorem measurable_lateLabTerm (ϑ : Cutoff) (w t : ℝ) (a : Spins n)
    (i : Spins (2+m)) (j : Spins (2+l)) (hU : LateWaveJet c U E μ D)
    (hK : Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j))
    {p : Shell (2+m) → Shell (2+l) → Shell (2+m)}
    (hp : ∀ q, Measurable (fun u => p u q)) (z : Shell n × Shell (2+l)) :
    Measurable (fun u => lateLabTerm c ϑ w t K a i j U (p u) z) := by
  let q := c.hbar • z.2
  have hw : Measurable (fun u => lateLabWeight c ϑ w t m l (p u q,q)) := by
    unfold lateLabWeight
    dsimp only
    exact (measurable_const.mul (Complex.measurable_ofReal.comp ((measurable_jac c _).comp (hp q)))).div_const _
  have hk := hK.comp ((hp q).prodMk (measurable_const (a := q)))
  exact (hw.mul hk).mul ((hU.measurable_input a i).comp
    (measurable_const.prodMk ((hp q).const_smul c.hbar⁻¹)))

theorem late_lab_integral (ϑ : Cutoff) (w t : ℝ) (a : Spins n)
    (i : Spins (2+m)) (j : Spins (2+l)) (hU : LateWaveJet c U E μ D)
    (hK : Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j))
    {p : Shell (2+m) → Shell (2+l) → Shell (2+m)} {z : Shell n × Shell (2+l)}
    (hp : Measurable (fun u => p u (c.hbar • z.2)))
    (hm : LateLabMeasure (fun u => p u (c.hbar • z.2)) (total (c.hbar • z.2))) :
    lateConservingRow c ϑ w t K a i j U z =
      ∫ u, lateLabTerm c ϑ w t K a i j U (p u) z ∂occupationRestMeasure m := by
  let q := c.hbar • z.2
  let M := invariantMass (total q)
  let F (v : Shell (2+m)) := K v q i j * ((jac c v : ℂ) *
    lateSlotInput U a i (z.1,c.hbar⁻¹ • v))
  have hF : Measurable F :=
    (hK.comp (measurable_id'.prodMk measurable_const)).mul
      ((Complex.measurable_ofReal.comp (measurable_jac c (2+m))).mul ((hU.measurable_input a i).comp
        (measurable_const.prodMk (measurable_id'.const_smul c.hbar⁻¹))))
  change (-1/2 : ℂ) * (lateOutputSymbol c ϑ w t (total q) *
    ((∫ v, F v ∂occupationFibreMeasure m (total q)) / (jac c q : ℂ))) = _
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  change occupationFibreMeasure m (total q) = _ at hm
  rw [hm,integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg hM _),
    integral_map hp.aemeasurable hF.aestronglyMeasurable,Complex.real_smul,
    ← integral_const_mul,← integral_div,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [lateLabTerm,lateLabWeight,lateOutputSymbol,q,F]
  ring

end QG.Scalar.Scattering
