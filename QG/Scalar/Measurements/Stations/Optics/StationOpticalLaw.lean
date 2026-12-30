import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredRawInputs
import QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
import QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

/-! Signed radial parity and the optical pairings in the spherical ADM metric. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.BH.FractionSymbol

namespace QG.Scalar.Laboratory

open NativePilotAdmission
open private singletonPsi singletonConformal singletonLapse singletonShift singleton_margins
  singleton_metric from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private radialADMBilinear from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private norm_radial unit_radial from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

/-- Radial reflection preserves the scalar ADM coefficients and reverses the radial shift. -/
theorem FacePastSphericalFields.stationOpticalParity {D : Canonical.Null.Diamond e b z}
    (S : FacePastSphericalFields D) {t : ℝ} (ht : t ∈ D.slab) (r : ℝ) :
    singletonPsi e z (t,-r) = singletonPsi e z (t,r) ∧
      singletonLapse e z (t,-r) = singletonLapse e z (t,r) ∧
      singletonShift e z (t,-r) = -singletonShift e z (t,r) := by
  let U := LinearIsometryEquiv.neg ℝ (E := Space3)
  have hRadial : U (radialPoint r) = radialPoint (-r) := by
    simp [U,radialPoint,neg_smul]
  have hConformal := S.conformal_invariant t ht U (radialPoint r)
  have hLapse := S.lapse_invariant t ht U (radialPoint r)
  have hShift := congrArg (fun y : Space3 => y 0) (S.shift_equivariant t ht U (radialPoint r))
  rw [hRadial] at hConformal hLapse hShift
  refine ⟨?_,?_,?_⟩
  · exact congrArg (fun s : ℝ => (1+s)^((4 : ℝ)⁻¹)) hConformal
  · exact congrArg (fun s : ℝ => 1+s) hLapse
  · simpa only [singletonShift,U,LinearIsometryEquiv.coe_neg,PiLp.neg_apply] using hShift

/-- The outgoing radial direction is null and its incoming pairing has the stated normalization. -/
theorem FacePastSphericalFields.stationOpticalLaw {D : Canonical.Null.Diamond e b z}
    (S : FacePastSphericalFields D) {t r a b' : ℝ} (ht : t ∈ D.slab) (hr : 0 < r) :
    let v := seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)
    ∀ n : Space3, ‖n‖ = 1 →
      let X : Four := (a,(v (t,-r)*a) • n)
      let Y : Four := (b',(-v (t,r)*b') • n)
      let g := D.g (t,r • n)
      metricPair g X X = 0 ∧ metricPair g X Y = -2*(singletonLapse e z (t,r)^2*a*b') := by
  intro v n hn X Y g
  let ψ := singletonPsi e z (t,r)
  let α := singletonLapse e z (t,r)
  let β := singletonShift e z (t,r)
  have hψ : ψ ≠ 0 :=
    (Real.rpow_pos_of_pos (singleton_margins S (t,r) ⟨ht,mem_univ _⟩).1 _).ne'
  obtain ⟨hPsiParity,hLapseParity,hShiftParity⟩ := S.stationOpticalParity ht r
  have hPlus : v (t,-r) = α / ψ^2 - β := by
    change singletonLapse e z (t,-r) / singletonPsi e z (t,-r)^2 + singletonShift e z (t,-r) = _
    rw [hPsiParity,hLapseParity,hShiftParity]
    rfl
  have hMinus : -v (t,r) = -(α / ψ^2) - β := by
    change -(α / ψ^2 + β) = _
    ring
  have hMetric := singleton_metric S t (r • n) ht (by rwa [norm_radial hn hr])
  rw [norm_radial hn hr,unit_radial hn hr] at hMetric
  have hPair (u w : QuotientPoint) :
      metricPair g (u.1,u.2 • n) (w.1,w.2 • n) =
        -α^2*u.1*w.1 + ψ^4*((u.2+β*u.1)*(w.2+β*w.1)) := by
    change metricPair (D.g (t,r • n)) _ _ = _
    rw [hMetric]
    simpa using radialADMBilinear ψ α β r hn u w 0 0
  let u : QuotientPoint := (a,v (t,-r)*a)
  let w : QuotientPoint := (b',-v (t,r)*b')
  have hu : u.2 + β*u.1 = α / ψ^2 * a := by
    change v (t,-r)*a + β*a = _
    rw [hPlus]
    ring
  have hw : w.2 + β*w.1 = -(α / ψ^2) * b' := by
    change -v (t,r)*b' + β*b' = _
    rw [hMinus]
    ring
  change metricPair g (u.1,u.2 • n) (u.1,u.2 • n) = 0 ∧
    metricPair g (u.1,u.2 • n) (w.1,w.2 • n) = -2*(α^2*a*b')
  rw [hPair u u,hPair u w,hu,hw]
  constructor <;> field_simp [hψ] <;> ring

end QG.Scalar.Laboratory
