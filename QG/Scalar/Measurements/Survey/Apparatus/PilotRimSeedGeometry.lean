import QG.Scalar.Measurements.Survey.Apparatus.PilotRimCommonRank
import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalSlices

/-! The original spherical charts on a local family of seed diamonds. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open QG.Scalar.Geometry (EinsteinFlow)
open NativePilotAdmission PilotGrazingSelectedRimJet
open PilotGrazingAmbient (seedLabel seedLabel_spec)
open PilotGrazingChronologicalRank (rowDet)

/-- Local existence of the actual seed diamonds suffices to mount the
spherical radial charts on the registered Einstein flow. The very same
family admits the original outgoing areal charts and a joint positive
rim germ, with both stationary rank and the incoming initial margin. -/
theorem rimSpherical_registered_seedGeometry {κ : Constants} {x : Realized κ}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ) {shape s : ℝ}
    (hShape : 0 < shape) (hRange : shape < s)
    (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2)
    (G : EinsteinFlow κ) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ),
      (∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param),
        Nonempty (QG.Canonical.Null.Diamond e b (seedLabel κ χ p))) →
      ∃ (z : Param → Label) (D : ∀ p, QG.Canonical.Null.Diamond e b (z p))
        (A : ∀ p, PilotRadialADM (D p)),
        (∀ p, ∃ P : FaceCanonicalPastArealChart (D p), P.rim = (D p).rim) ∧
        let S := fun (θ q : Param) => (A θ).lightSpeed q + (A θ).shift q
        ∃ O : Set (Param × Param), IsOpen O ∧
          ContDiffOn ℝ 2 (fun q => S q.1 q.2) O ∧
          ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param),
            let q := (p,(0,b))
            let f := fun θ => ScalarModel.Stations.faceSlopes (D θ).g b
            q ∈ O ∧ Seed κ χ p (z p) ∧ DifferentiableAt ℝ f p ∧
              (fderiv ℝ f p).ker = ⊥ ∧ DifferentiableAt ℝ (fixedSensitivity S) q ∧
              80 * p.1 * (completionMoment χ 3 * b / 6) ≤
                rowDet (fixedSensitivity S q)
                  (fixedSensitivityTime S q - S p (0,b) • fixedSensitivityRadius S q) := by
  classical
  filter_upwards [rimSpherical_registered_eventually_commonRank (e := e) hχ hShape hRange
    hSmall G hFlow hLift hSize] with b hRank
  intro hDiamonds
  obtain ⟨p₀,r,hr,_,_,hBox⟩ := exists_positive_closedBall_of_eventually hShape hDiamonds
  have hBase := hBox p₀ (Metric.mem_closedBall_self hr.le)
  let region := {p : Param | Nonempty (QG.Canonical.Null.Diamond e b (seedLabel κ χ p))}
  let arg (p : Param) := if p ∈ region then p else p₀
  have hArg (p : Param) : Nonempty (QG.Canonical.Null.Diamond e b (seedLabel κ χ (arg p))) := by
    by_cases hp : p ∈ region
    · simpa only [arg, ite_eq_left hp] using (show Nonempty
        (QG.Canonical.Null.Diamond e b (seedLabel κ χ p)) from hp)
    · simpa only [arg,ite_eq_right hp] using hBase
  let z (p : Param) := seedLabel κ χ (arg p)
  let D (p : Param) : QG.Canonical.Null.Diamond e b (z p) := Classical.choice (hArg p)
  let F (p : Param) : FacePastSphericalFields (D p) :=
    facePast_sphericalFields_of_seed (D p) hχ (seedLabel_spec κ χ (arg p))
  let A (p : Param) : PilotRadialADM (D p) := facePast_sphericalADM (F p)
  have hSeed : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param), Seed κ χ p (z p) := by
    filter_upwards [hDiamonds] with p hp
    have hp' : p ∈ region := hp
    simpa only [z,arg,ite_eq_left hp'] using seedLabel_spec κ χ p
  refine ⟨z,D,A,fun p => ?_,hRank z D A hSeed (Eventually.of_forall fun p => ⟨F p,rfl⟩)⟩
  exact facePast_canonicalArealChart_of_sphericalSeed (F p) (seedLabel_spec κ χ (arg p))

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
