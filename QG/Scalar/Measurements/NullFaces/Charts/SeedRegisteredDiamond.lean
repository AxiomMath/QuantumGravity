import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredRawInputs
import QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondCausal
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedGeometry

/-! Actual seed diamonds and the initial rank on their literal fields. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open PilotGrazingNewtonMargin NativePilotAdmission PilotGrazingSelectedRimJet
open PilotGrazingAmbient (seedLabel seedLabel_spec)
open PilotGrazingChronologicalRank (rowDet)
open QG.Scalar.Geometry (EinsteinFlow)
open QG.Canonical.BH.FractionSymbol

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The raw solution supplies its own causal tests, so it realizes the
original canonical diamond with the tip and marked rim already recorded. -/
def SeedDiamondRawInputs.realize {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {τ b : ℝ}
    (D : SeedDiamondRawInputs e z τ b) {χ : Test} {p : Param}
    (hχ : Completion χ) (hz : Seed c χ p z) : QG.Canonical.Null.Diamond e b z :=
  D.toDiamond (seedDiamond_causal_of_raw hχ hz isOpen_Ioo
    (fun _ ht => ⟨neg_lt_neg ht.2,by simpa only [neg_neg] using neg_lt_neg ht.1⟩)
    D.regular D.future_mem.1 D.rim_pos D.radius_pos D.tips_subset
    D.open_u D.open_s D.zero_u D.arc D.smooth D.tip D.equator
    (fun a ha h => (D.fields.orientation a ha h).1) (fun a ha => (D.ray a ha).2))

/-- At any prescribed positive regular time scale, small marked radii
and strengths admit a diamond on the original registered singleton. -/
theorem seedRegistered_eventually_diamond {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    {χ : Test} (hχ : Completion χ) (shape : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ w : Param × ℝ in 𝓝 ((0,shape),0), 0 < w.2 →
      Nonempty (QG.Canonical.Null.Diamond e w.2 (seedLabel c χ w.1)) := by
  filter_upwards [seedRegistered_eventually_rawInputs e G hFlow hLift hχ shape hτ] with w hw hb
  obtain ⟨D⟩ := hw hb
  exact ⟨D.realize hχ (seedLabel_spec c χ w.1)⟩

/-- Both initial rank estimates hold on actual diamonds. Choose the mark
first, then the neighbourhood of positive strengths at fixed shape. -/
theorem seedRegistered_eventually_rank {κ : Constants} {x : Realized κ}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ) {shape s : ℝ}
    (hShape : 0 < shape) (hRange : shape < s)
    (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2)
    (G : EinsteinFlow κ) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ),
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
  have hD := seedRegistered_eventually_diamond e G hFlow hLift hχ shape (τ := 1) zero_lt_one
  obtain ⟨ε,hε,hBox⟩ := Metric.mem_nhds_iff.mp hD
  filter_upwards [Ioo_mem_nhdsGT hε,
    rimSpherical_registered_seedGeometry hχ hShape hRange hSmall G hFlow hLift hSize] with b hb hRank
  apply hRank
  have hNear : ∀ᶠ p : Param in 𝓝 ((0,shape) : Param), p ∈ Metric.ball ((0,shape) : Param) ε :=
    Metric.ball_mem_nhds _ hε
  filter_upwards [hNear.filter_mono nhdsWithin_le_nhds] with p hp
  have hPair : (p,b) ∈ Metric.ball (((0,shape) : Param),(0 : ℝ)) ε := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hb.1]
    exact max_lt hp hb.2
  exact (hBox hPair) hb.1

end QG.Scalar.Laboratory
