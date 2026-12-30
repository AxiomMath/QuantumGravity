import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointFamily
import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointRates
import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointHigh
import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointLow
import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointImage
import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointConformal

/-! Uniform lower-order bounds on all marked cones at both radii. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (EinsteinFlow)
open PilotGrazingAmbient PilotGrazingNewtonMargin
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {a τ b : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a}

open QG.Boson QG.Scalar.Fields

variable {B : SeedBox e hχ b τ p} {u v : QuotientPoint → ℝ} {H : Amp → FaceAffineL2 (B.D θ).B}

/-- The bound on the regular parts is common to both low modes and
all high angular orders on the entire cone. -/
structure StationRankCone.Bounds (C : StationRankCone D B θ u v H) (M : ℝ) : Prop where
  low : ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
    ∀ j : ModeIndex, j.degree < 2 → let n := (order true j : ℝ)
      |stationLowPotential C.P (D.bondi θ b) j q - n*(n+1)*(1+q.2^2*u q)/q.2^2| ≤ M
  high : ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
    ∀ l ≥ (6:ℝ), ‖stationPolarConnection C.P (D.bondi θ b) l q‖ ≤ M/l ∧
      ‖stationPolarPotential C.P (D.bondi θ b) l q -
        (l*(1+q.2^2*u q)/q.2^2) • (1:Block2)‖ ≤ M

/-- Choose the same constant before the cut, closed-ball member, Ward
density, cone realization and angular degrees. -/
theorem StationLowDomain.uniform (D : StationLowDomain e χ τ a) (ha : 0 < a) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p₀ : Param := (Real.pi*c.G*η^2,a)
      ∃ M ≥ (1:ℝ), ∀ d ∈ Icc b (2*b), ∀ B : SeedBox e hχ d τ p₀,
        B.r = r → Nonempty (StationRankBox D B) ∧
          ∀ θ ∈ closedBall p₀ B.r, ∀ {u v : QuotientPoint → ℝ}
            {H : Amp → FaceAffineL2 (B.D θ).B} (C : StationRankCone D B θ u v H),
              C.Bounds M := by
  obtain ⟨L⟩ := D.jointFamily ha
  let A (w : StationJointPoint) := 1 + w.2.2^2 * L.d₂ w
  have hA : ContDiffOn ℝ ∞ A L.Ω :=
    contDiffOn_const.add ((contDiffOn_snd.snd.pow 2).mul L.speed)
  have hAxis : A (((0,a),0),0,0) = L.k (((0,a),0),0,0) := by
    rw [L.normalized]
    simp [A]
  obtain ⟨ε,hε,N,hN,hHigh⟩ := stationJointHigh c L.opened L.origin L.metric L.radial L.clock
    hA (L.lapse.sub L.speed) (fun w hw => (L.units w hw).1) hAxis
  obtain ⟨δ,hδ,K,hK,hRates⟩ := stationJointRates D.clock D.radius
  have hΩ : IsOpen (L.Ω ∩ ball (((0,a),0),0,0) ε) := L.opened.inter isOpen_ball
  have hImage := D.jointImage ha hΩ ⟨L.origin,mem_ball_self hε⟩ hδ
  filter_upwards [D.boxes (hχ := hχ) ha,hImage,Ioo_mem_nhdsGT (half_pos hδ)] with b hb hI hd
  filter_upwards [hb,hI] with η hη hI'
  filter_upwards [hη,hI'] with r hr hT
  intro p₀
  obtain ⟨T,ht,hsub,hne,hCone⟩ := hT
  have hUnits (w) (hw : w ∈ T) : L.k w ≠ 0 ∧ L.U w ≠ 0 ∧ L.W w ≠ 0 := by
    obtain ⟨hk,hrest⟩ := L.units w (hsub hw).1
    exact ⟨hk,hrest (hne w hw)⟩
  obtain ⟨M,hM,hLow⟩ := stationJointLow c L.opened L.metric L.radial L.clock
    L.lapse L.speed L.difference L.pivot ht (hsub.trans inter_subset_left) hUnits
  have hMax : 1 ≤ max M N := hM.trans (le_max_left _ _)
  refine ⟨K * max M N,one_le_mul_of_one_le_of_one_le hK hMax,?_⟩
  intro d he B hB
  refine ⟨hr d he B hB,?_⟩
  intro θ hθ u v H C
  have hd' : d ∈ Ioo 0 δ := ⟨hd.1.trans_le he.1,he.2.trans_lt (by linarith only [hd.2])⟩
  have hθ' : θ ∈ closedBall p₀ r := hB ▸ hθ
  let y := rimStrengthToAmplitude c θ
  let w := (y,D.K (y,d))
  let Q := D.bondi θ d
  obtain ⟨hy,hpos,hJoint⟩ := hCone d he hd' θ hθ'
  have one (q : QuotientPoint) (ht : 0 ≤ q.1) (hdq : q.1+q.2 ≤ d) (hq : 0 < q.2) := by
    have hmem : (w,Q q) ∈ T := hJoint q ht hdq hq.le
    have hp : Q q ∈ (C.P.realize hχ C.hz).patch :=
      (C.chart.nullRates ht hdq hq).2.1
    have hL := C.inside q ht hdq hq.le
    have hLowPatch : Q q ∈ C.L.positive := ⟨hL.1,hL.2,hp.2.2⟩
    have hRead := L.read C.P hχ C.hz (B.label θ (B.covers hθ)) hpos.ne' C.raw
      (Q q) hp (hsub hmem).1
    obtain ⟨h₀,h₁⟩ := hLow C.P hχ C.hz C.L w (Q q) hLowPatch hmem hRead
    obtain ⟨hρ,hκ⟩ := hRates y hy d hd' q ht hdq hq.le
    refine C.chart.jointConformal hK hMax q ht hdq hq hρ hκ
      (h₀.trans (le_max_left _ _)) (h₁.trans (le_max_left _ _)) ?_
    intro l hl
    have hi := hHigh C.P hχ C.hz l hl w (Q q) hp (hsub hmem).2
    have hFactor : L.k (w,Q q) - A (w,Q q) =
        (Q q).2^2 * (L.k₂ (w,Q q) - L.d₂ (w,Q q)) := by
      rw [L.normalized]
      unfold A
      ring
    have hSpeed : ∀ᶠ t in 𝓝 (Q q), C.P.fields.k t = L.k (w,t) ∧
        radialSliceDeriv C.P.fields.φ t = L.F (w,t) ∧
        angularSliceDeriv C.P.fields.φ t = L.U (w,t) ∧ C.P.fields.V t = t.2 * A (w,t) := by
      filter_upwards [hRead] with t ht'
      obtain ⟨hk,hf,hu,_,hv,_,_⟩ := ht'
      refine ⟨hk,hf,hu,hv.trans ?_⟩
      change t.2 + t.2^3 * L.d₂ (w,t) = t.2 * (1 + t.2^2 * L.d₂ (w,t))
      ring
    obtain ⟨h₁,h₂⟩ := hi hSpeed hFactor
    exact ⟨h₁.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by linarith only [hl])),
      h₂.trans (le_max_right _ _)⟩
  exact ⟨fun q ht hdq hq => (one q ht hdq hq).1,
    fun q ht hdq hq => (one q ht hdq hq).2⟩

end QG.Scalar.Measurements.Stations
