import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredLowMargins
import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredPolarChronology

/-! A single strictness constant and both chronological ranks on one
registered positive prior. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry (EinsteinFlow)
open PilotGrazingAmbient (seedLabel seedLabel_spec)
open NativePilotAdmission PilotGrazingNewtonMargin PilotGrazingSelectedRimJet
open PilotGrazingChronologicalRank
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem strict_of_polar_bounds {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}
    {m : ℝ} (hm : 0 < m) (hHigh : FacePolarCertified D) (hLow : FaceLowPolarBound D m) :
    QG.Canonical.Null.Strict D (max 4 m⁻¹) true := by
  let B := max 4 m⁻¹
  have hB : 4 ≤ B := le_max_left ..
  have hB' : 0 < B := (by norm_num : (0 : ℝ) < 4).trans_le hB
  have hInv : B⁻¹ ≤ m := by
    simpa only [inv_inv] using (inv_le_inv₀ hB' (inv_pos.mpr hm)).mpr (le_max_right 4 m⁻¹)
  refine ⟨(by norm_num : (1 : ℝ) ≤ 4).trans hB,?_⟩
  intro r hr
  obtain ⟨hR,hU,hW⟩ := hLow r (Ioc_subset_Icc_self hr)
  refine ⟨fun _ => ⟨hInv.trans hU,hInv.trans hR,?_⟩,?_⟩
  · have hr5 : 0 < r^5 := pow_pos hr.1 _
    rw [abs_div,abs_of_pos hr5]
    exact hInv.trans ((le_div_iff₀ hr5).2 hW)
  · intro j hj
    obtain ⟨hLower,hUpper⟩ := hHigh.det hr j hj
    let A := polarA c (angular j)
    have hA : 0 ≤ A^4*r^2 := mul_nonneg (by positivity) (sq_nonneg _)
    exact ⟨(div_le_div_of_nonneg_left hA (by norm_num) hB).trans hLower,
      hUpper.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hB hA)⟩

/-- On the original chronological family and the same compact positive
prior, the canonical low and high determinant tests hold with one
constant, uniformly through each physical marked rim. -/
theorem seedRegistered_eventually_strictChronological {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ) {shape s : ℝ}
    (hShape : 0 < shape) (hRange : shape < s)
    (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) {τ : ℝ}
    (hτ : 0 < τ) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ),
      ∃ center : Param, ∃ r : ℝ, 0 < r ∧ r < center.1 ∧ r < center.2 ∧
        ∃ T > 0, ∃ B₀ > (0 : ℝ), ∃ (z : Param → Label) (D : ∀ θ, QG.Canonical.Null.Diamond e b (z θ))
          (A : ∀ θ, PilotRadialADM (D θ)) (F : ∀ θ, PilotBondiFace (A θ)),
          let K := closedBall center r
          (∀ θ, (F θ).time = T ∧ (D θ).slab = Ioo (-τ) τ) ∧
          (∀ θ ∈ K, B₀ ≤ (D θ).B) ∧
          (∀ θ ∈ K, Seed c χ θ (z θ) ∧
            let f := fun y => ScalarModel.Stations.faceSlopes (D y).g b
            DifferentiableAt ℝ f θ ∧ (fderiv ℝ f θ).ker = ⊥) ∧
          (∃ B ≥ (4 : ℝ), ∀ θ ∈ K, QG.Canonical.Null.Strict (D θ) B true) ∧
          (∀ θ ∈ K, ∃ P : FaceCanonicalPastArealChart (D θ), P.rim = (D θ).rim) ∧
          ContDiffOn ℝ ∞ (fun y : Param × ℝ => (F y.1).radius y.2) (K ×ˢ ball 0 T) ∧
          let v := fun (θ : Param) t r => (A θ).lightSpeed (t,r)
          let V := fun (θ : Param) t r => (A θ).shift (t,r)
          let d := incomingSensitivity v V (fun θ => (F θ).radius)
          let d' := incomingSensitivityTime (fun θ q => v θ q.1 q.2 + V θ q.1 q.2)
            (fun θ => (F θ).radius)
          let γ := 40 * (center.1 - r) * (completionMoment χ 3 * b / 6)
          ∃ t₀ > 0, t₀ ≤ T ∧ 0 < γ ∧ ∀ θ ∈ K,
            (∀ t ∈ Icc 0 t₀, HasDerivAt (d θ) (d' θ t) t) ∧
            ContinuousOn (d' θ) (Icc 0 t₀) ∧
            (∀ s ∈ Icc 0 t₀, ∀ t ∈ Icc 0 t₀, γ ≤ rowDet (d θ s) (d' θ t)) ∧
            ∀ s ∈ Icc 0 t₀, ∀ t ∈ Icc s t₀, γ * (t-s) ≤ rowDet (d θ s) (d θ t) := by
  obtain ⟨d,hd,hRaw⟩ := seedRegistered_rawPolarLow e G hFlow hLift hχ hShape hτ
  have h := seedRegistered_eventually_certifiedChronological_of_raw hχ hShape hRange hSmall
    G hFlow hLift hSize _ hRaw
  filter_upwards [h] with b hb
  obtain ⟨center,r,hr,hr₁,hr₂,T,hT,B₀,hB₀,z,D,A,F,hSlab,hAffine,hRank,hPolar,hPast,hReg,hChron⟩ := hb
  let η₀ := Real.sqrt ((center.1-r) / (Real.pi*c.G))
  have hη₀ : 0 < η₀ :=
    Real.sqrt_pos.2 (div_pos (sub_pos.mpr hr₁) (mul_pos Real.pi_pos c.gravity))
  let m := min (η₀ * d) (η₀^2 * d)
  have hm : 0 < m := lt_min (mul_pos hη₀ hd) (mul_pos (sq_pos_of_pos hη₀) hd)
  refine ⟨center,r,hr,hr₁,hr₂,T,hT,B₀,hB₀,z,D,A,F,hSlab,hAffine,hRank,
    ⟨max 4 m⁻¹,le_max_left ..,?_⟩,hPast,hReg,hChron⟩
  intro θ hθ
  have hNorm := Metric.mem_closedBall.mp hθ
  rw [Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le] at hNorm
  have hStrength : center.1 - r ≤ θ.1 := by linarith only [hNorm.1.1]
  have hθPos : 0 < θ.1 := (sub_pos.mpr hr₁).trans_le hStrength
  let η := (rimStrengthToAmplitude c θ).1
  have hη : η₀ ≤ η :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hStrength (mul_pos Real.pi_pos c.gravity).le)
  have hη' : 0 < η := hη₀.trans_le hη
  have hM : m ≤ min (|η| * d) (η^2 * d) := by
    rw [abs_of_pos hη']
    exact le_min ((min_le_left ..).trans (mul_le_mul_of_nonneg_right hη hd.le))
      ((min_le_right ..).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hη₀.le hη 2) hd.le))
  obtain ⟨hHigh,hLow⟩ := hPolar θ hθ
  apply strict_of_polar_bounds hm hHigh
  intro s hs
  obtain ⟨hR,hU,hW⟩ := hLow hθPos s hs
  exact ⟨hM.trans hR,hM.trans hU,(mul_le_mul_of_nonneg_right hM (pow_nonneg hs.1 _)).trans hW⟩

end QG.Scalar.Laboratory
