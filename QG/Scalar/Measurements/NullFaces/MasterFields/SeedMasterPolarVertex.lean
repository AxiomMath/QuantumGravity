import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisMetric
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisScalar
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisMomentum
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisOrbit
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisCoefficients
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDet
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarVariables

/-! Polar integration constants from the signed Cartesian move on all leaves. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Positive degree of the scalar removes its constant term. Together
with the quadratic metric germ this fixes the order of both momenta. -/
theorem SeedDiamondRawInputs.seedMaster_readFactors
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {v : Source} {K : FlatFaceRayPoint → Tensor} {E : FlatFaceRayPoint → ℝ}
    (hK : ∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n))
    (hE : ∀ a ∈ P.U ×ˢ P.S, ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m E (a,n))
    (hAxis : ∀ u ∈ P.U, ∀ n : Space3, E ((u,0),n) = E ((u,0),0)) :
    let D := P.realize hχ hz
    (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
      v.1 (radialMap D.q a n) = a.2^2 • K (a,n)) →
    (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → E (a,n) = v.2 (radialMap D.q a n)) →
    ∀ (H : Harmonics) (j : ModeIndex), 0 < j.degree →
        let a := angular j
        let s := seedMasterReadShear D H j v.1
        let ψ := seedMasterReadScalar D H j v.2
        let U := seedMasterReadShift D H j v.1
        let ℓ := seedMasterReadLapse D H j v.1
        let w := seedMasterReadClock D H j v.1
        let Hraw := seedMasterReducedH c a s ψ
        let n := seedMasterReducedMomentum P a s ψ U ℓ w
        let R₀ := seedMasterReducedR U ℓ
        ∃ H₀ n₀ Rext : QuotientPoint → Duo,
          (∀ u ∈ P.U, ContDiffAt ℝ 1 H₀ (u,0) ∧ ContDiffAt ℝ 1 n₀ (u,0) ∧
            ContDiffAt ℝ 1 Rext (u,0)) ∧
          ∀ p ∈ D.patch, Hraw p = p.2^2 • H₀ p ∧ n p = p.2^3 • n₀ p ∧ R₀ p = Rext p := by
  intro D hMetric hScalar H j hj a s ψ U ℓ w Hraw n R₀
  obtain ⟨d,hd,hV⟩ := P.seedMaster_axisSpeed hχ hz
  obtain ⟨X,W,L,C,_,_,h₀,hq⟩ := P.seedMaster_axisMetric hχ hz (v := v.1) hK hMetric H j
  obtain ⟨f,hf,he⟩ := P.seedMaster_axisScalar hχ hz (ψ := v.2) hE hAxis hScalar H j hj
  refine P.seedMaster_axisMomentum hχ hz a d hd hV s ψ U ℓ w X f W L C ?_ ?_
  · intro u hu
    obtain ⟨hX,hW,hL,hC,_⟩ := h₀ u hu
    have hp : (u,0) ∈ P.U ×ˢ P.S := ⟨hu,P.arc ⟨le_rfl,P.rim_pos.le⟩⟩
    exact ⟨hX,(contDiffOn_infty.mp hf 2).contDiffAt ((P.open_u.prod P.open_s).mem_nhds hp),hW,hL,hC⟩
  · intro q h
    obtain ⟨hX,hW,hL,hC,_⟩ := hq q h
    exact ⟨hX,he q h,hW,hL,hC⟩

/-- The orbit and the invariant read are both quadratic at the vertex
in high degree. The same extensions remove both radial constants. -/
theorem SeedDiamondRawInputs.seedMaster_polarVertex
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {v : Source} {K : FlatFaceRayPoint → Tensor} {E : FlatFaceRayPoint → ℝ}
    (hK : ∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n))
    (hE : ∀ a ∈ P.U ×ˢ P.S, ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m E (a,n))
    (hAxis : ∀ u ∈ P.U, ∀ n : Space3, E ((u,0),n) = E ((u,0),0)) :
    let D := P.realize hχ hz
    (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
      v.1 (radialMap D.q a n) = a.2^2 • K (a,n)) →
    (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → E (a,n) = v.2 (radialMap D.q a n)) →
    ∀ (H : Harmonics) (j : ModeIndex), 2 ≤ j.degree →
        let a := angular j
        let s := seedMasterReadShear D H j v.1
        let ψ := seedMasterReadScalar D H j v.2
        let U := seedMasterReadShift D H j v.1
        let ℓ := seedMasterReadLapse D H j v.1
        let w := seedMasterReadClock D H j v.1
        let Hraw := seedMasterReducedH c a s ψ
        let n := seedMasterReducedMomentum P a s ψ U ℓ w
        let R₀ := seedMasterReducedR U ℓ
        let t := seedMasterOrbit P a n
        let T := seedMasterTransform P a Hraw n
        let F := seedMasterPolarDefect P a Hraw n R₀
        (∃ t₀ T₀ : QuotientPoint → Duo,
          (∀ u ∈ P.U, ContDiffAt ℝ 1 t₀ (u,0) ∧ ContDiffAt ℝ 1 T₀ (u,0)) ∧
          ∀ q ∈ D.patch, t q = q.2^2 • t₀ q ∧ T q = q.2^2 • T₀ q) ∧
        ∀ u ∈ P.U, Tendsto (fun r => F (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro D hMetric hScalar H j hj a s ψ U ℓ w Hraw n R₀ t T F
  have ha : 2 < a := lt_of_lt_of_le (by norm_num : (2 : ℝ) < 6) (seedMasterEven_angular_ge hj)
  obtain ⟨d,hd,hV⟩ := P.seedMaster_axisSpeed hχ hz
  obtain ⟨M₀,B₀,hMV,hM⟩ := P.seedMaster_axisMatrices hχ hz ha d hd hV
  obtain ⟨S₀,C₀,hSV,hS⟩ := P.seedMaster_axisCoefficients hχ hz a d hd hV
  obtain ⟨H₀,n₀,Rext,hFV,hF⟩ := P.seedMaster_readFactors hχ hz (v := v)
    hK hE hAxis hMetric hScalar H j (by omega)
  have hOV (u : ℝ) (hu : u ∈ P.U) : ContDiffAt ℝ 1 H₀ (u,0) ∧ ContDiffAt ℝ 1 n₀ (u,0) :=
    ⟨(hFV u hu).1,(hFV u hu).2.1⟩
  have hO (p : QuotientPoint) (hp : p ∈ D.patch) :
      Hraw p = p.2^2 • H₀ p ∧ n p = p.2^3 • n₀ p :=
    ⟨(hF p hp).1,(hF p hp).2.1⟩
  refine ⟨P.seedMaster_axisOrbitFactors hχ hz a Hraw n H₀ n₀ M₀ B₀ hMV hM hOV hO,
    P.seedMaster_polarDefect_tendsto hχ hz a Hraw n R₀ H₀ n₀ Rext
      (seedHighPolarS P a) (seedHighPolarC₁ P a) M₀ B₀ S₀ C₀ d hMV hM hOV hO ?_ ?_⟩
  · intro u hu
    exact ⟨(hd u hu).1.continuousAt,(hSV u hu).1,(hSV u hu).2,(hFV u hu).2.2.continuousAt⟩
  · intro p hp
    exact ⟨hV p hp,(hS p hp).1,(hS p hp).2,(hF p hp).2.2⟩

end QG.Scalar.Laboratory
