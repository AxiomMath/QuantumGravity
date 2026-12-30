import QG.Scalar.Measurements.NullFaces.Flux.FaceAngularOdd
import QG.Scalar.Measurements.NullFaces.Flux.FaceAngularEven
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyAffine
import QG.Scalar.Measurements.NullFaces.Flux.SeedAllRimRead
import QG.Scalar.Measurements.NullFaces.Flux.SeedEvenEnergy
import QG.Scalar.Measurements.NullFaces.Flux.SeedVacuumEnergy

/-! Energy admission of both physical signed Green reads with one move per source. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}
  {τ B : ℝ} {χ : Test} {θ : Param}

private theorem seedRead_energy_of_even (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ (H : Harmonics) (v : Source) (Y : ModeIndex → ℝ → Duo),
      let F := seedPhysicalAffineRead D H (A-R) v Y
      (∀ j t, t ∉ Ioo 0 D.B → F j t = 0) →
      (∃ M > (0 : ℝ), ∀ j, j.type ≠ .odd → ∃ f : ℝ → ℝ, f 0 = 0 ∧
        EqOn f (fun r => F j (D.affine r)) (Ioc 0 D.rim) ∧
        ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 1 f r ∧ ‖deriv f r‖ ≤ M/((j.degree:ℝ)+1)^4) →
      energyDomain positive D.B F := by
  intro D J R A hR hA H v Y F hoff he
  obtain ⟨Me,hMe,he⟩ := he
  obtain ⟨Mo,_,ho⟩ := signedGreen_oddDerivativeBound P hχ hz hR hA H v Y
  have hk (r : ℝ) (hr : r ∈ Ioc 0 D.rim) :=
    (radial_clock_lower P hχ hz r (Ioc_subset_Icc_self hr)).1
  refine faceEnergyDomain_of_radial_decay (D := D) hk hoff (hMe.le.trans (le_max_left Me Mo)) ?_
  intro j
  have h (m : ℝ) (hm : m ≤ max Me Mo) (f : ℝ → ℝ)
      (hd : ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 1 f r ∧ ‖deriv f r‖ ≤ m/((j.degree:ℝ)+1)^4) :
      ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 1 f r ∧ ‖deriv f r‖ ≤ max Me Mo/((j.degree:ℝ)+1)^4 :=
    fun r hr => ⟨(hd r hr).1,(hd r hr).2.trans (div_le_div_of_nonneg_right hm (by positivity))⟩
  by_cases hj : j.type = .odd
  · obtain ⟨f,h₀,hf,hd⟩ := ho j hj
    exact ⟨f,h₀,hf,h Mo (le_max_right ..) f hd⟩
  · obtain ⟨f,h₀,hf,hd⟩ := he j hj
    exact ⟨f,h₀,hf,h Me (le_max_left ..) f hd⟩

/-- The signed curved read belongs to the stronger energy domain with low
orders 1 and 3. One Bondi move works for every harmonic basis. -/
theorem signedGreen_physical_energy_of_move (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → Strict D B true →
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics),
        let F := V.read H
        NullData D H true (A-R) F ∧ energyDomain true D.B F := by
  intro D hD hStrict J R A hJ hR hA V H F
  let Y := seedTraceRawEven P V.K V.E H
  have hRead := P.signedGreen_physicalAffineRead_zero_off_open_of_move hχ hz hD hStrict hJ hR hA V
  obtain ⟨hData,hOff,hSmooth⟩ := hRead H
  let v := movePoints D.g D.field (A-R) V.ξ
  obtain ⟨M,hM,hBound⟩ := seedTraceRawEven_decay P V.metricSmooth V.onCut H
  refine ⟨hData,seedRead_energy_of_even P hχ hz hR hA H v Y hOff ?_⟩
  exact P.physicalAffineRead_evenDerivativeBound hχ hz hD hStrict H (A-R) v Y M hM
    (fun j _ => (P.traceRawEven_vertex V.metricSmooth H j (E := V.E)).1)
    (fun j _ r hr m => (hSmooth j r hr m).1)
    (fun j _ _ _ hr => P.traceRawEven_agrees hχ hz v V.K V.E V.metric V.scalar H j hr)
    (fun j _ => hBound j)

/-- The signed curved read belongs to the stronger energy domain with low
orders 1 and 3. One Bondi move works for every harmonic basis. -/
theorem signedGreen_physical_energy (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → Strict D B true →
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ (ξ : Four → Four) (K : FlatFaceRayPoint → Tensor) (E : FlatFaceRayPoint → ℝ),
        let h := A-R
        let v := movePoints D.g D.field h ξ
        polarGauge D.q D.patch ξ v ∧ Bondi D v.1 ∧
        (∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n)) ∧
        (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → v.1 (radialMap D.q a n) = a.2^2 • K (a,n)) ∧
        (∀ r ∈ Icc 0 P.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m E ((0,r),n.val)) ∧
        (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → E (a,n) = v.2 (radialMap D.q a n)) ∧
        ∀ H : Harmonics,
          let Y := fun j => seedTraceRawEven P K E H j
          let F := seedPhysicalAffineRead D H h v Y
          NullData D H true h F ∧ energyDomain true D.B F := by
  intro D hD hStrict J R A hJ hR hA
  obtain ⟨V⟩ := P.signedGreen_masterMove hχ hz hR hA
  exact ⟨V.ξ,V.K,V.E,V.gauge,V.bondi,V.metricSmooth,V.metric,V.onCut,V.scalar,
    signedGreen_physical_energy_of_move P hχ hz hD hStrict hJ hR hA V⟩

/-- The vacuum profile has the undressed scalar in the two low degrees and agrees
with the original vacuum construction throughout the physical cut. -/
theorem signedGreen_vacuum_energy_of_move {a : ℝ} (P : SeedDiamondRawInputs e 0 τ b)
    (hχ : Completion χ) (hz : Seed c χ (0,a) 0) :
    let D := P.realize hχ hz
    FacePolarCertified D →
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics),
        let F := V.read H
        NullData D H false (A-R) F ∧ energyDomain false D.B F ∧
        ∀ j r, r ∈ Ioc 0 D.rim → F j (D.affine r) =
          vacuumRead D H (A-R) (movePoints D.g D.field (A-R) V.ξ) j (D.affine r) := by
  intro D hD J R A hJ hR hA V H F
  let Y := seedTraceRawEven P V.K V.E H
  have hRead := P.signedGreen_vacuum_physicalAffineRead_zero_off_open_of_move hχ hz hD hJ hR hA V
  obtain ⟨hData,hOff,hEq,hSmooth⟩ := hRead H
  let v := movePoints D.g D.field (A-R) V.ξ
  obtain ⟨M,hM,hBound⟩ := seedTraceRawEven_decay P V.metricSmooth V.onCut H
  refine ⟨hData,seedRead_energy_of_even P hχ hz hR hA H v Y hOff ?_,hEq⟩
  exact P.vacuum_physicalAffineRead_evenDerivativeBound hχ hz hD H (A-R) v Y M hM
    (fun j _ => (P.traceRawEven_vertex V.metricSmooth H j (E := V.E)).1)
    (fun j _ r hr m => (hSmooth j r hr m).1)
    (fun j _ _ _ hr => P.traceRawEven_agrees hχ hz v V.K V.E V.metric V.scalar H j hr)
    (fun j _ => hBound j)

/-- The vacuum profile has the undressed scalar in the two low degrees and agrees
with the original vacuum construction throughout the physical cut. -/
theorem signedGreen_vacuum_energy {a : ℝ} (P : SeedDiamondRawInputs e 0 τ b)
    (hχ : Completion χ) (hz : Seed c χ (0,a) 0) :
    let D := P.realize hχ hz
    FacePolarCertified D →
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ (ξ : Four → Four) (K : FlatFaceRayPoint → Tensor) (E : FlatFaceRayPoint → ℝ),
        let h := A-R
        let v := movePoints D.g D.field h ξ
        polarGauge D.q D.patch ξ v ∧ Bondi D v.1 ∧
        (∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n)) ∧
        (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → v.1 (radialMap D.q a n) = a.2^2 • K (a,n)) ∧
        (∀ r ∈ Icc 0 P.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m E ((0,r),n.val)) ∧
        (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → E (a,n) = v.2 (radialMap D.q a n)) ∧
        ∀ H : Harmonics,
          let Y := fun j => seedTraceRawEven P K E H j
          let F := seedPhysicalAffineRead D H h v Y
          NullData D H false h F ∧ energyDomain false D.B F ∧
          ∀ j r, r ∈ Ioc 0 D.rim → F j (D.affine r) = vacuumRead D H h v j (D.affine r) := by
  intro D hD J R A hJ hR hA
  obtain ⟨V⟩ := P.signedGreen_masterMove hχ hz hR hA
  exact ⟨V.ξ,V.K,V.E,V.gauge,V.bondi,V.metricSmooth,V.metric,V.onCut,V.scalar,
    signedGreen_vacuum_energy_of_move P hχ hz hD hJ hR hA V⟩

end QG.Scalar.Measurements.Stations
