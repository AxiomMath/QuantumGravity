import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular

/-! The smooth V/r coefficient and the nonconstant scalar harmonics at all seed vertices. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (ModeIndex Harmonics Completion Seed Param QuotientPoint readScalar radialMap)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private harmonic_mean_zero from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem SeedDiamondRawInputs.seedMaster_firstFactor
    (P : SeedDiamondRawInputs e z τ b) {F : QuotientPoint → ℝ}
    (hF : ∀ m : ℕ, ContDiffOn ℝ m F (P.U ×ˢ P.S)) (h₀ : ∀ u ∈ P.U, F (u,0) = 0) :
    ∃ G : QuotientPoint → ℝ, (∀ p ∈ P.U ×ˢ P.S, ∀ m : ℕ, ContDiffAt ℝ m G p) ∧
      ∀ p ∈ P.U ×ˢ P.S, F p = p.2 * G p := by
  let Y (s : FlatFaceRayPoint) := F s.1
  let G := flatFaceRayMean 0 (flatFaceRadialD Y)
  have hS : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hY (m : ℕ) : ContDiffOn ℝ m Y (seedAxis_region P.U P.S) :=
    (hF m).comp contDiffOn_fst (fun _ hp => hp.1)
  refine ⟨fun p => G (p,0),?_,?_⟩
  · intro p hp m
    have hG : ContDiffOn ℝ m G (seedAxis_region P.U P.S) :=
      seedAxis_mean_smooth P.open_u P.open_s P.convex_s hS
        (seedAxis_radial_smooth P.open_u P.open_s (hY (m+1)))
    exact (hG.contDiffAt ((seedAxis_region_open P.open_u P.open_s).mem_nhds
      ⟨hp,mem_univ (0 : Space3)⟩)).comp p (contDiffAt_id.prodMk contDiffAt_const)
  · intro p hp
    exact seedAxis_firstFactor P.open_u P.open_s P.convex_s hS (hY 1)
      (fun u hu _ => h₀ u hu) (p,0) ⟨hp,mem_univ _⟩

/-- The apparent radial singularity of V/r is removable, with value one at each vertex. -/
theorem SeedDiamondRawInputs.seedMaster_axisSpeed
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∃ d : QuotientPoint → ℝ, (∀ u ∈ P.U, ContDiffAt ℝ 2 d (u,0) ∧ d (u,0) = 1) ∧
      ∀ p ∈ D.patch, D.V p = p.2 * d p := by
  intro D
  obtain ⟨d,hd,he⟩ := P.seedMaster_firstFactor (F := P.fields.V)
    (contDiffOn_infty.mp P.fields.smooth.2.1) (fun u hu => (P.fields.vertex u hu).2.2.2.2)
  refine ⟨d,?_,fun _ hp => he _ ⟨hp.1,hp.2.1⟩⟩
  intro u hu
  have hS : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hp : (u,0) ∈ P.U ×ˢ P.S := ⟨hu,hS⟩
  have hNear := (P.open_u.prod P.open_s).mem_nhds hp
  have hLine : ContDiff ℝ ∞ (fun r : ℝ => (u,r)) := contDiff_const.prodMk contDiff_id
  have hV := (P.fields.smooth.2.1.contDiffAt hNear).comp 0 hLine.contDiffAt
  have hk := (P.fields.smooth.1.contDiffAt hNear).comp 0 hLine.contDiffAt
  have hV' : deriv (fun r => P.fields.V (u,r)) 0 = 1 := by
    have hGerm : deriv (fun r => P.fields.V (u,r)) =ᶠ[𝓝[>] (0 : ℝ)] fun r => P.fields.k (u,r) := by
      filter_upwards [Ioo_mem_nhdsGT P.rim_pos] with r hr
      exact (P.fields.radialEinstein (u,r) ⟨hu,P.arc ⟨hr.1.le,hr.2.le⟩⟩ hr.1).deriv
    have hLimit := (hV.derivWithin (m := 1) (by simp)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact (tendsto_nhds_unique hLimit
      ((hk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hGerm.symm)).trans
        (P.fields.vertex u hu).2.2.2.1
  refine ⟨hd _ hp 2,?_⟩
  have hGerm : (fun r => P.fields.V (u,r)) =ᶠ[𝓝 (0 : ℝ)] fun r => r * d (u,r) :=
    (P.open_s.eventually_mem hS).mono fun r hr => he (u,r) ⟨hu,hr⟩
  have hd' : DifferentiableAt ℝ (fun r => d (u,r)) 0 :=
    (hd _ hp 1).differentiableAt_one.comp 0 ((differentiableAt_const u).prodMk differentiableAt_id)
  rw [hGerm.deriv_eq, ((hasDerivAt_id' (0 : ℝ)).fun_mul hd'.hasDerivAt).deriv] at hV'
  simpa only [one_mul,zero_mul,add_zero] using hV'

/-- The actual moved scalar read has a smooth extension on both sides
of the axis, including in degree zero. -/
theorem SeedDiamondRawInputs.seedMaster_scalarExtension
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {ψ : Function4} {E : FlatFaceRayPoint → ℝ}
    (hE : ∀ a ∈ P.U ×ˢ P.S, ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m E (a,n)) :
    let D := P.realize hχ hz
    (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → E (a,n) = ψ (radialMap D.q a n)) →
    ∀ (H : Harmonics) (j : ModeIndex),
      let F (q : QuotientPoint) := readScalar H j (fun n => E (q,n))
      ContDiffOn ℝ ∞ F (P.U ×ˢ P.S) ∧ EqOn (seedMasterReadScalar D H j ψ) F D.patch := by
  intro D hψ H j F
  have hF (m : ℕ) : ContDiffOn ℝ m F (P.U ×ˢ P.S) := by
    intro p hp
    exact (seedTrace_integral_smoothAt (E := fun s => E s * H.atMode j s.2) m
      (fun n => (hE p hp n.val m).mul
        ((H.smooth j.degree j.component m).contDiffAt.comp (p,n.val) contDiffAt_snd))).contDiffWithinAt
  refine ⟨contDiffOn_infty.mpr hF,?_⟩
  intro q h
  exact integral_congr_ae (.of_forall fun n =>
    congrArg (· * H.atMode j n.val) (hψ q h n.val (mem_sphere_zero_iff_norm.mp n.property)).symm)


/-- In every positive degree the normalized scalar has a smooth signed
factor after removing one power of the areal radius. -/
theorem SeedDiamondRawInputs.seedMaster_axisScalar
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {ψ : Function4} {E : FlatFaceRayPoint → ℝ}
    (hE : ∀ a ∈ P.U ×ˢ P.S, ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m E (a,n))
    (hAxis : ∀ u ∈ P.U, ∀ n : Space3, E ((u,0),n) = E ((u,0),0)) :
    let D := P.realize hχ hz
    (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → E (a,n) = ψ (radialMap D.q a n)) →
    ∀ (H : Harmonics) (j : ModeIndex), 0 < j.degree →
      ∃ f : QuotientPoint → ℝ, ContDiffOn ℝ ∞ f (P.U ×ˢ P.S) ∧
        ∀ q ∈ D.patch, seedMasterReadScalar D H j ψ q = q.2 * f q := by
  intro D hψ H j hj
  let F (q : QuotientPoint) := readScalar H j (fun n => E (q,n))
  obtain ⟨hF,hRead⟩ := P.seedMaster_scalarExtension hχ hz (ψ := ψ) hE hψ H j
  have h₀ (u : ℝ) (hu : u ∈ P.U) : F (u,0) = 0 := by
    simp only [F,readScalar,hAxis u hu,integral_const_mul,harmonic_mean_zero H j hj,mul_zero]
  obtain ⟨f,hf,hq⟩ := P.seedMaster_firstFactor (contDiffOn_infty.mp hF) h₀
  exact ⟨f,contDiffOn_infty.mpr (fun m p hp => (hf p hp m).contDiffWithinAt),
    fun q h => (hRead h).trans (hq q ⟨h.1,h.2.1⟩)⟩

end QG.Scalar.Laboratory
