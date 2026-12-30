import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWave
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisScalar
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrentScalar

/-! The low vacuum masters on a common signed strip. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {τ b a : ℝ} {χ : Test}

/-- On a signed strip fixed before the sources, the literal low vacuum
master has its marked read, a regular vertex factor and the scalar residual bound. -/
theorem SeedDiamondRawInputs.seedMaster_waveVacuum
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,a) 0) :
    let D := P.realize hχ hz
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ U ⊆ P.U ∧
      ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
        Green c D.g D.field D.slab J A false →
        ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex), j.degree < 2 →
          let Y := V.wave false H j
          (∀ r ∈ Ioc 0 D.rim, V.read H j (D.affine r) = Y (0,r)) ∧
          (∃ Y₀ : QuotientPoint → ℝ, (∀ u ∈ U, ContDiffAt ℝ 1 Y₀ (u,0)) ∧
            ∀ p ∈ U ×ˢ (P.S ∩ Ioi 0), Y p = p.2 * Y₀ p) ∧
          ∀ p ∈ U ×ˢ (P.S ∩ Ioi 0), ContDiffAt ℝ 2 Y p ∧
            ∀ (d : QuotientPoint → ℝ), d =ᶠ[𝓝 p] monopoleD P → ∀ M : ℝ,
              (seedMasterResidual d P.fields.k (angular j) Y p)^2 ≤
                32*M^2*((Y p)^2+(radialSliceDeriv Y p)^2) := by
  intro D
  obtain ⟨δ,hδ,hUδ,hVac,_⟩ := P.vacuum_incoming
  obtain ⟨ε,hε,_,hWave⟩ := P.signedGreen_seedMasterVacuumScalar hχ hz
  let U := Ioo (-δ) δ ∩ Ioo (-ε) ε
  have hOpen : IsOpen U := isOpen_Ioo.inter isOpen_Ioo
  have hU : U ⊆ P.U := fun _ hu => hUδ hu.1
  have hΩ : IsOpen (U ×ˢ (P.S ∩ Ioi (0 : ℝ))) :=
    hOpen.prod (P.open_s.inter isOpen_Ioi)
  have hBackground (p : QuotientPoint) (hp : p ∈ U ×ˢ (P.S ∩ Ioi 0)) :
      P.fields.k p = 1 ∧ P.fields.V p = p.2 := by
    have h := hVac p.1 hp.1.1 p.2 hp.2.1 hp.2.2.le
    exact ⟨h.2.1,h.2.2.1⟩
  refine ⟨U,hOpen,⟨⟨neg_lt_zero.mpr hδ,hδ⟩,⟨neg_lt_zero.mpr hε,hε⟩⟩,hU,?_⟩
  intro J R A hR hA V H j hj Y
  let v := movePoints D.g D.field (A-R) V.ξ
  let ψ := seedMasterReadScalar D H j v.2
  let T (p : QuotientPoint) := p.2 * ψ p
  have ho : j.type ≠ .odd :=
    fun h => (Nat.not_le_of_lt hj) (j.high (by rw [h]; decide))
  have hY : Y = fun p => T p / Real.sqrt c.hbar := by
    simp only [Y,SeedMasterMove.wave,ho,ite_false,hj,and_true,ite_true,T,ψ,v,D]
  rw [hY]
  obtain ⟨hFree,hRead⟩ := hWave hR hA V H j
  refine ⟨hRead hj,?_,?_⟩
  · let F (p : QuotientPoint) := readScalar H j (fun n => V.E (p,n))
    have hExt : ContDiffOn ℝ ∞ F (P.U ×ˢ P.S) ∧ EqOn ψ F D.patch :=
      P.seedMaster_scalarExtension hχ hz V.scalarSmooth V.scalar H j
    have hS : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
    refine ⟨fun p => F p / Real.sqrt c.hbar,?_,?_⟩
    · intro u hu
      have hNear := (P.open_u.prod P.open_s).mem_nhds
        (show (u,0) ∈ P.U ×ˢ P.S from ⟨hU hu,hS⟩)
      exact ((contDiffOn_infty.mp hExt.1 1).contDiffAt hNear).div_const _
    · intro p hp
      have hPatch : p ∈ D.patch := ⟨hU hp.1,hp.2.1,hp.2.2⟩
      change p.2 * ψ p / Real.sqrt c.hbar = p.2 * (F p / Real.sqrt c.hbar)
      rw [hExt.2 hPatch,mul_div_assoc]
  · intro p hp
    obtain ⟨hT,hEq⟩ := hFree p ⟨hp.1.2,hp.2⟩
    refine ⟨hT.div_const _,?_⟩
    intro d hd M
    have hD : monopoleD P =ᶠ[𝓝 p] fun _ => 1 :=
      (hΩ.eventually_mem hp).mono fun q hq => by
        change P.fields.V q / q.2 = 1
        rw [(hBackground q hq).2,div_self hq.2.2.ne']
    exact (seedMasterCurrentScalar_vacuum_residual P (angular j) d T
      (hd.trans hD) (hBackground p hp).1 hT hEq M).2

end QG.Scalar.Laboratory
