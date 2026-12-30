import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphChoice
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterModeBounds
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWave
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrentScalar

/-! The graph energy comparison for one scalar current and for the signed odd waves. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param} {U I : Set ℝ}

/-- The finite-family comparison specialized to one mode on the chosen graph. -/
theorem seedMaster_graphSingle (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (G : SeedMasterGraph P U I)
    (j : ModeIndex) (Y : QuotientPoint → ℝ) {positive : Bool} {F : Profile}
    (hF : energyDomain positive (P.realize hχ hz).B F)
    (hRead : ∀ r ∈ Ioc 0 (P.realize hχ hz).rim, F j ((P.realize hχ hz).affine r) = Y (0,r))
    (hY : ∀ p ∈ U ×ˢ I, 0 < p.2 → ContDiffAt ℝ 2 Y p)
    (hVertex : ∃ Y₀ : QuotientPoint → ℝ, (∀ u ∈ U, ContDiffAt ℝ 1 Y₀ (u,0)) ∧
      ∀ p ∈ U ×ˢ I, 0 < p.2 → Y p = p.2*Y₀ p)
    (hResidual : ∀ p ∈ seedMasterGraphTriangle G.s P.rim, 0 < p.2 →
      (seedMasterResidual G.d P.fields.k (seedMasterAngular positive j) Y p)^2 ≤
        32*G.M^2*((Y p)^2+(radialSliceDeriv Y p)^2)) :
    let D := P.realize hχ hz
    let K := 32*G.M^2
    let a := seedMasterAngular positive j
    let cut := seedMasterModeEnergy positive D.B F j
    let graph := seedMasterGraphMode G.s P.rim a Y
    IntervalIntegrable (seedMasterGraphDensity G.s P.rim a Y) volume 0 P.rim ∧
      0 ≤ graph ∧ seedMasterGraphLower K G.s P.rim * cut ≤ graph ∧
      graph ≤ seedMasterGraphUpper K G.s P.rim D.B * cut := by
  intro D K a cut graph
  have hSingle : ∀ p ∈ seedMasterGraphTriangle G.s P.rim, 0 < p.2 →
      ∑ _ : Unit, (seedMasterResidual G.d P.fields.k a Y p)^2 ≤
        K * ∑ _ : Unit, ((Y p)^2+(radialSliceDeriv Y p)^2) := by
    intro p hp hr
    simpa only [Fintype.sum_unique] using hResidual p hp hr
  simpa only [Fintype.sum_unique, forall_const] using
    seedMaster_modeBounds P hχ hz G.d G.smooth G.speed G.open_u G.open_i G.sub
      G.one_le G.slope G.small G.inside (fun p hp _ => G.base p hp)
      (ι := Unit) (fun _ => j) (fun _ => Y) hF (fun _ => hRead) (fun _ => hY) (fun _ => hVertex) hSingle

/-- The odd solution on the background triangle, including its regular axis factor. -/
theorem seedMaster_graphOddFields (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (G : SeedMasterGraph P U I) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (positive : Bool) (H : Harmonics)
        (j : ModeIndex), j.type = .odd →
        let Y := V.wave positive H j
        let K := 32*G.M^2
        let a := seedMasterAngular positive j
        (∀ r ∈ Ioc 0 D.rim, V.read H j (D.affine r) = Y (0,r)) ∧
        (∀ p ∈ U ×ˢ I, 0 < p.2 → ContDiffAt ℝ 2 Y p) ∧
        (∃ Y₀ : QuotientPoint → ℝ, (∀ u ∈ U, ContDiffAt ℝ 1 Y₀ (u,0)) ∧
          ∀ p ∈ U ×ˢ I, 0 < p.2 → Y p = p.2*Y₀ p) ∧
        ∀ p ∈ seedMasterGraphTriangle G.s P.rim, 0 < p.2 →
          (seedMasterResidual G.d P.fields.k a Y p)^2 ≤ K*((Y p)^2+(radialSliceDeriv Y p)^2) := by
  intro D J R A hR hA V positive H j hj Y K a
  let v := movePoints D.g D.field (A-R) V.ξ
  let T := seedMasterOddField D H j v.1
  have hYT : Y = T := by simp [Y, T, v, D, SeedMasterMove.wave, hj]
  have hjHigh : 2 ≤ j.degree := j.high (by simp [hj])
  have ha : a = angular j := by
    have h₀ : j.degree ≠ 0 := by omega
    have h₁ : j.degree ≠ 1 := by omega
    simp [a, seedMasterAngular, order, angular, h₀, h₁]
  have hPatch (p : QuotientPoint) (hp : p ∈ U ×ˢ I) (hr : 0 < p.2) : p ∈ D.patch :=
    ⟨(G.sub hp).1,(G.sub hp).2,hr⟩
  have hOpen : IsOpen D.patch := P.open_u.prod (P.open_s.inter isOpen_Ioi)
  obtain ⟨hC,hW,⟨F₀,hF₀,hFactor⟩,hRead⟩ := P.signedGreen_seedMasterOddTrace hχ hz hR hA V H j hj
  rw [hYT]
  refine ⟨hRead,fun p hp hr => hC.contDiffAt (hOpen.mem_nhds (hPatch p hp hr)),?_,?_⟩
  · refine ⟨fun q => q.2^2*F₀ q,?_,?_⟩
    · intro u hu
      have hOrigin : (0,0) ∈ seedMasterGraphTriangle G.s P.rim :=
        ⟨⟨le_rfl,P.rim_pos.le⟩,le_rfl,by simpa only [sub_zero] using mul_nonneg G.slope.le P.rim_pos.le⟩
      have hU : u ∈ P.U := (G.sub (show (u,0) ∈ U ×ˢ I from ⟨hu,(G.inside hOrigin).2⟩)).1
      exact (contDiffAt_snd.pow 2).mul (hF₀ u hU)
    · intro p hp hr
      have hT : T p = p.2^3*F₀ p := hFactor p (hPatch p hp hr)
      change T p = p.2 * (p.2^2 * F₀ p)
      rw [hT]
      ring
  · intro p hp hr
    rw [ha]
    exact seedMasterCurrentScalar_odd_residual P (angular j) G.d T (G.germ hp hr)
      (hW p (hPatch p (G.inside hp) hr)) G.M (G.odd p hp hr)

/-- The signed odd master has the single-mode comparison on either member,
with the same constants and its literal marked read. -/
theorem seedMaster_graphOdd (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (G : SeedMasterGraph P U I) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (positive : Bool) (H : Harmonics),
        energyDomain positive D.B (V.read H) → ∀ (j : ModeIndex), j.type = .odd →
        let Y := V.wave positive H j
        let K := 32*G.M^2
        let a := seedMasterAngular positive j
        let cut := seedMasterModeEnergy positive D.B (V.read H) j
        let graph := seedMasterGraphMode G.s P.rim a Y
        IntervalIntegrable (seedMasterGraphDensity G.s P.rim a Y) volume 0 P.rim ∧
          0 ≤ graph ∧ seedMasterGraphLower K G.s P.rim * cut ≤ graph ∧
          graph ≤ seedMasterGraphUpper K G.s P.rim D.B * cut := by
  intro D J R A hR hA V positive H hF j hj Y K a cut graph
  obtain ⟨hRead,hY,hVertex,hResidual⟩ := seedMaster_graphOddFields P hχ hz G hR hA V positive H j hj
  exact seedMaster_graphSingle P hχ hz G j Y hF hRead hY hVertex hResidual

end QG.Scalar.Measurements.Stations
