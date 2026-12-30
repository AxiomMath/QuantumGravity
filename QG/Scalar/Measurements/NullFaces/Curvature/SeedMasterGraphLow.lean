import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphSingle
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowPotentials
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWaveLow
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWaveVacuum

/-! A common interval of admissible slopes with the physical low-mode estimates. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open QG.Canonical.Null QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}
  {positive : Bool} {P : SeedDiamondRawInputs e z τ b} {U I : Set ℝ}

theorem seedMasterGraphTriangle_mono {s t R : ℝ} (h : t ≤ s) :
    seedMasterGraphTriangle t R ⊆ seedMasterGraphTriangle s R :=
  fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.trans (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hp.1.2))⟩

/-- Decreasing the slope preserves the same signed chart and bounds. -/
def SeedMasterGraph.restrict (G : SeedMasterGraph P U I) {s : ℝ} (hs : s ∈ Ioc 0 G.s) :
    SeedMasterGraph P U I :=
  let h := seedMasterGraphTriangle_mono (R := P.rim) hs.2
  { G with
    s := s
    slope := hs.1
    small := (mul_le_mul_of_nonneg_right hs.2 (by positivity : 0 ≤ 32*G.M^2)).trans G.small
    inside := h.trans G.inside
    base := fun p hp => G.base p (h hp)
    odd := fun p hp => G.odd p (h hp)
    even := fun a ha p hp => G.even a ha p (h hp) }

/-- The background selects one graph before either Green sign, the source,
the harmonics and the angular cutoff. The same choice deals with both
scalar low modes at their actual canonical orders. -/
theorem SeedDiamondRawInputs.seedMaster_lowGraph
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B positive → (positive = false → z = 0 ∧ θ.1 = 0) →
    ∃ (U I : Set ℝ) (G : SeedMasterGraph P U I),
      ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
        Green c D.g D.field D.slab J A false →
        ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex), j.degree < 2 →
          let Y := V.wave positive H j
          (∀ r ∈ Ioc 0 D.rim, V.read H j (D.affine r) = Y (0,r)) ∧
          (∀ p ∈ U ×ˢ I, 0 < p.2 → ContDiffAt ℝ 2 Y p) ∧
          (∃ Y₀ : QuotientPoint → ℝ, (∀ u ∈ U, ContDiffAt ℝ 1 Y₀ (u,0)) ∧
            ∀ p ∈ U ×ˢ I, 0 < p.2 → Y p = p.2 * Y₀ p) ∧
          ∀ p ∈ seedMasterGraphTriangle G.s P.rim, 0 < p.2 →
            (seedMasterResidual G.d P.fields.k (seedMasterAngular positive j) Y p)^2 ≤
              32*G.M^2*((Y p)^2+(radialSliceDeriv Y p)^2) := by
  intro D hS hVac
  cases positive
  · obtain ⟨rfl,hθ⟩ := hVac rfl
    rcases θ with ⟨u,a⟩
    change u = 0 at hθ
    subst u
    obtain ⟨U,hU,h₀,hSub,hWave⟩ := P.seedMaster_waveVacuum hχ hz
    obtain ⟨G,_⟩ := P.seedMaster_graphChoice hχ hz hU P.open_s h₀ P.arc
      (prod_mono hSub Subset.rfl) (fun _ => 0) (fun _ => 0) continuousOn_const continuousOn_const
    refine ⟨U,P.S,G,?_⟩
    intro J R A hR hA V H j hj Y
    obtain ⟨hr,⟨Y₀,hY₀,hEq⟩,h⟩ := hWave hR hA V H j hj
    refine ⟨hr,fun p hp hpos => (h p ⟨hp.1,hp.2,hpos⟩).1,
      ⟨Y₀,hY₀,fun p hp hpos => hEq p ⟨hp.1,hp.2,hpos⟩⟩,?_⟩
    intro p hp hpos
    have hq := G.inside hp
    exact (h p ⟨hq.1,hq.2,hpos⟩).2 G.d (G.germ hp hpos) G.M
  · obtain ⟨L⟩ := P.seedMaster_lowChart hχ hz hS
    obtain ⟨R₀,R₁,h₀,h₁,hEq⟩ := L.seedMaster_lowPotentials hχ hz
    obtain ⟨G,hB⟩ := P.seedMaster_graphChoice hχ hz L.open_u L.open_i L.zero_u L.arc
      L.sub R₀ R₁ h₀.continuousOn h₁.continuousOn
    refine ⟨L.U,L.I,G,?_⟩
    intro J R A hR hA V H j hj Y
    obtain ⟨hr,⟨Y₀,hY₀,hFact⟩,h⟩ := P.seedMaster_waveLow hχ hz hS L hR hA V H j hj
    refine ⟨hr,fun p hp hpos => (h p ⟨hp.1,hp.2,hpos⟩).1,
      ⟨Y₀,hY₀,fun p hp hpos => hFact p ⟨hp.1,hp.2,hpos⟩⟩,?_⟩
    intro p hp hpos
    have hq : p ∈ L.positive := ⟨(G.inside hp).1,(G.inside hp).2,hpos⟩
    obtain ⟨he₀,he₁⟩ := hEq p hq
    obtain ⟨hb₀,hb₁⟩ := hB p hp
    exact (h p hq).2 G.d (G.germ hp hpos) G.M G.bound (he₀.symm ▸ hb₀) (he₁.symm ▸ hb₁)

end QG.Scalar.Laboratory
