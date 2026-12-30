import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphChoice
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterModeBounds
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWaveHigh

/-! The high even pair on the graph chosen from the physical background. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators ContDiff Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The marked read, regularity and joint residual on the chosen high pair. -/
theorem seedMaster_graphHighFields (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {U I : Set ℝ} (G : SeedMasterGraph P U I) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (positive : Bool) (H : Harmonics)
        {l : ℕ} (hl : 2 ≤ l) (m : Fin (2*l+1)),
        let j := seedMasterHighPair hl m
        let Y (i : Fin 2) := V.wave positive H (j i)
        let a (i : Fin 2) := seedMasterAngular positive (j i)
        (∀ i r, r ∈ Ioc 0 D.rim → V.read H (j i) (D.affine r) = Y i (0,r)) ∧
        (∀ i p, p ∈ U ×ˢ I → 0 < p.2 → ContDiffAt ℝ 2 (Y i) p) ∧
        (∀ i, ∃ Y₀ : QuotientPoint → ℝ, (∀ u ∈ U, ContDiffAt ℝ 1 Y₀ (u,0)) ∧
          ∀ p ∈ U ×ˢ I, 0 < p.2 → Y i p = p.2*Y₀ p) ∧
        ∀ p ∈ seedMasterGraphTriangle G.s P.rim, 0 < p.2 →
          ∑ i, (seedMasterResidual G.d P.fields.k (a i) (Y i) p)^2 ≤
            32*G.M^2*∑ i, ((Y i p)^2+(radialSliceDeriv (Y i) p)^2) := by
  intro D J R A hR hA V positive H l hl m j Y a
  obtain ⟨hRead,hVertex,hWave⟩ := P.seedMaster_waveHigh hχ hz hR hA V positive H hl m
  let aHigh : ℝ := (l:ℝ)*(l+1)
  have hDegree (i : Fin 2) : (j i).degree = l := by
    fin_cases i <;> rfl
  have hl₀ : l ≠ 0 := by omega
  have hl₁ : l ≠ 1 := by omega
  have hAngular (i : Fin 2) : a i = aHigh := by
    simp only [a,seedMasterAngular,order,hDegree,hl₀,hl₁,and_false,ite_false,aHigh]
  have hLarge : 6 ≤ aHigh :=
    seedMasterEven_angular_ge (j := j 0) (by simpa only [hDegree] using hl)
  have hPatch {p : QuotientPoint} (hp : p ∈ U ×ˢ I) (hr : 0 < p.2) : p ∈ D.patch :=
    ⟨(G.sub hp).1,(G.sub hp).2,hr⟩
  have hZero : (0 : ℝ) ∈ I := by
    have hPoint : ((0,0) : QuotientPoint) ∈ seedMasterGraphTriangle G.s P.rim :=
      ⟨⟨le_rfl,P.rim_pos.le⟩,le_rfl,mul_nonneg G.slope.le (sub_nonneg.mpr P.rim_pos.le)⟩
    exact (G.inside hPoint).2
  refine ⟨hRead,?_,?_,?_⟩
  · exact fun i p hp hr => (hWave p (hPatch hp hr)).1 i
  · intro i
    obtain ⟨Y₀,hReg,hFactor⟩ := hVertex i
    refine ⟨Y₀,?_,fun p hp hr => hFactor p (hPatch hp hr)⟩
    intro u hu
    have hp : (u,0) ∈ U ×ˢ I := ⟨hu,hZero⟩
    exact hReg u (G.sub hp).1
  · intro p hp hr
    simp_rw [hAngular]
    exact (hWave p (hPatch (G.inside hp) hr)).2 G.d (G.germ hp hr)
      G.M G.bound (G.even aHigh hLarge p hp hr)

/-- The high tensor–scalar pair satisfies the two-sided graph comparison
with the constants of the single background graph. -/
theorem seedMaster_graphHigh (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {U I : Set ℝ} (G : SeedMasterGraph P U I) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (positive : Bool) (H : Harmonics),
        energyDomain positive D.B (V.read H) →
        ∀ {l : ℕ} (hl : 2 ≤ l) (m : Fin (2*l+1)),
          let j := seedMasterHighPair hl m
          let Y (i : Fin 2) := V.wave positive H (j i)
          let a (i : Fin 2) := seedMasterAngular positive (j i)
          let K := 32*G.M^2
          let cut := ∑ i : Fin 2, seedMasterModeEnergy positive D.B (V.read H) (j i)
          let graph := ∑ i : Fin 2, seedMasterGraphMode G.s P.rim (a i) (Y i)
          (∀ i, IntervalIntegrable (seedMasterGraphDensity G.s P.rim (a i) (Y i)) volume 0 P.rim) ∧
            (∀ i, 0 ≤ seedMasterGraphMode G.s P.rim (a i) (Y i)) ∧
            seedMasterGraphLower K G.s P.rim * cut ≤ graph ∧
            graph ≤ seedMasterGraphUpper K G.s P.rim D.B * cut := by
  intro D J R A hR hA V positive H hF l hl m j Y a K cut graph
  obtain ⟨hRead,hY,hVertex,hResidual⟩ := seedMaster_graphHighFields P hχ hz G hR hA V positive H hl m
  exact seedMaster_modeBounds P hχ hz G.d G.smooth G.speed G.open_u G.open_i G.sub
    G.one_le G.slope G.small G.inside (fun p hp _ => G.base p hp) j Y hF hRead hY hVertex hResidual

end QG.Scalar.Measurements.Stations
