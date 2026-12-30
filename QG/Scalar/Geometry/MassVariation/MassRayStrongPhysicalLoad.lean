import QG.Scalar.Geometry.MassVariation.MassRayStrongValueComposition
import QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff
import QG.Scalar.Geometry.MassVariation.MassRayHomogeneousMultiplier

/-! Strong canonical residual on a physical value range. The cutoff changes
no value or ordered spatial derivative at a physical comparison point. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

open private spatialDifferentialWord_zero from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private homogeneous_spatialJetMemLp from
  QG.Scalar.Geometry.MassVariation.MassRayHomogeneousMultiplier
open private norm_le_lpNorm_top_of_continuous from
  QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

@[reducible] private local instance physicalLoadWeakNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance physicalLoadWeakInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

private theorem spatialJetMemLp_smooth_comp (G : ValueCoordinates → ℝ)
    (hG : ∀ n : ℕ, ContDiff ℝ n G) {v : Space3 → ValueCoordinates}
    (hv : SpatialJetMemLp ∞ v) :
    SpatialJetMemLp ∞ (G ∘ v) := by
  let R := lpNorm v ∞ volume
  let d : Space3 → ℝ := 0
  have hd : SpatialJetMemLp 3 d := by
    refine ⟨fun _ => contDiff_const, fun l => ?_⟩
    rw [show spatialDifferentialWord d l = 0 from spatialDifferentialWord_zero l]
    exact MemLp.zero
  have hvR (x : Space3) : v x ∈ Metric.closedBall (0 : ValueCoordinates) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_lpNorm_top_of_continuous (hv.smooth 0).continuous (hv.memLp []) x
  have H := homogeneous_spatialJetMemLp (m := 0) (U := (univ : Set ValueCoordinates))
    (F := fun z : ValueCoordinates × ℝ => G z.1) (d := d)
    (by decide) isOpen_univ (isCompact_closedBall _ _) (subset_univ _)
    (fun _ _ _ n => ((hG n).comp contDiff_fst).contDiffAt)
    (fun _ _ _ q => by simp) hv hd hvR
  exact H

/-- Finite smooth representatives of the physical ADM value coordinate
maps and the affine rate maps yield the exact strong residual. The
determinant stays inside one positive interval on the comparison set. -/
theorem canonicalStrongResidual_of_value_coordinates
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U S : Set X} {n : ℕ}
    (c : Constants) (y : X → Amp) (a : X → Aux) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hdet : ∀ z ∈ S, ∀ x,
      m ≤ (baseDensityValues c (y z) (a z) x).metric.det ∧
        (baseDensityValues c (y z) (a z) x).metric.det ≤ M)
    (hV : ∀ z ∈ S, SpatialJetMemLp ∞ (fun x => (baseDensityValues c (y z) (a z) x).coords))
    (hTop : ∀ l : List Axis, l.length ≤ 5 → HasSmoothBoundedRepresentative n U S
      (fun z => spatialDifferentialWord (fun x => (baseDensityValues c (y z) (a z) x).coords) l))
    (h₆ : ∀ l : List Axis, 0 < l.length → l.length ≤ 6 → ∀ L : ValueCoordinates →L[ℝ] ℝ,
      HasSmoothLpRepresentative n U S 6
        (fun z => L ∘ spatialDifferentialWord (fun x => (baseDensityValues c (y z) (a z) x).coords) l))
    (hR : ∀ i, StrongRate n U S (fun z x => (baseDensityRates c (y z) (a z) x).entry i))
    (hR₂ : ∀ z ∈ S, ∀ i, SpatialJetMemLp 2 (fun x => (baseDensityRates c (y z) (a z) x).entry i))
    (hR₃ : ∀ z ∈ S, ∀ i, SpatialJetMemLp 3 (fun x => (baseDensityRates c (y z) (a z) x).entry i)) :
    ∃ F : X → (AuxiliarySlot → ScalarCompletion 6), ContDiffOn ℝ n F U ∧
      (∀ z ∈ S, ∀ v : TestAux, compactAux v →
        ⟪strongAuxiliaryForget (F z), includeWeakAux v⟫_ℝ = weakVariation c (y z) (a z) (testAux v)) ∧
      (∀ z ∈ S, Energy.Stationary c (y z) 0 (a z) → SmoothEnergy (y z) → F z = 0) := by
  let V (z : X) (x : Space3) := (baseDensityValues c (y z) (a z) x).coords
  have hre (V : DensityValues) : DensityValues.ofCoords V.coords = V := by cases V; rfl
  have hpos (z : X) (hz : z ∈ S) (x : Space3) :=
    hm.trans_le (hdet z hz x).1
  have hcoef (f : ValueCoordinates → ℝ)
      (hext : ∃ G : ValueCoordinates → ℝ, (∀ n : ℕ, ContDiff ℝ n G) ∧
        ∀ w, m ≤ (DensityValues.ofCoords w).metric.det →
          (DensityValues.ofCoords w).metric.det ≤ M → G w = f w) :
      StrongValueCoefficient n U S (fun z => f ∘ V z) ∧
        ∀ z ∈ S, SpatialJetMemLp ∞ (f ∘ V z) := by
    obtain ⟨G,hG,hGe⟩ := hext
    have hEq (z : X) (hz : z ∈ S) : G ∘ V z = f ∘ V z := by
      funext x
      have H := hdet z hz x
      exact hGe (V z x) (by simpa only [V, hre] using H.1)
        (by simpa only [V, hre] using H.2)
    have hc := strongValueCoefficient_comp G hG V (fun z hz => (hV z hz).smooth) hTop h₆
    exact ⟨⟨fun l hl => (hc.top l hl).congr_on fun z hz =>
        congrArg (fun f => spatialDerivative f l) (hEq z hz),
      fun l hl => (hc.six l hl).congr_on fun z hz =>
        congrArg (fun f => spatialDerivative f l) (hEq z hz)⟩,
      fun z hz => hEq z hz ▸ spatialJetMemLp_smooth_comp G hG (hV z hz)⟩
  have hK (i j : RateIndex) := hcoef _ (rateEntry_smooth_extension c i j hm hM)
  have hV' (l : AuxiliarySlot) (i j : RateIndex) :=
    hcoef _ (rateEntryVariation_smooth_extension c l i j hm hM)
  exact canonicalStrongResidual_of_jet_suppliers c y a hpos
    (fun i j => by simpa only [V, Function.comp_def, hre] using (hK i j).1)
    (fun l i j => by simpa only [V, Function.comp_def, hre] using (hV' l i j).1) hR
    (fun z hz i j => by simpa only [V, Function.comp_def, hre] using (hK i j).2 z hz)
    (fun z hz l i j => by simpa only [V, Function.comp_def, hre] using (hV' l i j).2 z hz)
    hR₂ hR₃

end QG.Scalar.Geometry.Dirichlet
