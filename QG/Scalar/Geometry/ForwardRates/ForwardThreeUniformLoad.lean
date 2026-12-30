import QG.Scalar.Geometry.ForwardRates.ForwardThreeLoadLift
import QG.Scalar.Geometry.ForwardRates.ForwardThreeLoadProducts
import QG.Scalar.Geometry.ForwardRates.ForwardThreeValueComposition
import QG.Scalar.Geometry.MassVariation.MassRayUniformValueComposition
import QG.Scalar.Geometry.MassVariation.MassRayStrongPhysicalLoad

/-! Uniform parameter bounds for the exact strong canonical residual. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open private densityJet_first_value densityJet_first_gradient from QG.Scalar.Geometry.MassVariation.RateExpansionFirst
open private firstOrderIndex from QG.Scalar.Geometry.MassVariation.MassRayWeakTranslationJets
open private spatialJetMemLp_smooth_comp from QG.Scalar.Geometry.MassVariation.MassRayStrongPhysicalLoad

private local instance uniformCanonicalThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance uniformCanonicalSix : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance uniformCanonicalSixFifths : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) :=
  loadExponent_ge_one (.inl (false, none))
@[reducible] private local instance uniformCanonicalWeakSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance uniformCanonicalWeakInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {S : ι → Set X} {n : ℕ} [Fact (UniqueDiffOn ℝ U)]

/-- Uniform bounds for the affine rates in the two Lebesgue norms used by the
value and gradient terms. -/
structure ThreeUniformRate (n : ℕ) (U : Set X) (S : ι → Set X) (f : ι → X → Function3) : Prop where
  two : ∀ l : List Axis, l.length ≤ 3 → HasUniformLpRepresentative n U S 2
    (fun t z => spatialDerivative (f t z) l)
  three : ∀ l : List Axis, l.length ≤ 2 → HasUniformLpRepresentative n U S 3
    (fun t z => spatialDerivative (f t z) l)

/-- Uniform regularity is preserved by the strong Riesz load assembly,
with its original weak pairing at the physical representatives. -/
theorem threeAuxiliaryLoad_uniform
    (f : AuxiliaryJet → ι → X → Function3)
    (hf : ∀ t z, z ∈ S t → ∀ i, SpatialJetMemLp (loadExponent i) (f i t z))
    (hrep : ∀ a : Orders 3, ∀ i, HasUniformLpRepresentative n U S (loadExponent i)
      (fun t z => spatialDerivative (f i t z) (List.ofFn a.2))) :
    ∃ F : ι → X → (AuxiliarySlot → ScalarCompletion 3), UniformFrechetBounds n U F ∧
      ∀ t z (hz : z ∈ S t), forwardStrongForget (F t z) = weakAuxiliaryLoad
        (fun i => ((hf t z hz i).memLp []).toLp (f i t z)) := by
  choose L hL hrep using hrep
  let F (t : ι) (z : X) : Orders 3 → WeakAuxiliaryLoad := fun a i => L a i t z
  have hU : UniqueDiffOn ℝ U := Fact.out
  have hF : UniformFrechetBounds n U F :=
    UniformFrechetBounds.pi (fun a => UniformFrechetBounds.pi (hL a) hU) hU
  have hA : UniformFrechetBounds n U (fun t => threeAuxiliaryLoad ∘ F t) :=
    UniformFrechetBounds.clm (F := Orders 3 → WeakAuxiliaryLoad) (G := AuxiliarySlot → ScalarCompletion 3) hF hU threeAuxiliaryLoad
  refine ⟨fun t => threeAuxiliaryLoad ∘ F t, hA, fun t z hz => ?_⟩
  change forwardStrongForget (threeAuxiliaryLoad (F t z)) = _
  rw [threeAuxiliaryLoad_forget (F t z) (fun i => f i t z) (hf t z hz)
    (fun a i => hrep a i t z hz)]
  congr 1
  funext i
  exact Lp.ext ((hrep (firstOrderIndex 3) i t z hz).trans ((hf t z hz i).memLp []).coeFn_toLp.symm)

/-- Given the finite coefficient and rate jet maps and their genuine
physical representatives, the entire canonical strong residual is Cⁿ.
The order-zero pairing is the weak variation for the zero-source action. -/
theorem threeUniformCanonicalResidual_of_jet_suppliers (c : Constants) (y : ι → X → Amp) (a : ι → X → Aux)
    (hdet : ∀ t z, z ∈ S t → ∀ x, 0 < (baseDensityValues c (y t z) (a t z) x).metric.det)
    (hK : ∀ i j, ThreeUniformValueCoefficient n U S (fun t z x => rateEntry c (baseDensityValues c (y t z) (a t z) x) i j))
    (hV : ∀ l i j, ThreeUniformValueCoefficient n U S
      (fun t z x => rateEntryVariation c (baseDensityValues c (y t z) (a t z) x) l i j))
    (hR : ∀ i, ThreeUniformRate n U S (fun t z x => (baseDensityRates c (y t z) (a t z) x).entry i))
    (hKa : ∀ t z, z ∈ S t → ∀ i j, SpatialJetMemLp ∞ (fun x => rateEntry c (baseDensityValues c (y t z) (a t z) x) i j))
    (hVa : ∀ t z, z ∈ S t → ∀ l i j, SpatialJetMemLp ∞
      (fun x => rateEntryVariation c (baseDensityValues c (y t z) (a t z) x) l i j))
    (hR₂ : ∀ t z, z ∈ S t → ∀ i, SpatialJetMemLp 2 (fun x => (baseDensityRates c (y t z) (a t z) x).entry i))
    (hR₃ : ∀ t z, z ∈ S t → ∀ i, SpatialJetMemLp 3 (fun x => (baseDensityRates c (y t z) (a t z) x).entry i)) :
    ∃ F : ι → X → (AuxiliarySlot → ScalarCompletion 3), UniformFrechetBounds n U F ∧
      (∀ t z, z ∈ S t → ∀ v : TestAux, compactAux v →
        ⟪forwardStrongForget (F t z), includeWeakAux v⟫_ℝ = weakVariation c (y t z) (a t z) (testAux v)) ∧
      (∀ t z, z ∈ S t → Energy.Stationary c (y t z) 0 (a t z) → SmoothEnergy (y t z) → F t z = 0) := by
  let K (i j : RateIndex) (t : ι) (z : X) (x : Space3) := rateEntry c (baseDensityValues c (y t z) (a t z) x) i j
  let V (l : AuxiliarySlot) (i j : RateIndex) (t : ι) (z : X) (x : Space3) :=
    rateEntryVariation c (baseDensityValues c (y t z) (a t z) x) l i j
  let R (i : RateIndex) (t : ι) (z : X) (x : Space3) := (baseDensityRates c (y t z) (a t z) x).entry i
  let f (i : AuxiliaryJet) (t : ι) (z : X) := canonicalLoadCoefficient c (y t z) (a t z) i
  have hf (t : ι) (z : X) (hz : z ∈ S t) (i : AuxiliaryJet) : SpatialJetMemLp (loadExponent i) (f i t z) :=
    canonicalLoadCoefficient_spatialJetMemLp (hdet t z hz) (hKa t z hz) (hVa t z hz) (hR₂ t z hz) (hR₃ t z hz) i
  have hjets (b : Orders 3) (i : AuxiliaryJet) :
      HasUniformLpRepresentative n U S (loadExponent i)
        (fun t z => spatialDerivative (f i t z) (List.ofFn b.2)) := by
    let w := List.ofFn b.2
    have hw : w.length ≤ 3 := by simpa only [w, List.length_ofFn, Nat.lt_succ_iff] using b.1.isLt
    rcases i with l | l
    · let M (i j : RateIndex) (t : ι) (z : X) : Function3 := fun x => V l i j t z x * R i t z x * R j t z x
      have hs (i j : RateIndex) (t : ι) (z : X) (hz : z ∈ S t) (m : ℕ) : ContDiff ℝ m (M i j t z) :=
        (((hVa t z hz l i j).smooth m).mul ((hR₂ t z hz i).smooth m)).mul ((hR₂ t z hz j).smooth m)
      have hm (i j : RateIndex) :
          HasUniformLpRepresentative n U S (6 / 5) (fun t z => spatialDerivative (M i j t z) w) :=
        three_value_load_product w hw (fun t z hz => (hVa t z hz l i j).smooth)
          (fun t z hz => (hR₂ t z hz i).smooth) (fun t z hz => (hR₂ t z hz j).smooth)
          (hV l i j).top (hV l i j).six (hR i).two (hR i).three (hR j).two (hR j).three
      have H := HasUniformLpRepresentative.spatialWord_sum (f := fun i t z => ∑ j, M i j t z) w
        (fun i t z hz m => by
          rw [show (∑ j, M i j t z) = (fun x => ∑ j, M i j t z x) by funext x; rw [Finset.sum_apply]]
          exact ContDiff.sum fun j _ => hs i j t z hz m)
        (fun i => HasUniformLpRepresentative.spatialWord_sum w (fun j => hs i j) (fun j => hm i j))
      refine H.congr_on fun t z hz => congrArg (fun p : Function3 => spatialDerivative p w) ?_
      funext x
      simpa only [Finset.sum_apply, M, V, R, f, canonicalLoadCoefficient] using
        (densityJet_first_value c _ _ (hdet t z hz x) l).symm
    · let D (i j : RateIndex) (t : ι) (z : X) := rateGradientEntry l i • R j t z + rateGradientEntry l j • R i t z
      let M (i j : RateIndex) (t : ι) (z : X) : Function3 := fun x => K i j t z x * D i j t z x
      have hsD (i j : RateIndex) (t : ι) (z : X) (hz : z ∈ S t) (m : ℕ) : ContDiff ℝ m (D i j t z) := by
        exact (((hR₂ t z hz j).smooth m).const_smul (rateGradientEntry l i)).add
          (((hR₂ t z hz i).smooth m).const_smul (rateGradientEntry l j))
      have hs (i j : RateIndex) (t : ι) (z : X) (hz : z ∈ S t) (m : ℕ) : ContDiff ℝ m (M i j t z) :=
        ((hKa t z hz i j).smooth m).mul (hsD i j t z hz m)
      have hm (i j : RateIndex) :
          HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (M i j t z) w) :=
        three_gradient_load_product w hw (fun t z hz => (hKa t z hz i j).smooth) (hsD i j)
          (hK i j).top (hK i j).six
          (fun b hb => HasUniformLpRepresentative.word_linComb b _ _
            (fun t z hz => (hR₂ t z hz j).smooth) (fun t z hz => (hR₂ t z hz i).smooth)
            ((hR j).two b hb) ((hR i).two b hb))
          (fun b hb => HasUniformLpRepresentative.word_linComb b _ _
            (fun t z hz => (hR₂ t z hz j).smooth) (fun t z hz => (hR₂ t z hz i).smooth)
            ((hR j).three b hb) ((hR i).three b hb))
      have H := HasUniformLpRepresentative.spatialWord_sum (f := fun i t z => ∑ j, M i j t z) w
        (fun i t z hz m => by
          rw [show (∑ j, M i j t z) = (fun x => ∑ j, M i j t z x) by funext x; rw [Finset.sum_apply]]
          exact ContDiff.sum fun j _ => hs i j t z hz m)
        (fun i => HasUniformLpRepresentative.spatialWord_sum w (fun j => hs i j) (fun j => hm i j))
      refine H.congr_on fun t z hz => congrArg (fun p : Function3 => spatialDerivative p w) ?_
      funext x
      simpa only [Finset.sum_apply, M, D, K, R, f, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm (rateGradientEntry l _), canonicalLoadCoefficient] using
        (densityJet_first_gradient c _ _ (hdet t z hz x) l).symm
  obtain ⟨F,hF,hFrep⟩ := threeAuxiliaryLoad_uniform f hf hjets
  have hmem (t : ι) (z : X) (hz : z ∈ S t) (i : AuxiliaryJet) :
      MemLp (canonicalLoadCoefficient c (y t z) (a t z) i) (loadExponent i) volume := (hf t z hz i).memLp []
  have he (t : ι) (z : X) (hz : z ∈ S t) : forwardStrongForget (F t z) =
    weakAuxiliaryLoad (canonicalAuxiliaryLoad c (y t z) (a t z) (hmem t z hz)) := hFrep t z hz
  refine ⟨F,hF,fun t z hz v hv => ?_,fun t z hz hst hy => ?_⟩
  · rw [he t z hz]
    exact canonicalAuxiliaryLoad_test c (y t z) (a t z) (hmem t z hz) v hv
  · apply forwardStrongForget_injective
    rw [he t z hz, map_zero]
    exact canonicalAuxiliaryLoad_eq_zero_of_stationary hst hy _


/-- Finite smooth representatives of the physical ADM value coordinate
maps and the affine rate maps yield the exact strong residual. The
determinant stays inside one positive interval on the comparison set. -/
theorem threeUniformCanonicalResidual_of_value_coordinates
    (c : Constants) (y : ι → X → Amp) (a : ι → X → Aux) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hdet : ∀ t z, z ∈ S t → ∀ x,
      m ≤ (baseDensityValues c (y t z) (a t z) x).metric.det ∧
        (baseDensityValues c (y t z) (a t z) x).metric.det ≤ M)
    (hV : ∀ t z, z ∈ S t → SpatialJetMemLp ∞ (fun x => (baseDensityValues c (y t z) (a t z) x).coords))
    (hTop : ∀ l : List Axis, l.length ≤ 2 → HasUniformBoundedRepresentative n U S
      (fun t z => spatialDifferentialWord (fun x => (baseDensityValues c (y t z) (a t z) x).coords) l))
    (h₆ : ∀ l : List Axis, 0 < l.length → l.length ≤ 3 → ∀ L : ValueCoordinates →L[ℝ] ℝ,
      HasUniformLpRepresentative n U S 6
        (fun t z => L ∘ spatialDifferentialWord (fun x => (baseDensityValues c (y t z) (a t z) x).coords) l))
    (hR : ∀ i, ThreeUniformRate n U S (fun t z x => (baseDensityRates c (y t z) (a t z) x).entry i))
    (hR₂ : ∀ t z, z ∈ S t → ∀ i, SpatialJetMemLp 2 (fun x => (baseDensityRates c (y t z) (a t z) x).entry i))
    (hR₃ : ∀ t z, z ∈ S t → ∀ i, SpatialJetMemLp 3 (fun x => (baseDensityRates c (y t z) (a t z) x).entry i)) :
    ∃ F : ι → X → (AuxiliarySlot → ScalarCompletion 3), UniformFrechetBounds n U F ∧
      (∀ t z, z ∈ S t → ∀ v : TestAux, compactAux v →
        ⟪forwardStrongForget (F t z), includeWeakAux v⟫_ℝ = weakVariation c (y t z) (a t z) (testAux v)) ∧
      (∀ t z, z ∈ S t → Energy.Stationary c (y t z) 0 (a t z) → SmoothEnergy (y t z) → F t z = 0) := by
  let V (t : ι) (z : X) (x : Space3) := (baseDensityValues c (y t z) (a t z) x).coords
  have hre (V : DensityValues) : DensityValues.ofCoords V.coords = V := by cases V; rfl
  have hpos (t : ι) (z : X) (hz : z ∈ S t) (x : Space3) :=
    hm.trans_le (hdet t z hz x).1
  have hcoef (f : ValueCoordinates → ℝ)
      (hext : ∃ G : ValueCoordinates → ℝ, (∀ n : ℕ, ContDiff ℝ n G) ∧
        ∀ w, m ≤ (DensityValues.ofCoords w).metric.det →
          (DensityValues.ofCoords w).metric.det ≤ M → G w = f w) :
      ThreeUniformValueCoefficient n U S (fun t z => f ∘ V t z) ∧
        ∀ t z, z ∈ S t → SpatialJetMemLp ∞ (f ∘ V t z) := by
    obtain ⟨G,hG,hGe⟩ := hext
    have hEq (t : ι) (z : X) (hz : z ∈ S t) : G ∘ V t z = f ∘ V t z := by
      funext x
      have H := hdet t z hz x
      exact hGe (V t z x) (by simpa only [V, hre] using H.1)
        (by simpa only [V, hre] using H.2)
    have hc := threeUniformValueCoefficient_comp G hG V (fun t z hz => (hV t z hz).smooth) hTop h₆
    exact ⟨⟨fun l hl => (hc.top l hl).congr_on fun t z hz =>
        congrArg (fun f => spatialDerivative f l) (hEq t z hz),
      fun l hl => (hc.six l hl).congr_on fun t z hz =>
        congrArg (fun f => spatialDerivative f l) (hEq t z hz)⟩,
      fun t z hz => hEq t z hz ▸ spatialJetMemLp_smooth_comp G hG (hV t z hz)⟩
  have hK (i j : RateIndex) := hcoef _ (rateEntry_smooth_extension c i j hm hM)
  have hV' (l : AuxiliarySlot) (i j : RateIndex) :=
    hcoef _ (rateEntryVariation_smooth_extension c l i j hm hM)
  exact threeUniformCanonicalResidual_of_jet_suppliers c y a hpos
    (fun i j => by simpa only [V, Function.comp_def, hre] using (hK i j).1)
    (fun l i j => by simpa only [V, Function.comp_def, hre] using (hV' l i j).1) hR
    (fun t z hz i j => by simpa only [V, Function.comp_def, hre] using (hK i j).2 t z hz)
    (fun t z hz l i j => by simpa only [V, Function.comp_def, hre] using (hV' l i j).2 t z hz)
    hR₂ hR₃

end QG.Scalar.Geometry.Dirichlet
