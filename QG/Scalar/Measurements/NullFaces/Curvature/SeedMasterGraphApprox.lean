import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphError
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphErrorSum
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphHigh
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCoordinates

/-! The affine cost of reading exact annular data from a shallow graph. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ContDiff BigOperators Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param} {positive : Bool}

/-- The cost constant for an annular target is fixed before the slope,
the signed field, its move and the harmonics. The estimate controls
the full canonical form of the difference, including all unselected modes. -/
theorem seedMaster_graphApprox (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C positive → (positive = false → z = 0 ∧ θ.1 = 0) →
    ∃ s₀ > 0, ∀ F : Profile, energyDomain positive D.B F →
      ∀ f : ModeIndex → ℝ → ℝ, (Function.support f).Finite → (∀ j, ContDiff ℝ ∞ (f j)) →
      (∀ j, tsupport (f j) ⊆ Ioo 0 P.rim) →
      (∀ j r, r ∈ Icc 0 P.rim → f j r = F j (D.affine r)) →
      ∃ L ≥ (0 : ℝ), ∀ s ∈ Ioc 0 s₀, ∀ {J R A : Source},
        Green c D.g D.field D.slab J R true → Green c D.g D.field D.slab J A false →
        ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics),
          energyDomain positive D.B (V.read H) → seedMasterGraphTrace s P.rim (V.wave positive H) f →
          (energyForm positive D.B (V.read H-F)).toReal ≤ L*s := by
  intro D hS hVac
  obtain ⟨U,I,G,hLow⟩ := P.seedMaster_lowGraph hχ hz hS hVac
  refine ⟨G.s/4,div_pos G.slope (by norm_num),?_⟩
  intro F hF f hFinite hf hsupp hTrace
  obtain ⟨cost,hCost,hSum,hBound⟩ := seedMaster_graphTarget G positive f hFinite hf hsupp
  let K := 32*G.M^2
  let A₀ := Real.exp ((3*(4*K)+2)*P.rim)*P.rim
  have hA₀ : 0 < A₀ := mul_pos (Real.exp_pos _) P.rim_pos
  refine ⟨A₀*(∑' j, cost j),mul_nonneg hA₀.le (tsum_nonneg hCost),?_⟩
  intro s hs J R A hR hA V H hRead hData
  have hB : 0 < D.B := D.regular.2.2.2.2.2.2.1
  have hErr := faceEnergy_sub hB hRead hF
  let Y := V.wave positive H
  have hCut (j : ModeIndex)
      (hj : ∀ r ∈ Ioc 0 D.rim, V.read H j (D.affine r) = Y j (0,r)) :
      ∀ r ∈ Ioc 0 D.rim, (V.read H-F) j (D.affine r) = Y j (0,r)-f j r := by
    intro r hr
    rw [Pi.sub_apply,Pi.sub_apply,hj r hr,hTrace j r (Ioc_subset_Icc_self hr)]
  rw [mul_right_comm A₀]
  apply seedMaster_graphErrorSum hErr hSum (A₀*s)
  · intro j hj
    have hSingle := hj.elim
      (fun h => seedMaster_graphOddFields P hχ hz G hR hA V positive H j h)
      (fun h => hLow hR hA V H j h)
    obtain ⟨hAffine,hY,hVertex,hRes⟩ := hSingle
    have hE := seedMaster_graphError P hχ hz G f hf hsupp cost hCost hs Y hData hErr
      (ι := Unit) (fun _ => j) (fun _ => hBound j) (fun _ => hCut j hAffine)
      (fun _ => hY) (fun _ => hVertex) (fun p hp hr => by
        simpa only [Fintype.sum_unique] using hRes p hp hr)
    simpa only [Fintype.sum_unique] using hE
  · intro l hl m
    obtain ⟨hAffine,hY,hVertex,hRes⟩ := seedMaster_graphHighFields P hχ hz G hR hA V positive H hl m
    exact seedMaster_graphError P hχ hz G f hf hsupp cost hCost hs Y hData hErr
      (seedMasterHighPair hl m) (fun i => hBound (seedMasterHighPair hl m i)) (fun i => hCut _ (hAffine i))
      hY hVertex hRes

end QG.Scalar.Measurements.Stations
