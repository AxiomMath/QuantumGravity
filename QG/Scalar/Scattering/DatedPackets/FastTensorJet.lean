import QG.Scalar.Scattering.DatedPackets.FastTensorAxial
import QG.Scalar.Scattering.DatedPackets.FastTensorCancel
import QG.Scalar.Scattering.DatedPackets.FastTensorUniform
import QG.Scalar.Scattering.DatedPackets.FastTensorPrice

/-! The signed and unsigned ADM jets are both quadratic in the angular
error, by two simultaneous spatial rotations. This gives the divided
estimate directly on the contracted physical tensor row. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise

namespace QG.Scalar.Scattering
open ScalarModel Boson.TensorTests Fields
open Boson hiding parity
open private tensorSplitMomenta tensorSplitSigns signedMomentumJet tensorSplitJet
  tensorSplit_sum tensorSplitSigns_norm from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
open private tensorScreen_coord_bound from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen
open private screenCoordinate_symmetric from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private CubicRotation.spatial CubicRotation.first_phase CubicRotation.second_phase
  from QG.Scalar.Scattering.DatedPackets.FittedCubicRotation
open private legJet phaseDirection from QG.Boson.Symbol.PlaneJet
namespace FastTensor
open private half quarter wave from QG.Scalar.Scattering.DatedPackets.FastTensorTurns
open private parity from QG.Scalar.Scattering.DatedPackets.FastTensorUniform

private theorem screen_leg (k : Space3) (a : Component) :
    Screen (-k) (screenCoordinate a k) ∧ (∀ i j, ‖screenCoordinate a k (tt i j)‖ ≤ 2) := by
  obtain ⟨hs,ht,hk⟩ := screenCoordinate_screen a k
  refine ⟨⟨hs, ht, fun j => ?_⟩, fun i j => ?_⟩
  · simp only [PiLp.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, hk, neg_zero]
  · rw [screenCoordinate_symmetric]
    exact tensorScreen_coord_bound i j a k

private theorem signed_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (K : ℝ)
    (k : Space3) (v : Fibre) (σ : ℂ) :
    (CubicRotation.spatial R).jet (signedMomentumJet σ (normalizedLeg K k v)) =
      wave ((CubicRotation.spatial R).mat (tensorEntries v))
        (fun i => phaseDirection (R k) i / K) (σ * (Complex.I * (‖k‖ / K))) := by
  simp only [normalizedLeg_apply, legJet, signedMomentumJet, CubicRotation.jet,
    LinearMap.coe_mk, AddHom.coe_mk, CubicRotation.first_phase, CubicRotation.second_phase,
    CubicRotation.mat_smul, smul_smul, wave]

private theorem phase_bound (R : Space3 ≃ₗᵢ[ℝ] Space3) {K δ : ℝ} (hK : 0 < K) (hδ : 0 ≤ δ)
    (k : Space3) (hk : ‖k‖ ≤ K) (hR : ∀ i : Axis, i ≠ 2 → |R k i| ≤ δ * ‖k‖) :
    (∀ i, ‖phaseDirection (R k) i / K‖ ≤ 1) ∧
      (∀ i, i ≠ 2 → ‖phaseDirection (R k) i / K‖ ≤ δ) := by
  have he (i : Axis) : ‖phaseDirection (R k) i / K‖ = |R k i| / K := by
    simp [phaseDirection, abs_of_pos hK]
  simp only [he]
  constructor
  · intro i
    have h := PiLp.norm_apply_le (R k) i
    rw [R.norm_map, Real.norm_eq_abs] at h
    exact (div_le_one hK).mpr (h.trans hk)
  · exact fun i hi => (div_le_iff₀ hK).mpr ((hR i hi).trans (mul_le_mul_of_nonneg_left hk hδ))

private theorem sign_bound {K : ℝ} (hK : 0 < K) (k : Space3) (hk : ‖k‖ ≤ K)
    (σ : ℂ) (hσ : ‖σ‖ = 1) :
    ‖σ * (Complex.I * ((‖k‖ : ℂ) / K))‖ ≤ 1 := by
  simp only [norm_mul, hσ, Complex.norm_I, one_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hK.le]
  exact (div_le_one hK).mpr hk

set_option maxHeartbeats 600000 in
private theorem signed_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : Space3 × Space3), z.1 ≠ 0 → z.2 ≠ 0 → z.1 + z.2 ≠ 0 →
      ∀ (v : Fin 3 → Fibre), (∀ i, Screen (tensorSplitMomenta z i) (v i) ∧
        ∀ l m, ‖v i (tt l m)‖ ≤ 2) →
      ∀ (σ : Fin 3 → ℂ), (∀ i, ‖σ i‖ = 1) →
      let k := tensorSplitMomenta z
      let J := fun j => normalizedLeg (momentumRadius k) (k j) (v j)
      ‖tensorSplitJet (fun j => signedMomentumJet (σ j) (J j))‖ ≤
        B * (rareSplitGap z / rareReturn_splitLeastLeg z) := by
  obtain ⟨C,hC,hpar⟩ := parity
  obtain ⟨B,hB,h⟩ := fastTensor_cancel C hC
  refine ⟨2*B, by positivity, ?_⟩
  intro z h₁ h₂ h₃ v hv σ hσ k J
  let K := momentumRadius k
  let δ := Real.sqrt (2 * rareSplitGap z / rareReturn_splitLeastLeg z)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hK : 0 < K := by
    rw [show K = _ from tensorSplit_sum z]
    positivity
  obtain ⟨R,hR⟩ := fastTensor_axial _ _ h₁ h₂ h₃
  let Z (i : Fin 3) := signedMomentumJet (σ i) (J i)
  let T := CubicRotation.spatial R
  have hz : ‖tensorSplitJet Z‖ ≤ B * δ^2 := by
    unfold tensorSplitJet
    rw [← fastTensor_invariant T Z]
    apply h half quarter _ δ hδ
    intro i
    have hk : k i ∈ ({-z.1,-z.2,z.1+z.2} : Set Space3) := by
      fin_cases i <;> simp [k,tensorSplitMomenta]
    obtain ⟨hr,hs⟩ := hR _ hk
    obtain ⟨hsym,htr,hA,hm,hc⟩ := hs (v i) (hv i).1 (hv i).2
    have hKi : ‖k i‖ ≤ K := norm_le_momentumRadius k i
    obtain ⟨hf,ho⟩ := phase_bound R hK hδ (k i) hKi hr
    simp only [Z, T, J, signed_rotate]
    exact hpar δ hδ _ _ _ hsym htr hA hm hc hf ho (sign_bound hK (k i) hKi _ (hσ i))
  have hg : 0 ≤ rareSplitGap z := sub_nonneg.mpr (norm_add_le _ _)
  have hu : 0 < rareReturn_splitLeastLeg z :=
    lt_min (norm_pos_iff.mpr h₁) (lt_min (norm_pos_iff.mpr h₂) (norm_pos_iff.mpr h₃))
  exact hz.trans_eq (by dsimp only [δ]; rw [Real.sq_sqrt (by positivity)]; ring)

end FastTensor

theorem fastTensor_jet_price : FastTensorJetPrice := by
  obtain ⟨B,hB,hprice⟩ := FastTensor.signed_bound
  refine ⟨2*B, by positivity, ?_⟩
  intro z h₁ h₂ h₃ a b w hw hw' k K J
  let v : Fin 3 → Fibre := ![screenCoordinate a z.1, screenCoordinate b z.2, w]
  have hv (i : Fin 3) : Screen (k i) (v i) ∧ ∀ l m, ‖v i (tt l m)‖ ≤ 2 := by
    fin_cases i
    · exact FastTensor.screen_leg _ _
    · exact FastTensor.screen_leg _ _
    · exact ⟨hw, hw'⟩
  have h := hprice z h₁ h₂ h₃ v hv
  have hs := h tensorSplitSigns tensorSplitSigns_norm
  have hu : ‖tensorSplitJet J‖ ≤ B * (rareSplitGap z / rareReturn_splitLeastLeg z) := by
    have he (i : Fin 3) : signedMomentumJet 1 (J i) = J i := by
      simp [signedMomentumJet]
    rw [← show (fun i => signedMomentumJet 1 (J i)) = J from funext he]
    exact h (fun _ => 1) (fun _ => norm_one)
  have hg : 0 ≤ rareSplitGap z := sub_nonneg.mpr (norm_add_le _ _)
  have hK : 0 < K := by
    rw [show K = _ from tensorSplit_sum z]
    positivity
  have he : rareSplitGap z ≤ K := by
    rw [show K = _ from tensorSplit_sum z]
    exact (sub_le_self _ (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hm : ‖((rareSplitGap z / K : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hg hK.le)]
    exact (div_le_one hK).mpr he
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, mul_assoc, two_mul]
  exact add_le_add hs ((mul_le_of_le_one_left (norm_nonneg _) hm).trans hu)

/-- The price includes physical units and the improved bound when the
incident graviton has much smaller frequency than both daughters. -/
theorem fastTensor_physical (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Space3 × Space3),
      z.1 ≠ 0 → z.2 ≠ 0 → z.1 + z.2 ≠ 0 → ∀ (i j l m : Axis) (w : Fibre),
      Screen (z.1 + z.2) w → (∀ r s, ‖w (tt r s)‖ ≤ 2) →
      let u := rareReturn_splitLeastLeg z
      let v := rareReturn_splitGreatestLeg z
      let q := ‖z.1 + z.2‖
      let T := ‖(∑ rs : Axis × Axis,
        relativeEntry_wickShell_physicalVertex c (tt i j) (tt l m) (tt rs.1 rs.2)
          (wickVertexPlane z) * w (tt rs.1 rs.2)) / (rareSplitGap z : ℂ)‖
      T ≤ C * v / (u * Real.sqrt u) ∧ (q < v / 4 → T ≤ C / Real.sqrt q) :=
  fastTensor_physical_price c fastTensor_jet_price

end QG.Scalar.Scattering
