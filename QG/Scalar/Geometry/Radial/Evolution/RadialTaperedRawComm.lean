import QG.Scalar.Geometry.Radial.Regularity.RadialWeightTaperDerivative
import QG.Scalar.Geometry.Radial.Evolution.RadialTaperedEnergyPairing
import QG.Scalar.Geometry.Radial.Evolution.RadialLinearRawRates
import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePhaseRate

/-! Commuting the original energy weight through the complete projected rate. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix
open private spatialDerivative_append_word from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem radial_raw_slot_jets_three {w : Amp} (hw : SmoothEnergy w)
    (j : RadialEnergySlotSix) : SpatialLpJets 2 3 (rawRadialProfileSix w j) := by
  rcases j with ⟨⟨⟨n,l⟩,c⟩,b⟩
  let a := List.ofFn l
  cases b with
  | none =>
    refine ⟨spatial_smooth (velocity_smooth_order hw c) a, fun v hv => ?_⟩
    change MemLp (spatialDerivative (spatialDerivative (velocity w c) a) v) 2 volume
    rw [spatialDerivative_append_word]
    exact (radial_velocity_word_l2 (m := a.length+3) (v ++ a)
      (by simp only [List.length_append]; omega) hw c).1
  | some b =>
    refine ⟨spatial_smooth (fun n => partialD_smooth (position_smooth_order hw c (n+1)) b) a,
      fun v hv => ?_⟩
    change MemLp (spatialDerivative (spatialDerivative (partialD (position w c) b) a) v) 2 volume
    rw [spatialDerivative_append_word]
    simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
      (radial_position_word_l2 (m := a.length+3) (v ++ a ++ [b])
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by simp only [List.length_append, List.length_singleton]; omega) hw c).1

private theorem radial_coefficient_jets_top {f : Function3} {D : ℝ}
    (hf : RadialCoefficientJets D f) : SpatialLpJets ∞ 3 f :=
  ⟨hf.smooth, fun a ha => memLp_top_of_bound
    (spatial_smooth hf.smooth a 0).continuous.aestronglyMeasurable D
    (.of_forall (hf.bound a (ha.trans (by decide))))⟩

private theorem radial_raw_coefficient_jets {A : Canonical.BH.Continuation g J}
    {t D : ℝ} (hD : 0 ≤ D)
    (h : (∀ k, RadialCoefficientJets D ((A.a t).2.2 k)) ∧
      ∀ c b, RadialCoefficientJets D (fun x => radialPrincipalWeight A t x c b))
    (k : Axis) (i j : RadialEnergySlotSix) :
    RadialCoefficientJets D (fun x => radialRawPrincipalSix A t k x i j) := by
  have hz : RadialCoefficientJets D (fun _ => 0) := by
    refine ⟨fun _ => contDiff_const, fun a _ x => ?_⟩
    change ‖spatialDerivative 0 a x‖ ≤ D
    simpa only [spatialDerivative_zero, Pi.zero_apply, norm_zero] using hD
  by_cases h₁ : i.1 = j.1
  · by_cases h₂ : i.2 = j.2
    · simpa only [radialRawPrincipalSix, h₁,h₂,ite_true] using h.1 k
    · by_cases h₃ : (i.2 = none ∧ j.2 = some k) ∨ (j.2 = none ∧ i.2 = some k)
      · simpa only [radialRawPrincipalSix, h₁,h₂,h₃,ite_true,ite_false] using h.2 j.1.2 j.2
      · simpa only [radialRawPrincipalSix, h₁,h₂,h₃,ite_true,ite_false] using hz
  · simpa only [radialRawPrincipalSix, h₁,ite_false] using hz

private theorem radial_taper_mul_commutator_bound {χ : Space3 → ℝ} (hχM : Measurable χ)
    (hχ : ∀ k, χ k ∈ Icc 0 1)
    {w : Function3} (hw : AEStronglyMeasurable w volume) {D : ℝ}
    (hD : ∀ᵐ x ∂volume, ‖w x‖ ≤ D) (u : PhysicalL2) :
    let Q := radialPhysicalTaper hχM hχ
    let H := radialSpatialWeight hw hD
    ‖(Q ∘L H - H ∘L Q) u‖ ≤ (2*D) * ‖u‖ := by
  intro Q H
  change ‖Q (H u) - H (Q u)‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  have h₁ := (radialPhysicalTaper_norm hχM hχ (H u)).trans (radialSpatialWeight_norm hw hD u)
  have hD₀ : 0 ≤ D := by
    obtain ⟨x,hx⟩ := hD.exists
    exact (norm_nonneg _).trans hx
  have h₂ := (radialSpatialWeight_norm hw hD (Q u)).trans
    (mul_le_mul_of_nonneg_left (radialPhysicalTaper_norm hχM hχ u) hD₀)
  linarith only [h₁,h₂]

/-- The literal commutator takes the complete raw order-six rate into
physical Lebesgue L², uniformly over the cutoff and over the free state
on a compact date set. -/
theorem radial_tapered_raw_rate_commutator
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ N ≥ (0 : ℝ), ∀ t ∈ K, ∀ χ : Space3 → ℝ, ∀ (hχM : Measurable χ)
      (hχ : ∀ k, χ k ∈ Icc 0 1), (∀ k, χ (-k) = χ k) →
      (∀ k l : Space3, ‖k‖ * |χ k - χ l| ≤ C * ‖k-l‖ ∧
        ‖l‖ * |χ k - χ l| ≤ C * ‖k-l‖) →
      ∀ (w : Amp) (F : Phase), SmoothEnergy w → RadialAffinePhaseRate A t w F →
      ∀ (i : RadialEnergySlotSix) (hw : AEStronglyMeasurable (fun x =>
        radialPrincipalWeight A t x i.1.2 i.2) volume) {D : ℝ}
        (hD : ∀ᵐ x ∂volume, ‖radialPrincipalWeight A t x i.1.2 i.2‖ ≤ D),
      let Q := radialPhysicalTaper hχM hχ
      let H := radialSpatialWeight hw hD
      ‖(Q ∘L H - H ∘L Q) (radialLinearSlot F i)‖ ≤ (1 + D) * N * xNorm 6 w := by
  obtain ⟨D₀,hD₀,hJets⟩ := radial_principal_coefficient_jets_on_compact A hK
  obtain ⟨D₁,hD₁,hSpectrum⟩ := radial_principal_weight_hermitian_spectra_on_compact A hK
  obtain ⟨D₂,hD₂,hDirections⟩ := radial_selected_direction_on_compact A hK
  obtain ⟨B,hB,hRaw⟩ := radial_linear_raw_remainder (A := A) hK hD₂
  let G := 2*D₀ * (‖(radialAngularFactor : ℂ)‖ * C * D₁ + 2)
  let N := 2*B + (Fintype.card Axis : ℝ) * (Fintype.card RadialEnergySlotSix : ℝ) * (2*G)
  refine ⟨N, by dsimp only [N,G]; positivity, fun t ht χ hχM hχ hEven hSymbol w F hw hF i hH D hD => ?_⟩
  intro Q H
  obtain ⟨x,hx⟩ := hD.exists
  have hDnon : 0 ≤ D := (norm_nonneg _).trans hx
  let T := Q ∘L H - H ∘L Q
  obtain ⟨r,hr,hrw⟩ := hDirections t ht w hw
  have hRate : RadialSelectedPhaseRate r F :=
    (radial_selected_phase_rate_iff_affine r F).mpr (by simpa only [hr,hrw] using hF)
  obtain ⟨R,hR,hRrep⟩ := hRaw r F hRate i
  simp only [hr,hrw,SelectedScalarDirection.weight] at hR hRrep
  obtain ⟨d,hd,hd₁,hdS,hdRep,hdP,hdB⟩ := hSpectrum t ht i.1.2 i.2
  have hW : ∀ᵐ x ∂volume, radialPrincipalWeight A t x i.1.2 i.2 = 1 + inverseReal d x :=
    .of_forall fun x => by linarith only [congrFun hdRep x]
  let u (j : RadialEnergySlotSix) := rawRadialProfileSix w j
  let p (k : Axis) (j : RadialEnergySlotSix) (x : Space3) := radialRawPrincipalSix A t k x i j
  have hp (k j) : RadialCoefficientJets D₀ (p k j) :=
    radial_raw_coefficient_jets hD₀ (hJets t ht) k i j
  let b (k : Axis) (j : RadialEnergySlotSix) := (radial_coefficient_jets_top (hp k j)).mulLeft
    (radial_raw_slot_jets_three hw j)
  let V (k : Axis) (j : RadialEnergySlotSix) := ((b k j).diff k).value.toLp
    (partialD (fun x => p k j x * u j x) k)
  let Cp (k : Axis) (j : RadialEnergySlotSix) := radialSpatialWeight
    ((partialD_smooth (m := 0) ((hp k j).smooth 1) k).continuous.aestronglyMeasurable)
    (.of_forall ((hp k j).bound [k] (by simp)))
  let U (j : RadialEnergySlotSix) := radialRawProfileSixCLM j (coordinates 6 w)
  let L (k : Axis) (j : RadialEnergySlotSix) := Cp k j (U j)
  have hu (j) : ⇑(U j) =ᵐ[volume] u j := radial_raw_profile_six_clm_ae hw j
  have hU (j) : ‖U j‖ ≤ 2 * xNorm 6 w :=
    ((radialRawProfileSixCLM j).le_opNorm _).trans
      (mul_le_mul (radial_raw_profile_six_clm_norm j) (coordinates_norm_le_xNorm (hw 6))
        (norm_nonneg _) (by norm_num))
  have hL (k j) : ‖L k j‖ ≤ D₀ * (2*xNorm 6 w) :=
    (radialSpatialWeight_norm _ _ _).trans (mul_le_mul_of_nonneg_left (hU j) hD₀)
  have hBnorm (k j) : ‖(b k j).value.toLp (fun x => p k j x * u j x)‖ ≤ D₀ * (2*xNorm 6 w) := by
    let M := radialSpatialWeight ((hp k j).smooth 0).continuous.aestronglyMeasurable
      (.of_forall ((hp k j).bound [] (by decide)))
    have he : (b k j).value.toLp (fun x => p k j x * u j x) = M (U j) := by
      apply Lp.ext
      filter_upwards [(b k j).value.coeFn_toLp,
        radialSpatialWeight_apply ((hp k j).smooth 0).continuous.aestronglyMeasurable
          (.of_forall ((hp k j).bound [] (by decide))) (U j),hu j] with x hb hM hx
      exact hb.trans (hM.trans (congrArg (p k j x * ·) hx)).symm
    rw [he]
    exact (radialSpatialWeight_norm _ _ _).trans (mul_le_mul_of_nonneg_left (hU j) hD₀)
  have hV (k j) : ‖T (V k j)‖ ≤ (1+D)*G*xNorm 6 w := by
    have h := radial_weight_taper_derivative_bound hχM hχ hEven hC hSymbol
      hH hD hd hd₁ hdS hdP hW (b k j) k
    change ‖T (V k j)‖ ≤ _ at h
    refine h.trans ?_
    have hb := hBnorm k j
    have hc : 0 ≤ ‖(radialAngularFactor : ℂ)‖ * C := mul_nonneg (norm_nonneg _) hC
    calc
      _ ≤ (‖(radialAngularFactor : ℂ)‖ * C * D₁) * (D₀ * (2*xNorm 6 w)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdB hc) hb (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        have hg : 0 ≤ G := by dsimp only [G]; positivity
        have hG : (‖(radialAngularFactor : ℂ)‖ * C * D₁) * D₀ * 2 ≤ (1+D)*G := by
          calc
            _ ≤ G := by dsimp only [G]; nlinarith only [hD₀]
            _ ≤ _ := le_mul_of_one_le_left hg (by linarith)
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hG (xNorm_nonneg _ _)
  have hLC (k j) : ‖T (L k j)‖ ≤ (1+D)*G*xNorm 6 w := by
    refine (radial_taper_mul_commutator_bound hχM hχ hH hD (L k j)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hL k j) (by positivity)).trans ?_
    have hG : (2*D)*D₀*2 ≤ (1+D)*G := by
      have ha : 0 ≤ ‖(radialAngularFactor : ℂ)‖ * C * D₁ := by positivity
      dsimp only [G]
      nlinarith only [hD₀, mul_nonneg hD₀ ha, mul_nonneg hDnon (mul_nonneg hD₀ ha)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hG (xNorm_nonneg _ _)
  have hRC : ‖T R‖ ≤ (1+D)*(2*B)*xNorm 6 w := by
    refine (radial_taper_mul_commutator_bound hχM hχ hH hD R).trans ?_
    exact (mul_le_mul_of_nonneg_left hR (by positivity)).trans
      (by nlinarith only [mul_nonneg hB (xNorm_nonneg 6 w)])
  have he (k j) : ⇑(V k j - L k j) =ᵐ[volume]
      fun x => p k j x * partialD (u j) k x := by
    filter_upwards [Lp.coeFn_sub (V k j) (L k j), ((b k j).diff k).value.coeFn_toLp,
      radialSpatialWeight_apply ((partialD_smooth (m := 0) ((hp k j).smooth 1) k).continuous.aestronglyMeasurable)
        (.of_forall ((hp k j).bound [k] (by simp))) (U j), hu j] with x hs hVx hLx hUx
    change V k j x = _ at hVx
    change L k j x = _ at hLx
    rw [hs,Pi.sub_apply,hVx,hLx,hUx,
      partialD_mul (((hp k j).smooth 1).differentiable one_ne_zero x)
        (((radial_raw_slot_jets_three hw j).smooth 1).differentiable one_ne_zero x)]
    ring
  have hEq : radialLinearSlot F i = R + ∑ k, ∑ j, (V k j - L k j) := by
    apply Lp.ext
    have hf (k : Axis) : ⇑(∑ j, (V k j - L k j)) =ᵐ[volume]
        fun x => ∑ j, p k j x * partialD (u j) k x := by
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => V k j - L k j),
        ae_all_iff.mpr (he k)] with x hSum hEntry
      rw [hSum,Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => hEntry j
    filter_upwards [hRrep, Lp.coeFn_add R (∑ k, ∑ j, (V k j - L k j)),
      Lp.coeFn_finsetSum Finset.univ (fun k => ∑ j, (V k j - L k j)),
      ae_all_iff.mpr hf] with x hRawx hAdd hSum hEntry
    rw [hRawx,hAdd,Pi.add_apply,hSum,Finset.sum_apply]
    apply congrArg (R x + ·)
    exact Finset.sum_congr rfl fun k _ => (hEntry k).symm
  change ‖T (radialLinearSlot F i)‖ ≤ _
  rw [hEq]
  refine (radial_taper_commutator_principal_bound Q H (fun k j => V k j - L k j) L V R
    hRC hV hLC (fun _ _ => rfl)).trans_eq ?_
  dsimp only [N]
  ring

end QG.Scalar.Geometry.Dirichlet
