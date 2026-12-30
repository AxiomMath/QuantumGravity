import QG.Scalar.Geometry.Radial.Evolution.RadialTaperedRawComm

/-! The physical taper commutator on finitely many frozen first-order products. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private radial_coefficient_jets_top radial_taper_mul_commutator_bound
  from QG.Scalar.Geometry.Radial.Evolution.RadialTaperedRawComm

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The first-order products in one physical row contribute only their
undifferentiated input L² norms to the literal taper commutator. All norms
are on spatial Lebesgue L², with the spectral moment on angular Lebesgue
L¹. The bound uses a common symbol constant for all the cutoffs. -/
theorem radial_taper_commutator_finite_row {ι : Type*} [Fintype ι]
    {χ : Space3 → ℝ} (hχM : Measurable χ) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (hEven : ∀ k, χ (-k) = χ k) {C : ℝ} (hC : 0 ≤ C)
    (hSymbol : ∀ k l : Space3, ‖k‖ * |χ k - χ l| ≤ C * ‖k-l‖ ∧
      ‖l‖ * |χ k - χ l| ≤ C * ‖k-l‖)
    {W : Function3} (hW : AEStronglyMeasurable W volume) {D : ℝ}
    (hD : ∀ᵐ x ∂volume, ‖W x‖ ≤ D)
    {d : Space3 → ℂ} (hd : Measurable d) (hd₁ : Integrable d)
    (hdS : ∀ k, conj (d (-k)) = d k)
    (hdP : MemLp (fun k => ‖k‖ * ‖d k‖) 1 volume)
    (hRep : ∀ᵐ x ∂volume, W x = 1 + inverseReal d x)
    (F R : PhysicalL2) (axis : ι → Axis) (p u : ι → Function3)
    {B E : ℝ} (hB : 0 ≤ B)
    (hp : ∀ j, RadialCoefficientJets B (p j)) (hu : ∀ j, SpatialLpJets 2 3 (u j))
    (hU : ∀ j, ‖(hu j).value.toLp (u j)‖ ≤ E)
    (hF : ⇑F =ᵐ[volume] fun x => R x + ∑ j, p j x * partialD (u j) (axis j) x) :
    let Q := radialPhysicalTaper hχM hχ
    let H := radialSpatialWeight hW hD
    ‖(Q ∘L H - H ∘L Q) F‖ ≤
      (2*D) * ‖R‖ + (Fintype.card ι : ℝ) *
        ((‖(radialAngularFactor : ℂ)‖ * C * lpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume + 2*D) *
          (B * E)) := by
  intro Q H
  let T := Q ∘L H - H ∘L Q
  obtain ⟨x,hx⟩ := hD.exists
  have hDn : 0 ≤ D := (norm_nonneg _).trans hx
  let b (j : ι) := (radial_coefficient_jets_top (hp j)).mulLeft (hu j)
  let U (j : ι) := (hu j).value.toLp (u j)
  let P (j : ι) := ((b j).diff (axis j)).value.toLp
    (partialD (fun x => p j x * u j x) (axis j))
  let pD (j : ι) := partialD (p j) (axis j)
  have hDm (j : ι) : AEStronglyMeasurable (pD j) volume :=
    (partialD_smooth (m := 0) ((hp j).smooth 1) (axis j)).continuous.aestronglyMeasurable
  have hDb (j : ι) : ∀ᵐ x ∂volume, ‖pD j x‖ ≤ B :=
    .of_forall ((hp j).bound [axis j] (by simp))
  let L (j : ι) := radialSpatialWeight (hDm j) (hDb j) (U j)
  have hLp (j : ι) : ‖L j‖ ≤ B * E :=
    (radialSpatialWeight_norm _ _ _).trans (mul_le_mul_of_nonneg_left (hU j) hB)
  have hProd (j : ι) : ‖(b j).value.toLp (fun x => p j x * u j x)‖ ≤ B * E := by
    have hM : AEStronglyMeasurable (p j) volume := ((hp j).smooth 0).continuous.aestronglyMeasurable
    have hPj : ∀ᵐ x ∂volume, ‖p j x‖ ≤ B := .of_forall ((hp j).bound [] (by simp))
    have he : (b j).value.toLp (fun x => p j x * u j x) = radialSpatialWeight hM hPj (U j) := by
      apply Lp.ext
      filter_upwards [(b j).value.coeFn_toLp, radialSpatialWeight_apply hM hPj (U j),
        (hu j).value.coeFn_toLp] with x hb hm hx
      exact hb.trans (hm.trans (congrArg (p j x * ·) hx)).symm
    rw [he]
    exact (radialSpatialWeight_norm _ _ _).trans (mul_le_mul_of_nonneg_left (hU j) hB)
  let S := ‖(radialAngularFactor : ℂ)‖ * C * lpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume
  have hTp (j : ι) : ‖T (P j)‖ ≤ S * (B * E) :=
    (radial_weight_taper_derivative_bound hχM hχ hEven hC hSymbol hW hD hd hd₁ hdS hdP
      hRep (b j) (axis j)).trans (mul_le_mul_of_nonneg_left (hProd j) (mul_nonneg (mul_nonneg (norm_nonneg _) hC) lpNorm_nonneg))
  have hTl (j : ι) : ‖T (L j)‖ ≤ (2*D) * (B * E) :=
    (radial_taper_mul_commutator_bound hχM hχ hW hD (L j)).trans
      (mul_le_mul_of_nonneg_left (hLp j) (by positivity))
  have he (j : ι) : ⇑(P j - L j) =ᵐ[volume] fun x => p j x * partialD (u j) (axis j) x := by
    filter_upwards [Lp.coeFn_sub (P j) (L j), ((b j).diff (axis j)).value.coeFn_toLp,
      radialSpatialWeight_apply (hDm j) (hDb j) (U j), (hu j).value.coeFn_toLp]
      with x hs hp' hl' hu'
    change P j x = _ at hp'
    change L j x = _ at hl'
    rw [hs, Pi.sub_apply, hp', hl', hu',
      partialD_mul (((hp j).smooth 1).differentiable one_ne_zero x)
        (((hu j).smooth 1).differentiable one_ne_zero x)]
    dsimp only [pD]
    ring
  have hEq : F = R + ∑ j, (P j - L j) := by
    apply Lp.ext
    filter_upwards [hF, Lp.coeFn_add R (∑ j, (P j - L j)),
      Lp.coeFn_finsetSum Finset.univ (fun j => P j - L j), ae_all_iff.mpr he]
      with x hf ha hs he'
    rw [hf, ha, Pi.add_apply, hs, Finset.sum_apply]
    exact congrArg (R x + ·) (Finset.sum_congr rfl (fun j _ => (he' j).symm))
  change ‖T F‖ ≤ (2*D) * ‖R‖ + _ * ((S + 2*D) * (B * E))
  rw [hEq, map_add, map_sum]
  refine (norm_add_le _ _).trans (add_le_add (radial_taper_mul_commutator_bound hχM hχ hW hD R) ?_)
  calc
    _ ≤ ∑ j, ‖T (P j - L j)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, (S + 2*D) * (B * E) := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_sub, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hTp j) (hTl j))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QG.Scalar.Geometry.Dirichlet
