import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalBoseMenu

/-! Short-flight exterior bounds for the merged screened bank of the physical Bose menu. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Scalar.Laboratory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingBoseLocalization

open PressureFillingBinAggregation (FullIndex binPart binPart_apply mergeAmplitude
  mergeAmplitude_apply mergeAmplitude_pair)
open PressureFillingBinMenu (MenuIndex balancedOccupation)
open PressureFillingOccupationLocalization (column menuVector_eq_column screenedBank screenedBank_basis)
open PressureFillingOneParticle (screened embed embed_flight physicalAmp physicalAmp_pair
  screenedFlight spatialRead spatialRead_embed)
open PressureFillingPairAmplitude (bankCoordinates bankCoordinates_basis)
open PressureFillingPhysicalBoseMenu
open PressureFillingSemiclassical (exteriorProjection)
open PressureFillingWeylHilbert (ComponentSpace)
open private norm_sq_binPart from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingBinAggregation
open private chart_pos bankLift bankLift_eq from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalBoseMenu

variable {c : Constants} {x : Realized c} {b ξ K A lower upper entropy : ℝ}
  {z g : ℝ → ℝ} {hA : 0 < A}
  {D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy}
  {τ ρ M : Fin D.size → ℝ} {C : Fin D.size → ℕ → ℝ}
  (B : ∀ i, OneDatePhysicalPairedBin x b (D.lo i) (D.hi i) ξ K A (τ i) (ρ i) (M i) (C i) hA)

private abbrev BankIndex (i : Fin D.size) := BankMode B i ⊕ BankMode B i

private def index : (Σ i, BankIndex B i) ≃ FullIndex (BankMode B) :=
  Equiv.sigmaSumDistrib (BankMode B) (BankMode B)

private def localBank (i : Fin D.size) : EuclideanSpace ℂ (BankIndex B i) →ₗᵢ[ℂ] screened :=
  (bankLift B i).comp (@bankCoordinates (B i).H (B i).finite)

private def mode (j : FullIndex (BankMode B)) : screened :=
  let p := (index B).symm j
  localBank B p.1 (EuclideanSpace.basisFun (BankIndex B p.1) ℂ p.2)

private theorem mode_index (i : Fin D.size) (j : BankIndex B i) :
    mode B (index B ⟨i, j⟩) = localBank B i (EuclideanSpace.basisFun (BankIndex B i) ℂ j) := by
  unfold mode
  rw [(index B).symm_apply_apply]

private theorem mode_amplitude (j : FullIndex (BankMode B)) :
    physicalAmp (A * c.length) (mode B j) = mergeAmplitude (physicalAmplitude B) j := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (index B).surjective j
  change physicalAmp (A * c.length) (mode B (index B ⟨i, k⟩)) =
    mergeAmplitude (physicalAmplitude B) (Equiv.sigmaSumDistrib (BankMode B) (BankMode B) ⟨i, k⟩)
  rw [mode_index, mergeAmplitude_apply]
  let : FiniteDimensional ℂ (B i).H.E := (B i).finite
  change physicalAmp (A * c.length)
    (bankLift B i (bankCoordinates (B i).H (EuclideanSpace.basisFun (BankIndex B i) ℂ k))) = _
  rw [bankCoordinates_basis]
  rfl

private theorem mode_orthonormal (hK : 0 < K) : Orthonormal ℂ (mode B) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  change ⟪(mode B i : ComponentSpace Component), (mode B j : ComponentSpace Component)⟫_ℂ = _
  rw [← physicalAmp_pair (chart_pos c hA), mode_amplitude, mode_amplitude]
  exact mergeAmplitude_pair (radialBands D K A) (radialBands_disjoint hK hA)
    (physicalAmplitude B) (physicalAmplitude_pair B) (physicalAmplitude_band B) i j

/-- The isometric screened synthesis of both signs of every attained radial bin. -/
def fullBank (hK : 0 < K) : EuclideanSpace ℂ (FullIndex (BankMode B)) →ₗᵢ[ℂ] screened :=
  screenedBank (mode B) (mode_orthonormal B hK)

theorem fullBank_amplitude (hK : 0 < K) (j : FullIndex (BankMode B)) :
    mergeAmplitude (physicalAmplitude B) j = physicalAmp (A * c.length)
      (fullBank B hK (EuclideanSpace.basisFun (FullIndex (BankMode B)) ℂ j)) := by
  rw [fullBank, screenedBank_basis, mode_amplitude]

/-- Occupation synthesis uses the exact same attained modes as the original physical menu. -/
theorem physicalMenu_eq_column (hK : 0 < K)
    (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ Module.finrank ℂ (B i).H.E)
    (p : MenuIndex (LocalChoice D ξ K)) :
    physicalMenu B hK hFloor p = column x (chart_pos c hA) (fullBank B hK)
      (balancedOccupation (localOccupation D _ hFloor) p) := by
  exact menuVector_eq_column x (chart_pos c hA) (radialBands D K A) (radialBands_disjoint hK hA)
    (physicalAmplitude B) (physicalAmplitude_valid B) (physicalAmplitude_pair B)
    (physicalAmplitude_band B) (localOccupation D _ hFloor) (fullBank B hK)
    (fun j => Filter.EventuallyEq.of_eq (fullBank_amplitude B hK j)) p

private theorem fullBank_sum (hK : 0 < K) (u : EuclideanSpace ℂ (FullIndex (BankMode B))) :
    fullBank B hK u = ∑ i, localBank B i (binPart (index B) u i) := by
  let basis := EuclideanSpace.basisFun (FullIndex (BankMode B)) ℂ
  calc
    fullBank B hK u = ∑ j, u j • mode B j := by
      conv_lhs => rw [← basis.sum_repr u, map_sum]
      simp only [basis, EuclideanSpace.basisFun_repr, map_smul, fullBank, screenedBank_basis]
    _ = ∑ i, localBank B i (binPart (index B) u i) := by
      rw [← (index B).sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      let binBasis := EuclideanSpace.basisFun (BankIndex B i) ℂ
      conv_rhs => rw [← binBasis.sum_repr (binPart (index B) u i), map_sum]
      simp only [mode_index, binBasis, EuclideanSpace.basisFun_repr, binPart_apply, map_smul]

private theorem spatialRead_flight_sum {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    (hh : 0 < c.hbar) (t : ℝ) (v : ι → screened) (j : Component) :
    spatialRead x a (x.F.free (a * t) (embed x ha (∑ i, v i))) j =
      ∑ i, spatialRead x a (x.F.free (a * t) (embed x ha (v i))) j := by
  have hs : screenedFlight t (∑ i, v i) = ∑ i, screenedFlight t (v i) := by
    apply (embed x ha).injective
    rw [embed_flight x ha hh, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (embed_flight x ha hh t (v i)).symm
  simp only [← embed_flight x ha hh, spatialRead_embed, hs, Submodule.coe_sum, WithLp.ofLp_sum,
    Finset.sum_apply]

/-- The finite design admits a positive common short-flight time, even when
the per-bin bounds were supplied with different positive collars. -/
theorem exists_flight_radius (hτ : ∀ i, 0 < τ i) :
    ∃ t₀ > 0, ∀ i, t₀ ≤ τ i := by
  suffices h : ∀ s : Finset (Fin D.size), ∃ t₀ > 0, ∀ i ∈ s, t₀ ≤ τ i by
    obtain ⟨t₀, ht₀, ht⟩ := h Finset.univ
    exact ⟨t₀, ht₀, fun i => ht i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t₀, ht₀, ht⟩ := ih
    refine ⟨min (τ i) t₀, lt_min (hτ i) ht₀, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ht j hj)

/-- The same physical exterior bound holds on the whole merged bank for
common short times. The sum of rate constants depends on the finite design
and the requested power, independently of the growing number of modes. -/
theorem fullBank_short_flight (hK : 0 < K) (hh : 0 < c.hbar) (N : ℕ)
    (hC : ∀ i, 0 ≤ C i N) {t : ℝ} (ht : ∀ i, |t| ≤ τ i)
    (u : EuclideanSpace ℂ (FullIndex (BankMode B))) (j : Component) :
    ‖exteriorProjection b (spatialRead x (A * c.length)
      (x.F.free ((A * c.length) * t) (embed x (chart_pos c hA) (fullBank B hK u))) j)‖ ≤
      ((∑ i, C i N) * (K ^ N)⁻¹) * ‖u‖ := by
  rw [fullBank_sum, spatialRead_flight_sum (chart_pos c hA) hh, map_sum]
  calc
    _ ≤ ∑ i, ‖exteriorProjection b (spatialRead x (A * c.length)
      (x.F.free ((A * c.length) * t) (embed x (chart_pos c hA)
        (localBank B i (binPart (index B) u i)))) j)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (C i N * (K ^ N)⁻¹) * ‖u‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      let v := @bankCoordinates (B i).H (B i).finite (binPart (index B) u i)
      change ‖exteriorProjection b (spatialRead x (A * c.length)
        (x.F.free ((A * c.length) * t) (embed x (chart_pos c hA) (bankLift B i v))) j)‖ ≤ _
      rw [bankLift_eq]
      refine ((B i).exterior N t (ht i) v j).trans ?_
      rw [(B i).install.norm_map, LinearIsometry.norm_map]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hC i) (inv_nonneg.mpr (pow_nonneg hK.le _)))
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sq_binPart (index B) u]
      exact Finset.single_le_sum (f := fun k => ‖binPart (index B) u k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    _ = _ := by simp only [Finset.sum_mul]

end QG.Scalar.Binding.PressureFillingBoseLocalization
