import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePhaseRate
import QG.Scalar.Geometry.Radial.Evolution.RadialFreeEnergyJets
import QG.Scalar.Geometry.Radial.Regularity.RadialHighFrequency
import QG.Scalar.Geometry.Flow.ReadingExtend

/-! The one-order bound of the selected projected ADM generator in (X_6). -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

open private radial_memLp_mul_of_sup from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix
open private strong_readout_eq from QG.Scalar.Geometry.Radial.Evolution.RadialLinearPhaseTime
open private radial_energyCutoff_smooth from QG.Scalar.Geometry.Radial.Regularity.RadialHighFrequency

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem radial_raw_slot_spatial_price {w : Amp} (hw : SmoothEnergy w)
    (j : RadialEnergySlotSix) (k : Axis) :
    MemLp (partialD (rawRadialProfileSix w j) k) 2 volume ∧
      lpNorm (partialD (rawRadialProfileSix w j) k) 2 volume ≤ 2 * xNorm 7 w := by
  rcases j with ⟨⟨⟨n,l⟩,c⟩,b⟩
  have hn : n.val ≤ 6 := Nat.le_of_lt_succ n.isLt
  cases b with
  | none =>
    change MemLp (spatialDerivative (velocity w c) (k :: List.ofFn l)) 2 volume ∧
      lpNorm (spatialDerivative (velocity w c) (k :: List.ofFn l)) 2 volume ≤ _
    apply radial_velocity_word_l2 (m := 7) _ _ hw c
    simpa only [List.length_cons, List.length_ofFn] using Nat.succ_le_succ hn
  | some a =>
    let word := (k :: List.ofFn l) ++ [a]
    have h₁ : 1 ≤ word.length := by simp [word]
    have h₂ : word.length ≤ 7 + 1 := by
      simp only [word, List.length_append, List.length_cons, List.length_ofFn, List.length_nil]
      omega
    simpa only [word, rawRadialProfileSix, spatialDerivative, List.foldr_append,
      List.foldr_cons, List.foldr_nil] using radial_position_word_l2 word h₁ h₂ hw c

private theorem radial_raw_coefficients_bounded (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ K, ∀ k i j,
      Continuous (fun x => radialRawPrincipalSix A t k x i j) ∧
      ∀ x, ‖radialRawPrincipalSix A t k x i j‖ ≤ M := by
  obtain ⟨m, hm, M, hM, hMargins⟩ := radial_principal_weight_margins_on_compact A hK
  obtain ⟨B, hB, _, _, hPrincipal⟩ := radial_principal_coefficients_on_compact A hK
  obtain ⟨C, _, hJets⟩ := radial_principal_coefficient_jets_on_compact A hK
  refine ⟨max B M, hB.trans (le_max_left _ _), fun t ht k i j => ?_⟩
  by_cases hb : i.1 = j.1
  · by_cases hj : i.2 = j.2
    · have h := hPrincipal t ht k i j
      simp only [radialSymmetricPrincipalSix, hb, hj, ite_true] at h
      simpa only [radialRawPrincipalSix, hb, hj, ite_true] using
        ⟨h.1.continuous, fun x => (h.2.1 x).trans (le_max_left B M)⟩
    · by_cases hc : (i.2 = none ∧ j.2 = some k) ∨ (j.2 = none ∧ i.2 = some k)
      · simp only [radialRawPrincipalSix, hb, hj, hc, ite_true, ite_false]
        refine ⟨(((hJets t ht).2 j.1.2 j.2).smooth 1).continuous, fun x => ?_⟩
        have h := hMargins t ht x j.1.2 j.2
        rw [Real.norm_of_nonneg (hm.le.trans h.1)]
        exact h.2.trans (le_max_right B M)
      · simp [radialRawPrincipalSix, hb, hj, hc, continuous_const, hB.trans (le_max_left B M)]
  · simp [radialRawPrincipalSix, hb, continuous_const, hB.trans (le_max_left B M)]

/-- Any smooth Fourier realization of the four literal differentiated
ADM rows loses only one free energy order. The compact-date constant
works for arbitrary free directions and uses spatial Lebesgue measure. -/
theorem radial_affine_generator_orderSix_loss_one (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ {w v : Amp}, SmoothEnergy w → SmoothEnergy v →
      RadialAffinePhaseRate A t w (coordinates 6 v) →
      xNorm 6 v ≤ C * xNorm 7 w := by
  obtain ⟨D, hD, hDirections⟩ := radial_selected_direction_on_compact A hK
  obtain ⟨B, hB, hRaw⟩ := radial_linear_raw_remainder (A := A) hK hD
  obtain ⟨M, hM, hCoeff⟩ := radial_raw_coefficients_bounded A hK
  let d := (Fintype.card RadialEnergySlotSix : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let c := B + (Fintype.card Axis : ℝ) * d * (2*M)
  have hc : 0 ≤ c := add_nonneg hB (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (mul_nonneg (by norm_num) hM))
  refine ⟨Real.sqrt (10*d) * c, mul_nonneg (Real.sqrt_nonneg _) hc, fun t ht w v hw hv hRate => ?_⟩
  obtain ⟨r, hr, hrw⟩ := hDirections t ht w hw
  have hSel : RadialSelectedPhaseRate r (coordinates 6 v) := by
    exact (radial_selected_phase_rate_iff_affine r _).mpr (by simpa only [hr, hrw] using hRate)
  have h₂ : 1 ≤ (2 : ENNReal) := by norm_num
  have hW : xNorm 6 w ≤ xNorm 7 w := (lower_X (by decide : 6 ≤ 7) (hw 7)).2
  have hSlot (i : RadialEnergySlotSix) :
      lpNorm (rawRadialProfileSix v i) 2 volume ≤ c * xNorm 7 w := by
    obtain ⟨R, hR, he⟩ := hRaw r (coordinates 6 v) hSel i
    simp only [hr, hrw, SelectedScalarDirection.weight] at hR he
    let f (k : Axis) (j : RadialEnergySlotSix) (x : Space3) :=
      radialRawPrincipalSix A t k x i j * partialD (rawRadialProfileSix w j) k x
    have hf (k : Axis) (j : RadialEnergySlotSix) : MemLp (f k j) 2 volume ∧
        lpNorm (f k j) 2 volume ≤ (2*M) * xNorm 7 w := by
      have h := radial_raw_slot_spatial_price hw j k
      have hp := radial_memLp_mul_of_sup (hCoeff t ht k i j).1 h.1 hM (hCoeff t ht k i j).2 h.2
      exact ⟨hp.1, hp.2.trans_eq (by ring)⟩
    let F (k : Axis) : Function3 := ∑ j, f k j
    have hF (k : Axis) : MemLp (F k) 2 volume :=
      memLp_finsetSum' (f := f k) Finset.univ (fun j _ => (hf k j).1)
    have hFM (k : Axis) : lpNorm (F k) 2 volume ≤ d * ((2*M) * xNorm 7 w) := by
      refine (lpNorm_sum_le (s := Finset.univ) (f := f k) (fun j _ => (hf k j).1) h₂).trans ?_
      exact (Finset.sum_le_sum fun j _ => (hf k j).2).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    have hEq : rawRadialProfileSix v i =ᵐ[volume] (fun x => R x + ∑ k, F k x) :=
      (radial_raw_profile_six_clm_ae hv i).symm.trans (by
        rw [strong_readout_eq]
        simpa only [F, Finset.sum_apply, f] using he)
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hEq, toReal_eLpNorm]
    have hR' : lpNorm (⇑R) 2 volume ≤ B * xNorm 7 w := by
      rw [← toReal_eLpNorm, ← Lp.norm_def]
      exact hR.trans (mul_le_mul_of_nonneg_left hW hB)
    calc
      _ ≤ lpNorm (⇑R) 2 volume + lpNorm (fun x => ∑ k, F k x) 2 volume :=
        lpNorm_add_le (g := fun x => ∑ k, F k x) (Lp.memLp R) h₂
      _ ≤ B * xNorm 7 w + (Fintype.card Axis : ℝ) * (d * ((2*M) * xNorm 7 w)) := by
        apply add_le_add hR'
        refine (lpNorm_sum_le (s := Finset.univ) (f := F) (fun k _ => hF k) h₂).trans ?_
        exact (Finset.sum_le_sum fun k _ => hFM k).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
      _ = c * xNorm 7 w := by dsimp only [c]; ring
  have hSum : (∑ i : RadialEnergySlotSix, lpNorm (rawRadialProfileSix v i) 2 volume ^ 2) ≤
      d * (c * xNorm 7 w)^2 :=
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ lpNorm_nonneg (hSlot i) 2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hBound : (2 / 20 : ℝ) * xNorm 6 v ^ 2 ≤ d * (c * xNorm 7 w)^2 :=
    (radial_raw_energy_six_comparison hv).1.trans hSum
  apply (sq_le_sq₀ (xNorm_nonneg _ _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (10 * d)) hc) (xNorm_nonneg _ _))).mp
  rw [mul_assoc, mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hd)]
  linarith only [hBound]

private def generatorCoreCoordinates (m : ℕ) : smoothEnergies →ₗ[ℝ] freeSpace where
  toFun w := ⟨coordinates m w, coordinates_mem_freeSpace_of_order (w.property m)⟩
  map_add' v w := Subtype.ext (coordinates_add (v.property m) (w.property m))
  map_smul' a w := Subtype.ext (coordinates_smul a (w.property m))

private theorem dense_generatorCoreCoordinates (m : ℕ) :
    DenseRange (generatorCoreCoordinates m) := by
  intro u
  obtain ⟨v, hv, h₂⟩ := freeSpace_realize_order 2 u.property
  obtain ⟨w, hw, hm⟩ := freeSpace_realize_order m u.property
  let z (n : ℕ) : smoothEnergies :=
    ⟨energyCutoff n w, radial_energyCutoff_smooth (lower_X (Nat.zero_le m) hw).1 n⟩
  have hcut (n : ℕ) : coordinates m (z n) = coordinates 2 (energyCutoff n v) := by
    change coordinates m (energyCutoff n w) = _
    rw [← cutP_apply n hw, ← cutP_apply n hv, hm, h₂]
  apply mem_closure_of_tendsto (f := fun n => generatorCoreCoordinates m (z n))
    (b := atTop) ?_ (Eventually.of_forall fun n => Set.mem_range_self (z n))
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n => coordinates m (z n)) atTop (𝓝 (u : Phase))
  simp_rw [hcut]
  exact h₂ ▸ coordinates_cutoff_tendsto hv

/-- The compact-date order-six loss-one bound supplies the corresponding
completed operator on phase coordinates for the selected linear
realization of the literal projected ADM rates. -/
theorem radial_affine_generator_orderSix_operator (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (L : ℝ → smoothEnergies →ₗ[ℝ] smoothEnergies)
    (hRate : ∀ t ∈ K, ∀ w : smoothEnergies,
      RadialAffinePhaseRate A t w (coordinates 6 (L t w))) :
    ∃ C ≥ (0 : ℝ), ∃ B : ℝ → Phase →L[ℝ] Phase,
      ∀ t ∈ K, ‖B t‖ ≤ C ∧ ∀ w : smoothEnergies,
        B t (coordinates 7 w) = coordinates 6 (L t w) := by
  obtain ⟨D,hD,hLoss⟩ := radial_affine_generator_orderSix_loss_one A hK
  let N := Real.sqrt (Fintype.card Component)
  let C := D * N
  have hC : 0 ≤ C := mul_nonneg hD (Real.sqrt_nonneg _)
  let j := generatorCoreCoordinates 7
  have hj : DenseRange j := dense_generatorCoreCoordinates 7
  let e (t : ℝ) : smoothEnergies →ₗ[ℝ] Phase :=
    freeSpace.subtype.comp ((generatorCoreCoordinates 6).comp (L t))
  have hBound (t : ℝ) (ht : t ∈ K) (w : smoothEnergies) : ‖e t w‖ ≤ C * ‖j w‖ := by
    change ‖coordinates 6 (L t w)‖ ≤ C * ‖coordinates 7 w‖
    calc
      _ ≤ xNorm 6 (L t w) := coordinates_norm_le_xNorm ((L t w).property 6)
      _ ≤ D * xNorm 7 w := hLoss t ht w.property (L t w).property (hRate t ht w)
      _ ≤ C * ‖coordinates 7 w‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (xNorm_le_coordinates (w.property 7)) hD
  let B (t : ℝ) : Phase →L[ℝ] Phase := (e t).extendOfNorm j ∘L projectToFree
  refine ⟨C * ‖projectToFree‖, mul_nonneg hC projectToFree.opNorm_nonneg, B, fun t ht => ⟨?_,?_⟩⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right
        (LinearMap.opNorm_extendOfNorm_le hj hC (hBound t ht)) projectToFree.opNorm_nonneg)
  · intro w
    have hp : projectToFree (coordinates 7 w) = j w :=
      Subtype.ext (freeProjection_eq_of_mem (coordinates_mem_freeSpace_of_order (w.property 7)))
    change (e t).extendOfNorm j (projectToFree (coordinates 7 w)) = _
    rw [hp, LinearMap.extendOfNorm_eq hj ⟨C, hBound t ht⟩]
    rfl

end QG.Scalar.Geometry.Dirichlet
