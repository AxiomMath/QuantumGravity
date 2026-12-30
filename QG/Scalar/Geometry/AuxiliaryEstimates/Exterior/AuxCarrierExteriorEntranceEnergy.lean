import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorADMChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCentredWord
import QG.Scalar.Fields.Slices.ADMSystemEnergy

/-! Upper bound on the same commuted ADM energy from the exterior entrance jets. -/

noncomputable section
open Matrix QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open ADM Fields Gauge
open private reducedMetric_carrierField from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEquation

/-- A coordinate price on every entrance derivative through `n+1` bounds
all order-`n` ADM wave blocks, including the normal rates. -/
theorem exists_carrierExterior_energy_le_of_words_uniform :
    ∃ ε > 0, ∀ n : ℕ, ∃ K ≥ 0, ∀ (Z : Development) (b : CarrierExteriorWord n → ℝ) (p : Four) {D : ℝ}, 0 ≤ D →
      DifferentiableAt ℝ (fun q j => carrierField Z j q) p →
      (Z.1 p).IsSymm → ‖fun j => carrierField Z j p‖ < ε →
      (∀ i, ‖carrierExteriorCentredWordField Z n b i p‖ ≤ D) →
      (∀ j (L : List Index), L ≠ [] → L.length ≤ n + 1 → ‖exteriorD4Word L (carrierField Z j) p‖ ≤ D) →
      admWaveSystemEnergy (spatialBlock (Z.1 p)) (carrierExteriorCentredWordState Z n b
        (fun q => blockLapse (Z.1 q)) (fun q => shiftOf (Z.1 q)) p) ≤ K * D ^ 2 := by
  obtain ⟨ε₀,hε₀,A,hA,hCoeff⟩ := exists_carrierExteriorADM_rate_le
  obtain ⟨ε₁,hε₁,hNear⟩ := exists_carrierNearFlat_adm
  refine ⟨min ε₀ ε₁,lt_min hε₀ hε₁,?_⟩
  intro n
  let J := 2 * (1 + 3 * A)
  let K := (Fintype.card (CarrierExteriorWord n) : ℝ) * (2 + 9 * A) * J ^ 2
  have hJ : 1 ≤ J := by dsimp [J]; linarith
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro Z b p D hD hDiff hSym hSmall hValue hJet
  let z (q : Four) (j : ReducedComponent) := carrierField Z j q
  let h := spatialBlock (Z.1 p)
  let N (q : Four) := blockLapse (Z.1 q)
  let V (q : Four) := shiftOf (Z.1 q)
  let U := carrierExteriorCentredWordState Z n b N V p
  have hFlat : flat4.IsSymm := by
    unfold flat4
    exact assemble_symm _ _ _ Matrix.isSymm_one
  have he (i j : Index) : z p (.inl (i,j)) = z p (.inl (j,i)) :=
    congrArg₂ (· - ·) ((hSym.apply i j).symm) (hFlat.apply i j).symm
  have hN : 1 / 2 < N p := by
    have hChart := hNear (z p) (hSmall.trans_le (min_le_right ..)) he
    simpa only [z,N,reducedMetric_carrierField] using hChart.2.1
  have hA' : ‖(fun i j => h⁻¹ i j,N p,V p)‖ ≤ A := by
    simpa only [z,h,N,V,reducedMetric_carrierField,carrierExteriorADM,Function.comp_apply] using
      (hCoeff hDiff (hSmall.trans_le (min_le_left ..))).2.2.1
  have hV (k : Axis) : |V p k| ≤ A :=
    (norm_le_pi_norm (V p) k).trans ((norm_snd_le (N p,V p)).trans ((norm_snd_le _).trans hA'))
  have hInv (i j : Axis) : |h⁻¹ i j| ≤ A :=
    (norm_le_pi_norm ((fun i j => h⁻¹ i j) i) j).trans
      ((norm_le_pi_norm (fun i j => h⁻¹ i j) i).trans ((norm_fst_le _).trans hA'))
  have hU (i : CarrierExteriorWord n) : ‖U i‖ ≤ J * D := by
    let f := carrierExteriorCentredWordField Z n b i
    have hLen : (List.ofFn i.1.2).length ≤ n := by
      simpa only [List.length_ofFn] using Nat.le_of_lt_succ i.1.1.isLt
    have hf : ‖f p‖ ≤ D := hValue i
    have hfD (k : Index) : ‖d4 f k p‖ ≤ D := by
      change ‖d4 (carrierExteriorCentredWordField Z n b i) k p‖ ≤ D
      rw [d4_carrierExteriorCentredWordField]
      exact hJet _ (k :: List.ofFn i.1.2) (by simp) (by simp only [List.length_cons]; omega)
    have hSum : |∑ k, V p k * d4 f k.succ p| ≤ 3 * A * D := by
      calc
        _ ≤ ∑ k, |V p k * d4 f k.succ p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Axis, A * D := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, ← Real.norm_eq_abs (d4 f k.succ p)]
          exact mul_le_mul (hV k) (hfD _) (by positivity) hA
        _ = _ := by simp [Axis,mul_assoc]
    have hNormal : ‖admUnitNormalD N V f p‖ ≤ J * D := by
      rw [admUnitNormalD,Real.norm_eq_abs,abs_div,abs_of_pos (by linarith : 0 < N p)]
      apply (div_le_iff₀ (by linarith : 0 < N p)).mpr
      calc
        _ ≤ |d4 f 0 p| + |∑ k, V p k * d4 f k.succ p| := abs_sub _ _
        _ ≤ D + 3 * A * D := add_le_add (by simpa only [Real.norm_eq_abs] using hfD 0) hSum
        _ ≤ J * D * N p := by
          dsimp [J]
          nlinarith only [mul_nonneg (show 0 ≤ (1 + 3 * A) * D by positivity) (show 0 ≤ N p - 1/2 by linarith)]
    have hD' : D ≤ J * D := le_mul_of_one_le_left hD hJ
    change ‖(admUnitNormalD N V f p,(fun k : Axis => d4 f k.succ p),f p)‖ ≤ J * D
    rw [Prod.norm_def,max_le_iff,Prod.norm_def,max_le_iff]
    exact ⟨hNormal,(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => (hfD k.succ).trans hD',hf.trans hD'⟩
  have hPair (i : CarrierExteriorWord n) : admWaveEnergyPair h (U i) (U i) ≤ (2 + 9 * A) * (J*D)^2 := by
    let W := U i
    have hW₁ : |W.1| ≤ J * D := by
      rw [← Real.norm_eq_abs]
      exact (norm_fst_le W).trans (hU i)
    have hW₂ (k : Axis) : |W.2.1 k| ≤ J * D := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm W.2.1 k).trans ((norm_fst_le W.2).trans ((norm_snd_le W).trans (hU i)))
    have hW₃ : |W.2.2| ≤ J * D := by
      rw [← Real.norm_eq_abs]
      exact (norm_snd_le W.2).trans ((norm_snd_le W).trans (hU i))
    have hSq₁ : W.1 * W.1 ≤ (J*D)^2 := by nlinarith only [sq_nonneg W.1,(sq_le_sq.mpr (hW₁.trans_eq (abs_of_nonneg (by positivity : 0 ≤ J*D)).symm))]
    have hSq₃ : W.2.2 * W.2.2 ≤ (J*D)^2 := by nlinarith only [sq_nonneg W.2.2,(sq_le_sq.mpr (hW₃.trans_eq (abs_of_nonneg (by positivity : 0 ≤ J*D)).symm))]
    have hSpatial : admSpatialPair h⁻¹ W.2.1 W.2.1 ≤ 9 * A * (J*D)^2 := by
      unfold admSpatialPair dotProduct Matrix.mulVec
      simp only [dotProduct,Finset.mul_sum]
      calc
        _ ≤ ∑ k : Axis, ∑ l : Axis, |W.2.1 k * (h⁻¹ k l * W.2.1 l)| :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => le_abs_self _
        _ ≤ ∑ _ : Axis, ∑ _ : Axis, J*D * (A * (J*D)) := by
          apply Finset.sum_le_sum
          intro k _
          apply Finset.sum_le_sum
          intro l _
          simp only [abs_mul]
          exact mul_le_mul (hW₂ k) (mul_le_mul (hInv k l) (hW₂ l) (by positivity) hA)
            (by positivity) (by positivity)
        _ = _ := by simp [Axis]; ring
    change W.1 * W.1 + admSpatialPair h⁻¹ W.2.1 W.2.1 + W.2.2 * W.2.2 ≤ _
    calc
      _ ≤ (J*D)^2 + 9 * A * (J*D)^2 + (J*D)^2 := add_le_add (add_le_add hSq₁ hSpatial) hSq₃
      _ = _ := by ring
  change admWaveSystemEnergy h U ≤ K * D ^ 2
  unfold admWaveSystemEnergy
  calc
    _ ≤ ∑ _ : CarrierExteriorWord n, (2 + 9 * A) * (J*D)^2 := Finset.sum_le_sum fun i _ => hPair i
    _ = _ := by simp [K]; ring

theorem exists_carrierExterior_energy_le_of_words (n : ℕ) :
    ∃ ε > 0, ∃ K ≥ 0, ∀ (Z : Development) (b : CarrierExteriorWord n → ℝ) (p : Four) {D : ℝ}, 0 ≤ D →
      DifferentiableAt ℝ (fun q j => carrierField Z j q) p →
      (Z.1 p).IsSymm → ‖fun j => carrierField Z j p‖ < ε →
      (∀ i, ‖carrierExteriorCentredWordField Z n b i p‖ ≤ D) →
      (∀ j (L : List Index), L ≠ [] → L.length ≤ n + 1 → ‖exteriorD4Word L (carrierField Z j) p‖ ≤ D) →
      admWaveSystemEnergy (spatialBlock (Z.1 p)) (carrierExteriorCentredWordState Z n b
        (fun q => blockLapse (Z.1 q)) (fun q => shiftOf (Z.1 q)) p) ≤ K * D ^ 2 := by
  obtain ⟨ε,hε,h⟩ := exists_carrierExterior_energy_le_of_words_uniform
  exact ⟨ε,hε,h n⟩

end QG.Scalar.Geometry.AuxiliaryPrice
