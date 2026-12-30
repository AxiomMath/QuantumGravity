import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCentredWord
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorWordState

/-! The same commuted energy controls pointwise lower jets at the ball centre. -/

noncomputable section
open Metric MeasureTheory Set QG.ScalarModel QG.Geometry
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open ADM Fields Gauge
open private reducedMetric_carrierField from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEquation
open private carrierExteriorField_contDiffOn from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted

set_option maxHeartbeats 4000000 in
/-- Two spatial Sobolev orders turn the order-n energy into a bound on
all jets through n-1, evaluated at the centre in exterior coordinates. -/
theorem exists_carrierExterior_centredWord_of_energy {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∃ a > 0, ∃ C > 0, ∀ (Z : Development) (n : ℕ) (b : CarrierExteriorWord n → ℝ) (t : ℝ) {O : Set QG.ScalarModel.Four},
      IsOpen O → (∀ x, (t,x) ∈ O) →
      (∀ i j, ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) (fun p => Z.1 p i j) O) →
      ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) Z.2 O →
      (∀ x ∈ ball (0 : Space3) r, (Z.1 (t,x)).IsSymm ∧
        ‖fun j => carrierField Z j (t,x)‖ < ε) →
      let E : Function3 := fun x => admWaveSystemEnergy (spatialBlock (Z.1 (t,x)))
        (carrierExteriorCentredWordState Z n b (fun q => blockLapse (Z.1 q))
          (fun q => shiftOf (Z.1 q)) (t,x))
      Continuous E → ∀ A ≥ 0, (∫ x in ball (0 : Space3) r, E x) ≤ a * A ^ 2 →
        ∀ i : CarrierExteriorWord n, i.1.1.val < n →
          ‖carrierExteriorCentredWordField Z n b i (t, (0 : Space3))‖ ≤ C * A := by
  obtain ⟨εC,hεC,a,ha,hCoerce⟩ := exists_carrierExteriorADM_coercive
  obtain ⟨εA,hεA,D,hD,hADM⟩ := exists_carrierExteriorADM_rate_le
  obtain ⟨εN,hεN,hNear⟩ := exists_carrierNearFlat_adm
  obtain ⟨C,hC,hPoint⟩ := exists_carrierExterior_pointwise_of_energy hr
  let ε := min (min εC εA) εN
  let J := 1 + (D + 3 * D)
  have hJ : 0 < J := by dsimp [J]; positivity
  let a' := a / J^2
  have ha' : 0 < a' := by dsimp [a']; positivity
  refine ⟨ε,lt_min (lt_min hεC hεA) hεN,a',ha',C,hC,?_⟩
  intro Z n b t O hO hSlice hM hφ hClose E hE A hA hEnergy i hi
  let h (p : QG.ScalarModel.Four) := spatialBlock (Z.1 p)
  let N (p : QG.ScalarModel.Four) := blockLapse (Z.1 p)
  let V (p : QG.ScalarModel.Four) := shiftOf (Z.1 p)
  let U (p : QG.ScalarModel.Four) := carrierExteriorCentredWordState Z n b N V p
  let z (p : QG.ScalarModel.Four) (j : ReducedComponent) := carrierField Z j p
  let L := List.ofFn i.1.2
  let j := i.2
  have hL : L.length < n := by simpa only [L,List.length_ofFn] using hi
  let f := carrierExteriorCentredWordField Z n b i
  have hDf (k : Index) : d4 f k = d4 (exteriorD4Word L (carrierField Z j)) k :=
    d4_carrierExteriorCentredWordField Z n b i k
  have hF (k : ReducedComponent) := carrierExteriorField_contDiffOn hM hφ k
  have hf : ContDiffOn ℝ 2 f O := by
    apply ContDiffOn.sub _ contDiffOn_const
    exact exteriorD4Word_contDiffOn hO L 2 <|
      (hF j).of_le (by exact_mod_cast (show 2 + L.length ≤ n + 2 by omega))
  have hDiff (x : Space3) : ContDiffAt ℝ 2 f (t,x) := hf.contDiffAt (hO.mem_nhds (hSlice x))
  have hSpatial : ContDiff ℝ 2 (fun x => f (t,x)) := contDiff_iff_contDiffAt.mpr fun x =>
    (hDiff x).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hd (x : Space3) : DifferentiableAt ℝ f (t,x) := (hDiff x).differentiableAt (by decide)
  have hdd (k : Index) (x : Space3) : DifferentiableAt ℝ (d4 f k) (t,x) :=
    ((contDiffOn_d4_of_succ (n := 1) hO hf k).contDiffAt
      (hO.mem_nhds (hSlice x))).differentiableAt one_ne_zero
  have hFlat : flat4.IsSymm := by
    unfold flat4
    exact assemble_symm _ _ _ Matrix.isSymm_one
  have hClose' (x : Space3) (hx : x ∈ ball (0 : Space3) r) :
      (∀ i j : Index, z (t,x) (.inl (i,j)) = z (t,x) (.inl (j,i))) ∧
      0 < N (t,x) ∧ admJetFactor (N (t,x)) (V (t,x)) ≤ J := by
    have hSym := (hClose x hx).1
    have hChart := (hClose x hx).2
    have hSymZ (i j : Index) : z (t,x) (.inl (i,j)) = z (t,x) (.inl (j,i)) :=
      congrArg₂ (· - ·) (hSym.apply i j).symm (hFlat.apply i j).symm
    have hNear' := hNear (z (t,x)) (hChart.trans_le (min_le_right _ _)) hSymZ
    have hNp : 0 < N (t,x) := by
      rw [reducedMetric_carrierField] at hNear'
      exact (by norm_num : (0 : ℝ) < 1/2).trans hNear'.2.1
    have hz : DifferentiableAt ℝ z (t,x) := differentiableAt_pi.mpr fun k =>
      ((hF k).contDiffAt (hO.mem_nhds (hSlice x))).differentiableAt (by positivity)
    have hADM' := hADM hz (hChart.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hNV : ‖(fun i j => (h (t,x))⁻¹ i j,N (t,x),V (t,x))‖ ≤ D := by
      simpa only [Function.comp_apply,carrierExteriorADM,z,reducedMetric_carrierField,h,N,V] using hADM'.2.2.1
    have hNV' : ‖(N (t,x),V (t,x))‖ ≤ D := (norm_snd_le _).trans hNV
    have hN₀ : |N (t,x)| ≤ D := (norm_fst_le (N (t,x),V (t,x))).trans hNV'
    have hV₀ (k : Axis) : |V (t,x) k| ≤ D :=
      (norm_le_pi_norm (V (t,x)) k).trans ((norm_snd_le (N (t,x),V (t,x))).trans hNV')
    have hs : ∑ j, |V (t,x) j| ≤ 3 * D :=
      (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hV₀ j)).trans_eq (by simp [Axis])
    exact ⟨hSymZ,hNp,add_le_add_right (add_le_add hN₀ hs) _⟩
  have hE' (x : Space3) (hx : x ∈ ball (0 : Space3) r) :
      a * ‖U (t,x)‖ ^ 2 ≤ E x := by
    have haU (i : CarrierExteriorWord n) :
        a * ‖U (t,x) i‖ ^ 2 ≤ admWaveEnergyPair (h (t,x)) (U (t,x) i) (U (t,x) i) := by
      simpa only [h,z,reducedMetric_carrierField] using hCoerce (z (t,x))
        ((hClose x hx).2.trans_le ((min_le_left _ _).trans (min_le_left _ _))) (hClose' x hx).1 (U (t,x) i)
    have hEvery (i : CarrierExteriorWord n) : a * ‖U (t,x) i‖ ^ 2 ≤ E x :=
      (haU i).trans (Finset.single_le_sum
        (f := fun k => admWaveEnergyPair (h (t,x)) (U (t,x) k) (U (t,x) k))
        (fun k _ => (by positivity : 0 ≤ a * ‖U (t,x) k‖^2).trans (haU k)) (Finset.mem_univ i))
    have hE₀ : 0 ≤ E x := (by positivity : 0 ≤ a * ‖U (t,x) ⟨⟨0, fun i => Fin.elim0 i⟩, j⟩‖^2).trans (hEvery _)
    have hS (i : CarrierExteriorWord n) : ‖U (t,x) i‖ ≤ Real.sqrt (E x / a) := by
      apply (Real.le_sqrt (norm_nonneg _) (div_nonneg hE₀ ha.le)).mpr
      exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hEvery i)
    have hh : ‖U (t,x)‖ ≤ Real.sqrt (E x / a) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr hS
    have hsq := (Real.le_sqrt (norm_nonneg _) (div_nonneg hE₀ ha.le)).mp hh
    simpa only [mul_comm] using (le_div_iff₀ ha).mp hsq
  have hDom (x : Space3) (hx : x ∈ ball (0 : Space3) r) {s : ℝ}
      (hs : ‖s‖ ≤ J * ‖U (t,x)‖) : a' * ‖s‖ ^ 2 ≤ E x := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hs 2
    dsimp only [a']
    calc
      _ ≤ a / J^2 * (J * ‖U (t,x)‖)^2 :=
        mul_le_mul_of_nonneg_left hp (div_nonneg ha.le (sq_nonneg _))
      _ = a * ‖U (t,x)‖^2 := by field_simp
      _ ≤ _ := hE' x hx
  have hJet (x : Space3) (hx : x ∈ ball (0 : Space3) r) (W : List Index)
      (hW : W ≠ []) (hLen : W.length ≤ n+1) :
      ‖exteriorD4Word W (carrierField Z j) (t,x)‖ ≤ J * ‖U (t,x)‖ :=
    (carrierExteriorCentredWordState_rate (hClose' x hx).2.1.ne' b j W hLen hW).trans
      (mul_le_mul_of_nonneg_right (hClose' x hx).2.2 (norm_nonneg _))
  refine hPoint _ E hSpatial hE ha' hA (fun x hx => ⟨?_,?_,?_⟩) hEnergy
  · refine hDom x hx ?_
    change ‖(U (t,x) i).2.2‖ ≤ _
    have hVal := ((norm_snd_le (U (t,x) i).2).trans (norm_snd_le (U (t,x) i))).trans
      (norm_le_pi_norm (U (t,x)) i)
    exact hVal.trans (le_mul_of_one_le_left (norm_nonneg _) (by dsimp [J]; linarith))
  · intro k
    rw [← d4_space (hd x), hDf]
    exact hDom x hx (hJet x hx (k.succ :: L) (by simp) (by simp only [List.length_cons]; omega))
  · intro k l
    have he : partialD (fun y => f (t,y)) k = fun y => d4 f k.succ (t,y) :=
      funext fun y => (d4_space (hd y) k).symm
    rw [he,← d4_space (hdd k.succ x), hDf]
    exact hDom x hx (hJet x hx (l.succ :: k.succ :: L) (by simp) (by simp only [List.length_cons]; omega))

set_option maxHeartbeats 4000000 in
/-- Two spatial Sobolev orders turn the order-n energy into a bound on
all jets through n-1, evaluated at the centre in exterior coordinates. -/
theorem exists_carrierExterior_word_of_energy {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∃ a > 0, ∃ C > 0, ∀ (Z : Development) (n : ℕ) (t : ℝ) {O : Set QG.ScalarModel.Four},
      IsOpen O → (∀ x, (t,x) ∈ O) →
      (∀ i j, ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) (fun p => Z.1 p i j) O) →
      ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) Z.2 O →
      (∀ x ∈ ball (0 : Space3) r, (Z.1 (t,x)).IsSymm ∧
        ‖fun j => carrierField Z j (t,x)‖ < ε) →
      let E : Function3 := fun x => admWaveSystemEnergy (spatialBlock (Z.1 (t,x)))
        (carrierExteriorWordState Z n (fun q => blockLapse (Z.1 q))
          (fun q => shiftOf (Z.1 q)) (t,x))
      Continuous E → ∀ A ≥ 0, (∫ x in ball (0 : Space3) r, E x) ≤ a * A ^ 2 →
        ∀ j (L : List Index), L.length < n →
          ‖exteriorD4Word L (carrierField Z j) (t, (0 : Space3))‖ ≤ C * A := by
  obtain ⟨ε,hε,a,ha,C,hC,hRead⟩ := exists_carrierExterior_centredWord_of_energy hr
  refine ⟨ε,hε,a,ha,C,hC,?_⟩
  intro Z n t O hO hSlice hg hφ hClose E hE A hA hEnergy j L hL
  let i : CarrierExteriorWord n := (⟨⟨L.length,by omega⟩,L.get⟩,j)
  have h : ‖carrierExteriorCentredWordField Z n 0 i (t, (0 : Space3))‖ ≤ C * A := by
    apply hRead Z n 0 t hO hSlice hg hφ hClose
    · simpa only [carrierExteriorCentredWordState_zero] using hE
    · exact hA
    · simpa only [carrierExteriorCentredWordState_zero] using hEnergy
    · exact hL
  simpa only [carrierExteriorCentredWordField_zero,carrierExteriorWordField,i,List.ofFn_get] using h

end QG.Scalar.Geometry.AuxiliaryPrice
