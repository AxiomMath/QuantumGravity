import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCauchyWords
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpace
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierSharpADM
import QG.Canonical.GlobalSlab

/-! Global prices on the actual glued Einstein–scalar carrier. -/

noncomputable section
open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped Topology ENNReal Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Canonical.Energy QG.Scalar.Geometry.ADM

open private tendsto_weakScale_power from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

open private one_le_auxModeWeight from QG.Canonical.ModePrice

/-- The same eight densities work when the order is lowered or the
cost is enlarged. -/
theorem auxPrice_mono {Q a b : ℝ} {s t : ℕ} {A : ℝ → Aux}
    (h : auxPrice Q t A a) (hst : s ≤ t) (hab : a ≤ b) : auxPrice Q s A b := by
  intro j hj
  obtain ⟨f,hf,F,hF,hCost⟩ := h j hj
  refine ⟨f,hf,F,hF,?_⟩
  refine le_trans ?_ (hCost.trans (ENNReal.ofReal_le_ofReal hab))
  apply ENNReal.tsum_le_tsum
  intro l
  let w (m : ℕ) (k : Space3) := (auxModeWeight m l k : ℂ) * F l k
  have hw : AEStronglyMeasurable (w s) volume :=
    ((Complex.continuous_ofReal.comp (continuous_auxModeWeight s l)).measurable.aestronglyMeasurable).mul
      (hF.measurable l)
  have hle (k : Space3) : ‖w s k‖ ≤ ‖w t k‖ := by
    have hp : auxModeWeight s l k ≤ auxModeWeight t l k := by
      unfold auxModeWeight
      exact pow_le_pow_right₀ (by simpa only [auxModeWeight,pow_one] using one_le_auxModeWeight 1 l k) hst
    simp only [w,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ((one_le_auxModeWeight _ _ _).trans' zero_le_one)]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  apply add_le_add (eLpNorm_mono hw hle)
  refine Finset.sum_le_sum fun i _ => ?_
  have hM : Continuous (fun k => auxModeMultiplier Q i l k) := by
    unfold auxModeMultiplier
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).add continuous_const))
  have hd : AEStronglyMeasurable (fun k => auxModeMultiplier Q i l k * w s k) volume :=
    hM.measurable.aestronglyMeasurable.mul hw
  have hD (k : Space3) : ‖auxModeMultiplier Q i l k * w s k‖ ≤
      ‖auxModeMultiplier Q i l k * w t k‖ := by
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left (hle k) (norm_nonneg _)
  exact add_le_add (eLpNorm_mono hd hD) (eLpNorm_mono hd hD)

private theorem CarrierUncutEvolution.field_development {c : Constants} {P : ReducedTaylorData c}
    {M : ReducedMassTaylor} {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1}
    {v₀ : ReducedRate → CylinderL2} (U : CarrierUncutEvolution c P M Q ρ a v₀)
    (θ : ℝ) (j : ReducedComponent) :
    carrierField (U.development θ) j = U.configurationField θ j := by
  funext p
  rcases j with ⟨i,j⟩ | u
  · change flat4 i j + U.configurationField θ (.inl (i,j)) p - flat4 i j = _
    exact add_sub_cancel_left _ _
  · cases u
    rfl

/-- The exact glued rate is the real readout of the uncut orbit. -/
theorem CarrierLocalizedUncutPatch.readout_rate_eq {c : Constants} {Q : ℝ} {d : CarrierData}
    {a₀ : ℝ → Aux} {E : CarrierEntranceSlice c Q d a₀} {P : ReducedTaylorData c}
    {M : ReducedMassTaylor} {ρ S Gmax CM CZ η R : ℝ} {o : Space3}
    (A : CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η R o) {F : Development}
    {θ : ℝ} {p : Four} (hp : p ∈ carrierSignedSlab ρ)
    (hg : F.1 =ᶠ[𝓝 p] (A.evolution.development θ).1)
    (hφ : F.2 =ᶠ[𝓝 p] (A.evolution.development θ).2) (k : Index) (j : ReducedComponent) :
    d4 (carrierField F j) k p =
      (evalMode Q (fun l ξ => A.evolution.state p.1 (.inr (k,j)) (l,ξ)) θ p.2).re := by
  obtain ⟨B₀,u,hU⟩ := A.comparison
  rw [(carrierField_readout_eq_of_development_germs hg hφ j).2 k,
    A.evolution.field_development θ j]
  unfold CarrierUncutEvolution.configurationField
  rw [(hU.configuration_contDiffOn_two A.gradient θ j).2.1 p hp k]

/-- The exact glued derivatives have the inherited linear weak price. -/
theorem CarrierLocalizedUncutPatch.readout_rate {c : Constants} {Q : ℝ} {d : CarrierData}
    {a₀ : ℝ → Aux} {E : CarrierEntranceSlice c Q d a₀} {P : ReducedTaylorData c}
    {M : ReducedMassTaylor} {ρ S Gmax CM CZ η R : ℝ} {o : Space3}
    (A : CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η R o) {F : Development}
    {θ : ℝ} {p : Four} (hp : p ∈ carrierSignedSlab ρ)
    (hg : F.1 =ᶠ[𝓝 p] (A.evolution.development θ).1)
    (hφ : F.2 =ᶠ[𝓝 p] (A.evolution.development θ).2) (k : Index) (j : ReducedComponent) :
    |d4 (carrierField F j) k p| ≤ Gmax * weakScale S := by
  rw [A.readout_rate_eq hp hg hφ k j]
  have hMode := evalMode_change_carrier 0 Q θ p.2
    (fun l ξ => A.evolution.state p.1 (.inr (k,j)) (l,ξ))
  rw [← hMode, zero_mul, sub_zero]
  simpa only [Real.norm_eq_abs] using
    A.prices.rate p.1 (Ioo_subset_Icc_self hp.1) (k,j) (θ + Q * p.2 2) p.2

/-- The angular derivative of the exact glued first rate keeps the
sharp weak scale of the first-flight cutoff limit. -/
theorem CarrierLocalizedUncutPatch.readout_angular_rate {c : Constants} {Q : ℝ}
    {d : CarrierData} {a₀ : ℝ → Aux} {E : CarrierEntranceSlice c Q d a₀}
    {P : ReducedTaylorData c} {M : ReducedMassTaylor} {ρ S Gmax CM CZ η R : ℝ} {o : Space3}
    (A : CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η R o) {F : ℝ → Development}
    {p : Four} (hp : p ∈ carrierSignedSlab ρ)
    (hg : ∀ θ, (F θ).1 =ᶠ[𝓝 p] (A.evolution.development θ).1)
    (hφ : ∀ θ, (F θ).2 =ᶠ[𝓝 p] (A.evolution.development θ).2)
    (θ : ℝ) (k : ReducedRate) :
    ∃ D : ℝ, HasDerivAt (fun φ => d4 (carrierField (F φ) k.2) k.1 p) D θ ∧
      ‖D‖ ≤ (Gmax+1)*weakScale S := by
  let f : ModeDensity := fun l ξ => A.evolution.state p.1 (.inr k) (l,ξ)
  have hEq : (fun φ => d4 (carrierField (F φ) k.2) k.1 p) =
      fun φ => (evalMode 0 f (φ + Q*p.2 2) p.2).re := by
    funext φ
    rw [A.readout_rate_eq hp (hg φ) (hφ φ) k.1 k.2]
    simpa only [f, zero_mul, sub_zero] using
      congrArg Complex.re (evalMode_change_carrier 0 Q φ p.2 f).symm
  obtain ⟨D,hD,hPrice⟩ := A.prices.angular p.1 (Ioo_subset_Icc_self hp.1) k
    (θ + Q*p.2 2) p.2
  refine ⟨D,?_,hPrice⟩
  rw [hEq]
  simpa only [f, Function.comp_def, id_eq, mul_one] using
    hD.comp θ ((hasDerivAt_id θ).add_const (Q*p.2 2))

/-- For the physical carrier the first-slab metric, stress, rate and sharp
speed bounds hold throughout physical space on the same glued solution. -/
theorem eventually_exists_carrierWholeSpaceGlobalSlab_of_stationaryWindow (c : Constants) (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) {B ρ T η δ : ℝ} (hB : 0 ≤ B) (W : CarrierStationaryWindow c B) (hρ : 0 < ρ) (hρT : ρ < T)
    (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1)
    (property : (ℝ → CylinderReducedState) → Prop)
    (hProperty : CarrierUncutStateProperty P M ρ property) :
    let R := 5 * (1 + ρ) + 1
    ∃ Gmax CM CZ B' : ℝ, 0 ≤ B' ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a₀ : ℝ → Aux) (E : CarrierEntranceSlice c Q d a₀) (F : ℝ → Development)
        (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η R o),
        auxPrice Q 12 a₀ (B' * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S B' a₀ ∧
        selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀, E.development) ∧
        CarrierWholeSpaceSlab c ρ E.development F ∧
        (∀ o θ p, p ∈ carrierConeRegion ρ R o →
          (F θ).1 =ᶠ[𝓝 p] ((A o).evolution.development θ).1 ∧
          (F θ).2 =ᶠ[𝓝 p] ((A o).evolution.development θ).2) ∧
        (∀ o, property (A o).evolution.state) ∧
        (∃ D ≥ (0 : ℝ), ∀ θ : ℝ, ∀ p : Four, p ∈ carrierSignedSlab ρ →
          ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → L.length ≤ 3 →
            ‖exteriorD4Word L (carrierField (F θ) j) p‖ ≤ D) ∧
        ∀ θ, Lab.GlobalSlab c (F θ) (Ioo (-ρ) ρ) S B' (S ^ (-1 + δ)) := by
  intro R
  obtain ⟨Gmax,CM,CZ,A₀,hGmax,_,hCZ,hA₀,hWhole⟩ :=
    eventually_exists_carrierWholeSpaceUncut_of_stationaryWindow c P M hB W hρ hρT hη (hηδ.trans hδ)
      property hProperty
  obtain ⟨r,C,hr,hC,hNear⟩ := exists_carrierLinearADM
  obtain ⟨ε,hε,hCauchy⟩ := exists_carrierExterior_cauchyWord_bound c 3
  let K := max (100 : ℝ) C
  have hK : 0 < K := zero_lt_one.trans_le ((by norm_num : (1 : ℝ) ≤ 100).trans (le_max_left _ _))
  let B' := max A₀ (max Gmax ((1 + 8 * C ^ 2) * Gmax ^ 2))
  have hBG : Gmax ≤ B' := (le_max_left _ _).trans (le_max_right _ _)
  have hBS : (1 + 8 * C ^ 2) * Gmax ^ 2 ≤ B' := (le_max_right _ _).trans (le_max_right _ _)
  let e (S : ℝ) := S ^ (-1 + δ)
  let U (S : ℝ) := CZ * (S ^ η * (weakScale S)^2)
  have hBound : ∀ᶠ S : ℝ in atTop, K * U S < e S := by
    have hbase := tendsto_weakScale_power (b := (1 + η - δ) / 2) (by linarith)
    have hlim := ((hbase.pow 2).const_mul CZ).const_mul K
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hlim
    filter_upwards [hlim.eventually_lt_const zero_lt_one,eventually_gt_atTop (1 : ℝ)] with S hS hS₁
    have hS₀ := zero_lt_one.trans hS₁
    rw [mul_pow, ← Real.rpow_mul_natCast hS₀.le] at hS
    have hPower : ((1 + η - δ) / 2) * (2 : ℝ) = η - (-1 + δ) := by ring
    simp only [Nat.cast_ofNat,hPower,Real.rpow_sub hS₀] at hS
    have hE : 0 < e S := Real.rpow_pos_of_pos hS₀ _
    have hRatio : K * U S / e S < 1 := by
      rw [show K * U S / e S = K * (CZ * (S ^ η / e S * weakScale S ^ 2)) by
        dsimp only [U]
        ring]
      exact hS
    simpa only [one_mul] using (div_lt_iff₀ hE).mp hRatio
  have hULim : Tendsto U atTop (𝓝 0) := by
    have hbase := tendsto_weakScale_power (b := η / 2) (by linarith)
    have hlim := (hbase.pow 2).const_mul CZ
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    dsimp only [U]
    rw [mul_pow, ← Real.rpow_mul_natCast hS.le]
    norm_num
  have heLim : Tendsto e atTop (𝓝 0) := by
    simpa only [e, show -1 + δ = -(1 - δ) by ring] using
      (tendsto_rpow_neg_atTop (show 0 < 1 - δ by linarith))
  refine ⟨Gmax,CM,CZ,B',hA₀.trans (le_max_left _ _),?_⟩
  filter_upwards [hWhole,hBound,heLim.eventually_lt_const (mul_pos hK hr),
    hULim.eventually_lt_const hε,eventually_gt_atTop (1 : ℝ)]
    with S hWhole hBound hSmall hSmallEnd hS
  intro Q hSQ hQ d hd
  obtain ⟨a₀,E,F,A,hAux,hGraph,hSelected,hF,hGerm,hState,hJet⟩ := hWhole Q hSQ hQ d hd
  have hCap (θ : ℝ) (p : Four) (hp : p ∈ carrierSignedSlab ρ) :
      ‖fun j => carrierField (F θ) j p‖ < ε := by
    have hpCone : p ∈ carrierConeRegion ρ R p.2 := by
      refine ⟨hp,?_⟩
      dsimp [R]
      rw [dist_self]
      linarith [(abs_lt.mpr hp.1)]
    obtain ⟨hg,hφ⟩ := hGerm p.2 θ p hpCone
    have he : (fun j => carrierField (F θ) j p) =
        fun j => (A p.2).evolution.configurationField θ j p := by
      funext j
      rw [← CarrierUncutEvolution.field_development]
      cases j with
      | inl ij => exact congrArg (fun g : Tensor => g ij.1 ij.2 - flat4 ij.1 ij.2) hg.eq_of_nhds
      | inr u => exact hφ.eq_of_nhds
    rw [he]
    exact ((A p.2).prices.configuration p.1 (Ioo_subset_Icc_self hp.1) θ p.2).trans_lt hSmallEnd
  obtain ⟨D,hD,hJet⟩ := hJet
  obtain ⟨H,hH,hAll⟩ := hCauchy (max D ε) (hD.trans (le_max_left ..))
  have hJetAll (θ : ℝ) (p : Four) (hp : p ∈ carrierSignedSlab ρ)
      (j : ReducedComponent) (L : List Index) (hL : L.length ≤ 3) :
      ‖exteriorD4Word L (carrierField (F θ) j) p‖ ≤ H := by
    have hSym (q : Four) (hq : q ∈ carrierSignedSlab ρ) : ((F θ).1 q).IsSymm := by
      obtain ⟨hPos,_,hAssemble,_,_⟩ := hF.adm θ q hq
      exact hAssemble.symm ▸ assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hPos.1)
    have h := hAll (isOpen_carrierSignedSlab ρ) hp zero_le_one le_rfl
      (hF.metric_three θ) (hF.scalar_three θ) hSym (hF.harmonic θ) (hF.reduced θ) (hCap θ)
    simpa only [mul_one] using h (fun k M hM hTime => by
      rw [mul_one]
      by_cases hM₀ : M = []
      · subst M
        exact ((norm_le_pi_norm (fun j => carrierField (F θ) j p) k).trans
          (hCap θ p hp).le).trans (le_max_right ..)
      · exact (hJet θ p hp k M hM₀ (by omega)).trans (le_max_left ..)) j L hL
  refine ⟨a₀,E,F,A,auxPrice_mono hAux (by decide)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),hGraph.mono (le_max_left _ _),
    hSelected,hF,hGerm,hState,⟨H,hH,fun θ p hp j L _ hL => hJetAll θ p hp j L hL⟩,?_⟩
  intro θ p ht
  have hp : p ∈ carrierSignedSlab ρ := ⟨ht,mem_univ _⟩
  have hpCone : p ∈ carrierConeRegion ρ R p.2 := by
    refine ⟨hp,?_⟩
    dsimp [R]
    rw [dist_self]
    linarith [(abs_lt.mpr ht)]
  have h := hGerm p.2 θ p hpCone
  let Ap := A p.2
  let z (j : ReducedComponent) := Ap.evolution.configurationField θ j p
  have hz : ‖z‖ ≤ U S := Ap.prices.configuration p.1 (Ioo_subset_Icc_self ht) θ p.2
  have hzK := mul_le_mul_of_nonneg_left hz hK.le
  have hzSmall : ‖z‖ < r := (mul_lt_mul_iff_right₀ hK).mp (hzK.trans_lt (hBound.trans hSmall))
  have hz100 : ‖z‖ ≤ e S / 100 := by
    apply (le_div_iff₀ (by norm_num : (100 : ℝ) > 0)).mpr
    rw [mul_comm]
    exact ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)).trans hzK).trans hBound.le
  have hEq : (F θ).1 p = reducedMetric z := h.1.eq_of_nhds
  obtain ⟨hN,hShift,hMetric,hInverse⟩ := hNear z hzSmall
    (Ap.evolution.configuration_symmetric Ap.symmetric (Ioo_subset_Icc_self ht) θ p.2)
  have hCe : C * ‖z‖ ≤ e S :=
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)).trans hzK).trans hBound.le
  have hze : ‖z‖ ≤ e S := by
    have h₁ : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 100).trans (le_max_left _ _)
    exact ((le_mul_of_one_le_left (norm_nonneg z) h₁).trans hzK).trans hBound.le
  have he₀ : 0 < e S := Real.rpow_pos_of_pos (zero_lt_one.trans hS) _
  have he₁ : e S < 1 := Real.rpow_lt_one_of_one_lt_of_neg hS (by linarith)
  have hμ : 0 ≤ weakScale S := weakScale_nonneg hS.le
  have hRate (k : Index) (j : ReducedComponent) := Ap.readout_rate hp h.1 h.2 k j
  have hStress (i j : Index) : |stress (F θ).1 (F θ).2 p i j| ≤ B' * (weakScale S)^2 := by
    have h := carrier_stress_le (g := (F θ).1) (φ := (F θ).2) (p := p)
      hC.le (mul_nonneg hGmax hμ) (by rwa [hEq])
      (fun k => hRate k (.inr ())) i j
    refine h.trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBS (sq_nonneg _)
  have hADM := hF.adm θ p hp
  refine ⟨hF.equation θ p hp,hF.harmonic θ p hp,hADM.1,hADM.2.2.2.1,?_,?_,?_,?_⟩
  · exact (by rwa [hEq] : |lapseOf ((F θ).1 p) - 1| ≤ C * ‖z‖) |>.trans hCe
  · intro i
    rw [hEq]
    exact (hShift i).trans hCe
  · intro i j
    refine ⟨?_,hStress i j,?_⟩
    · rw [hEq]
      exact (hMetric i j).trans hze
    · intro k
      have h' := hRate k (.inl (i,j))
      change |d4 (fun q => (F θ).1 q i j - flat4 i j) k p| ≤ Gmax * weakScale S at h'
      simp only [d4,fderiv_sub_const] at h' ⊢
      exact h'.trans (mul_le_mul_of_nonneg_right hBG hμ)
  · intro v
    rw [hEq]
    exact reducedMetric_sharp_cones he₀ he₁ hz100 v

theorem eventually_exists_carrierWholeSpaceGlobalSlab_with_state_property (c : Constants) (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) {B ρ T η δ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hρT : ρ < T)
    (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1)
    (property : (ℝ → CylinderReducedState) → Prop)
    (hProperty : CarrierUncutStateProperty P M ρ property) :
    let R := 5 * (1 + ρ) + 1
    ∃ Gmax CM CZ B' : ℝ, 0 ≤ B' ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a₀ : ℝ → Aux) (E : CarrierEntranceSlice c Q d a₀) (F : ℝ → Development)
        (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η R o),
        auxPrice Q 12 a₀ (B' * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S B' a₀ ∧
        CarrierWholeSpaceSlab c ρ E.development F ∧
        (∀ o θ p, p ∈ carrierConeRegion ρ R o →
          (F θ).1 =ᶠ[𝓝 p] ((A o).evolution.development θ).1 ∧
          (F θ).2 =ᶠ[𝓝 p] ((A o).evolution.development θ).2) ∧
        (∀ o, property (A o).evolution.state) ∧
        (∃ D ≥ (0 : ℝ), ∀ θ : ℝ, ∀ p : Four, p ∈ carrierSignedSlab ρ →
          ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → L.length ≤ 3 →
            ‖exteriorD4Word L (carrierField (F θ) j) p‖ ≤ D) ∧
        ∀ θ, Lab.GlobalSlab c (F θ) (Ioo (-ρ) ρ) S B' (S ^ (-1 + δ)) := by
  intro R
  obtain ⟨Gmax, CM, CZ, B', hB', hSelect⟩ :=
    eventually_exists_carrierWholeSpaceGlobalSlab_of_stationaryWindow c P M hB (carrierStationaryWindow c B hB)
      hρ hρT hη hηδ hδ property hProperty
  refine ⟨Gmax, CM, CZ, B', hB', hSelect.mono ?_⟩
  intro S hS Q hSQ hQ d hd
  obtain ⟨a₀, E, F, A, hAux, hGraph, _, hF, hGerm, hState, hJet, hSlab⟩ := hS Q hSQ hQ d hd
  exact ⟨a₀, E, F, A, hAux, hGraph, hF, hGerm, hState, hJet, hSlab⟩

theorem eventually_exists_carrierWholeSpaceGlobalSlab (c : Constants) (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) {B ρ T η δ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hρT : ρ < T)
    (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1) :
    let R := 5 * (1 + ρ) + 1
    ∃ Gmax CM CZ B' : ℝ, 0 ≤ B' ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a₀ : ℝ → Aux) (E : CarrierEntranceSlice c Q d a₀) (F : ℝ → Development)
        (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η R o),
        auxPrice Q 12 a₀ (B' * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S B' a₀ ∧
        CarrierWholeSpaceSlab c ρ E.development F ∧
        (∀ o θ p, p ∈ carrierConeRegion ρ R o →
          (F θ).1 =ᶠ[𝓝 p] ((A o).evolution.development θ).1 ∧
          (F θ).2 =ᶠ[𝓝 p] ((A o).evolution.development θ).2) ∧
        (∃ D ≥ (0 : ℝ), ∀ θ : ℝ, ∀ p : Four, p ∈ carrierSignedSlab ρ →
          ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → L.length ≤ 3 →
            ‖exteriorD4Word L (carrierField (F θ) j) p‖ ≤ D) ∧
        ∀ θ, Lab.GlobalSlab c (F θ) (Ioo (-ρ) ρ) S B' (S ^ (-1 + δ)) := by
  intro R
  obtain ⟨Gmax,CM,CZ,B',hB',hSelect⟩ :=
    eventually_exists_carrierWholeSpaceGlobalSlab_with_state_property c P M hB hρ hρT hη hηδ hδ
      (fun _ => True) (carrierUncutStateProperty_true P M ρ)
  refine ⟨Gmax,CM,CZ,B',hB',hSelect.mono ?_⟩
  intro S hS Q hSQ hQ d hd
  obtain ⟨a₀,E,F,A,hAux,hGraph,hF,hGerm,_,hJet,hSlab⟩ := hS Q hSQ hQ d hd
  exact ⟨a₀,E,F,A,hAux,hGraph,hF,hGerm,hJet,hSlab⟩

end QG.Scalar.Geometry.AuxiliaryPrice
