import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDividedCoefficients
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDuhamelCompression
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedMassPointwise

/-! The divided coefficient and mass prices at the reached bootstrap scales. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass
open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private modeConjugateSymmetric_congr from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality

set_option maxRecDepth 6500 in
set_option maxHeartbeats 14000000 in
theorem exists_eventually_carrierReached_divided_prices_of_entrance_loss {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 2 ≤ s)
    {B Bg B₀ G : ℝ} (hB : 0 ≤ B) (hBg : 0 ≤ Bg) (hB₀ : 0 ≤ B₀) (hG : 0 ≤ G) :
    ∃ δZ δz A D : ℝ, 0 < δZ ∧ 0 < δz ∧ 1 ≤ A ∧ G ≤ A ∧ 0 ≤ D ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S*Real.log S^(1/20 : ℝ) →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ {L₀ : ℝ}, 1 ≤ L₀ → L₀ ≤ cap →
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (g₀ : Axis → ReducedComponent → CylinderL2) {E Hcut : ℝ},
    0 ≤ E → 0 ≤ Hcut →
    let Z := configurationSources s n a u
    let z θ x := reachedConfigurationReadout s n Q θ x a u
    let H := B*L₀*μ^2+Hcut
    let X := L₀*μ+2*E+Hcut
    let L k := normalizedCylinderCoefficient s (coefficientTail P s Z k)
    let dL (i : Axis) (k : Index) := normalizedCylinderCoefficientDerivative s (by omega) Q i
      (coefficientTail P s Z (.inl (i,k)))
    E ≤ cap*μ → H ≤ cap*μ^2 →
    u.FourierReal → (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    P.Fits s Z → M.Fits s Z → ‖cylinderMassSource M s Z‖ < 1 → ‖Z‖ < δZ →
    (∀ θ x, (∀ k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      z θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius ∧ ‖z θ x‖ < δz ∧ ‖z θ x‖ ≤ μ) →
    (∀ k, cylinderCut n (u k) = u k) →
    (∀ i j l, (fun ξ => g₀ i j (l,ξ)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l) →
    (∀ i j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => g₀ i j (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B₀) →
    (∀ i j, carrierRescaledNorm ε 5 (fun l ξ => g₀ i j (l,ξ)) ≤ ENNReal.ofReal (Bg*L₀*μ)) →
    (∀ i j, u (.inr (i.succ,j)) = cylinderCut n (g₀ i j) + cylinderCutDerivative Q n i (u (.inl j))) →
    (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ ENNReal.ofReal H) →
    (∀ k : ReducedRate, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤
      ENNReal.ofReal (2*E)) →
    (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u (.inr k))).re‖ ≤ G*μ) →
    (∀ k, ModeConjugateSymmetric (fun l ξ => L k (l,ξ)) ∧
      (∀ θ x, ‖(evalMode 0 (fun l ξ => L k (l,ξ)) θ x).re‖ ≤ A*μ) ∧
      carrierRescaledNorm ε 5 (fun l ξ => L k (l,ξ)) ≤ ENNReal.ofReal (A*X)) ∧
    (∀ i b, ModeConjugateSymmetric (fun l ξ => dL i b (l,ξ)) ∧
      (∀ θ x, ‖(evalMode 0 (fun l ξ => dL i b (l,ξ)) θ x).re‖ ≤ A*μ) ∧
      carrierRescaledNorm ε 5 (fun l ξ => dL i b (l,ξ)) ≤ ENNReal.ofReal (A*X)) ∧
    ∀ j : ReducedComponent,
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      carrierDividedRescaledNorm ε Q 5
        (cylinderCompressedField P M s n Q a u (.inr (0,j)) - cylinderCut n f) ≤
          ENNReal.ofReal (D*(L₀*μ^2+μ*(2*E+Hcut))) := by
  obtain ⟨δZc,δzc,Kc,Jtail,δc,Jc,hδZc,hδzc,hKc,hJtail,hδc,hJc,hCoe⟩ :=
    exists_reached_carrierDividedCoefficient_tame_prices P hs (m := 5) (by norm_num)
  obtain ⟨δZm,hδZm,Kb,hKb,hMassHigh⟩ :=
    exists_rescaled_cylinderUndividedCoefficient_le_nearFlat P M s 5
  obtain ⟨δm,Jm,Km,hδm,hJm,hKm,hMassGrad⟩ :=
    exists_reached_massSource_liftedGradient_high (s := s) (m := 5) (by omega) (by norm_num) M
  obtain ⟨δzm,Kmp,Jmp,hδzm,hKmp,hJmp,hMassPoint⟩ :=
    exists_reached_massSource_liftedGradient_pointwise c
  let δZ := min δZc δZm
  let δz := min δzc δzm
  let A := max (max 1 G) (Kc*max (G+1) (B+Bg+1))
  let Am := Kmp*(G+1)
  let Kmass := (max Kb Km).toReal
  let J := max Jc Jm
  let d : ℝ≥0∞ := min 1 (min δc δm)
  have hA : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hGA : G ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hAm : 0 ≤ Am := by dsimp only [Am]; positivity
  have hKm' : 0 ≤ Kmass := ENNReal.toReal_nonneg
  have hJ : J < ∞ := max_lt hJc hJm
  have hd : 0 < d := lt_min (by norm_num) (lt_min hδc hδm)
  have hdTop : d < ∞ := (min_le_left _ _).trans_lt (by norm_num)
  have hdReal := ENNReal.toReal_pos hd.ne' hdTop.ne
  obtain ⟨C,D,hC,hD,hDefect⟩ :=
    exists_eventually_carrierReachedDuhamel_defect_of_tame P M (m := 5) (by norm_num) hA hAm
  let p (S : ℝ) := (3+Bg)*(S^(43/4000 : ℝ)*weakScale S)
  have hp : Tendsto p atTop (𝓝 0) := by
    simpa only [p,mul_zero] using (tendsto_weakScale_power (b := 43/4000) (by norm_num)).const_mul (3+Bg)
  have hSmall := hp.const_mul J.toReal
  have hDefSmall := ((weakScale_tendsto_zero.const_mul Am).add (hp.const_mul Kmass)).const_mul C
  simp only [mul_zero,add_zero] at hSmall hDefSmall
  refine ⟨δZ,δz,A,D,lt_min hδZc hδZm,lt_min hδzc hδzm,hA,hGA,hD,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),weakScale_tendsto_zero.eventually_lt_const zero_lt_one,
    hSmall.eventually_lt_const hdReal,hDefSmall.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)]
    with S hS hμ₁ hSmall hDefSmall
  intro Q _hSQ _hQmax ε μ cap
  have hS₀ := zero_lt_one.trans hS
  have hε : 0 < ε := Real.rpow_pos_of_pos hS₀ _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.le (by norm_num)
  have hμ : 0 < μ := by
    dsimp [μ,weakScale]
    exact mul_pos (Real.rpow_pos_of_pos hS₀ _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hCap : 1 ≤ cap := Real.one_le_rpow hS.le (by norm_num)
  let Ucap := (3+Bg)*(cap*μ)
  let Xcap := 3*(cap*μ)+cap*μ^2
  let Hmass := Kmass*Ucap
  have hUcap : 0 ≤ Ucap := by dsimp only [Ucap]; positivity
  have hXcap : 0 ≤ Xcap := by dsimp only [Xcap]; positivity
  have hHmass : 0 ≤ Hmass := mul_nonneg hKm' hUcap
  have hPow : ε^(-3/2 : ℝ)*cap = S^(43/4000 : ℝ) := by
    dsimp only [ε,cap]
    rw [← Real.rpow_mul hS₀.le,← Real.rpow_add hS₀]
    norm_num
  have hScale : ε^(-3/2 : ℝ)*Ucap = p S := by
    dsimp only [Ucap,p]
    rw [← hPow]
    ring
  have hSmall' : J*ENNReal.ofReal (ε^(-3/2 : ℝ))*ENNReal.ofReal Ucap ≤ d := by
    rw [← ENNReal.ofReal_toReal hJ.ne,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity),mul_assoc,hScale,← ENNReal.ofReal_toReal hdTop.ne]
    exact ENNReal.ofReal_le_ofReal hSmall.le
  have hMassPrice : C*(Am*μ+Hmass*ε^(-3/2 : ℝ)) ≤ 1/2 := by
    rw [show Hmass*ε^(-3/2 : ℝ) = Kmass*p S by rw [← hScale]; dsimp only [Hmass]; ring]
    exact hDefSmall.le
  have hBase : Tendsto (fun n : ℕ => 1+(n : ℝ)^2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hTail : Tendsto (fun n : ℕ => max Jtail Jmp * (1+(n : ℝ)^2)⁻¹*B₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul] using
      ((tendsto_inv_atTop_zero.comp hBase).const_mul (max Jtail Jmp)).mul_const B₀
  filter_upwards [hDefect hε hε₁ (by omega : 0 < s) Q hμ hμ₁.le hHmass hXcap hMassPrice,
    hTail.eventually_lt_const hμ] with n hn hTail
  intro L₀ hL₀ hLcap a u g₀ E Hcut hE hHcut Z z H X L dL hEcap hHcap hu ha hP hM hMass hZ
    hChart hProj hMatch hEntry hEntryHigh hComp hHigh hRates hLow
  have hLpos : 0 ≤ L₀ := zero_le_one.trans hL₀
  have hH : 0 ≤ H := add_nonneg (mul_nonneg (mul_nonneg hB hLpos) (sq_nonneg μ)) hHcut
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hGμ : 0 ≤ Bg*L₀*μ := mul_nonneg (mul_nonneg hBg hLpos) hμ.le
  have hE₂ : 0 ≤ 2*E := by positivity
  let U := H+(2*E+Bg*L₀*μ)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hμsq : μ^2 ≤ μ := by
    simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁.le hμ.le
  have hLμ := mul_le_mul_of_nonneg_right hLcap hμ.le
  have hUcap' : U ≤ Ucap := by
    have hμcap : μ ≤ cap*μ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hCap hμ.le
    dsimp only [U,Ucap]
    nlinarith only [hHcap,hEcap,mul_le_mul_of_nonneg_left hμsq (zero_le_one.trans hCap),
      mul_le_mul_of_nonneg_left hLμ hBg]
  have hXcap' : X ≤ Xcap := by
    dsimp only [X,Xcap]
    dsimp only [H] at hHcap
    nlinarith only [hLμ,hHcap,hEcap,mul_nonneg (mul_nonneg hB hLpos) (sq_nonneg μ)]
  have hRates' k : carrierRescaledNorm ε 5 (fun l ξ => u (.inr k) (l,ξ)) ≤ ENNReal.ofReal (2*E) := by
    simpa only [hProj] using hRates k
  have hTail' (J₀ : ℝ) (hJ₀ : J₀ ≤ max Jtail Jmp) : J₀*(1+(n : ℝ)^2)⁻¹*B₀ ≤ μ :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ₀ (by positivity)) hB₀).trans hTail.le)
  have hSmallCoef : Jc * ENNReal.ofReal (ε^(-3/2 : ℝ)) * ENNReal.ofReal (H+2*E+Bg*L₀*μ) ≤ δc := by
    refine (mul_le_mul' (mul_le_mul' (le_max_left _ _) le_rfl) (ENNReal.ofReal_le_ofReal ?_)).trans
      (hSmall'.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [hUcap']
  have hAcoef : Kc*(G+1) ≤ A :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hKc).trans (le_max_right _ _)
  have hAhigh : Kc*(B+Bg+1) ≤ A :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hKc).trans (le_max_right _ _)
  have hUinst : H+2*E+Bg*L₀*μ ≤ (B+Bg+1)*X := by
    dsimp only [H,X]
    calc
      _ ≤ B*(L₀*μ) + Hcut + 2*E + Bg*(L₀*μ) := by
        have h := mul_le_mul_of_nonneg_left hμsq (mul_nonneg hB hLpos)
        nlinarith only [h]
      _ ≤ _ := by
        have h := mul_nonneg (add_nonneg hB hBg) (add_nonneg hHcut hE₂)
        linarith only [show 0 ≤ (B+Bg)*(Hcut+2*E) from h,
          show (B+Bg+1)*(L₀*μ+2*E+Hcut) -
            (B*(L₀*μ)+Hcut+2*E+Bg*(L₀*μ)) = (B+Bg)*(Hcut+2*E)+L₀*μ by ring,
          mul_nonneg hLpos hμ.le]
  obtain ⟨hCoe₀,hCoe₁⟩ := hCoe hε n Q a u g₀ hH hE₂ hGμ hB₀ (mul_nonneg hG hμ.le)
    hu ha hP (hZ.trans_le (min_le_left _ _)) hSmallCoef
    (fun θ x => ⟨(hChart θ x).1,(hChart θ x).2.2.1.trans_le (min_le_left _ _),(hChart θ x).2.2.2⟩)
    hMatch hComp hHigh (fun i j => hRates' (i.succ,j)) hEntryHigh hEntry (fun i j => hLow (i.succ,j))
  have hCoefPrice : Kc*(H+2*E+Bg*L₀*μ) ≤ A*X := by
    refine (mul_le_mul_of_nonneg_left hUinst hKc).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hAhigh hX
  have hCoeFn k : ModeConjugateSymmetric (fun l ξ => L k (l,ξ)) ∧
      (∀ θ x, ‖(evalMode 0 (fun l ξ => L k (l,ξ)) θ x).re‖ ≤ A*μ) ∧
      carrierRescaledNorm ε 5 (fun l ξ => L k (l,ξ)) ≤ ENNReal.ofReal (A*X) :=
    ⟨(hCoe₀ k).1, fun θ x => ((hCoe₀ k).2.1 θ x).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [hAcoef,mul_nonneg hKc hG]) hμ.le),
      (hCoe₀ k).2.2.trans (ENNReal.ofReal_le_ofReal hCoefPrice)⟩
  have hCoeDeriv i b : ModeConjugateSymmetric (fun l ξ => dL i b (l,ξ)) ∧
      (∀ θ x, ‖(evalMode 0 (fun l ξ => dL i b (l,ξ)) θ x).re‖ ≤ A*μ) ∧
      carrierRescaledNorm ε 5 (fun l ξ => dL i b (l,ξ)) ≤ ENNReal.ofReal (A*X) :=
    ⟨(hCoe₁ i (.inl (i,b))).1,fun θ x => ((hCoe₁ i (.inl (i,b))).2.1 θ x).trans
      ((mul_le_mul_of_nonneg_left (add_le_add_right (hTail' Jtail (le_max_left _ _)) _) hKc).trans
        (by
          rw [show Kc*(G*μ+μ) = (Kc*(G+1))*μ by ring]
          exact mul_le_mul_of_nonneg_right hAcoef hμ.le)),
      (hCoe₁ i (.inl (i,b))).2.2.trans (ENNReal.ofReal_le_ofReal hCoefPrice)⟩
  have hMHigh : ∀ i, ∃ dB : CylinderL1, ⇑dB =ᵐ[phaseFrequencyMeasure]
      cylinderDerivativeDensity Q i (cylinderMassSource M s Z) ∧
      ModeConjugateSymmetric (fun l k => dB (l,k)) ∧
      carrierRescaledNorm ε 5 (fun l k => dB (l,k)) ≤ Km*ENNReal.ofReal U := by
    intro i
    have hSum : ENNReal.ofReal H+(ENNReal.ofReal (2*E)+ENNReal.ofReal (Bg*L₀*μ)) = ENNReal.ofReal U := by
      rw [← ENNReal.ofReal_add hE₂ hGμ, ← ENNReal.ofReal_add hH (add_nonneg hE₂ hGμ)]
    have hSmallMass : Jm*ENNReal.ofReal (ε^(-3/2 : ℝ)) * ENNReal.ofReal U ≤ δm :=
      (mul_le_mul' (mul_le_mul' (le_max_right _ _) le_rfl) (ENNReal.ofReal_le_ofReal hUcap')).trans
        (hSmall'.trans ((min_le_right _ _).trans (min_le_right _ _)))
    simpa only [hSum] using hMassGrad hε n Q a u i (g₀ i) hM
      (show ENNReal.ofReal H+(ENNReal.ofReal (2*E)+ENNReal.ofReal (Bg*L₀*μ)) < ⊤ by rw [hSum]; exact ENNReal.ofReal_lt_top)
      (by rw [hSum]; exact hSmallMass) ha hu (fun θ x => (hChart θ x).2.1)
      (hMatch i) (fun j => hComp i j) hHigh (fun j => hRates' (i.succ,j)) (hEntryHigh i)
  choose dB hdB hRealD hDHigh using hMHigh
  have hRealB : (fun p => cylinderMassSource M s Z (-p)) =ᵐ[phaseFrequencyMeasure]
      fun p => star (cylinderMassSource M s Z p) := by
    apply normalizedCylinderCoefficient_conjugateSymmetric
    apply modeConjugateSymmetric_congr (sourceTaylorSum_smooth_and_density s M.series Z M.inner_pos
      (M.inner_lt.trans_le M.hasSeries.r_le) hM).2
    exact modeTaylorSeries_reality _ (modeConjugateSymmetric_configurationSources s n a ha u hu)
  have hKmass : ENNReal.ofReal Kmass = max Kb Km := ENNReal.ofReal_toReal (max_lt hKb hKm).ne
  have hMassBound (K : ℝ≥0∞) (hK : K ≤ max Kb Km) (Y : ℝ) (hY : Y ≤ Ucap) :
      K*ENNReal.ofReal Y ≤ ENNReal.ofReal Hmass :=
    (mul_le_mul' hK (ENNReal.ofReal_le_ofReal hY)).trans_eq (by
      rw [← hKmass,← ENNReal.ofReal_mul hKm'])
  have hBHigh := hMassHigh Z (hZ.trans_le (min_le_right _ _)) ε
    ENNReal.ofReal_lt_top hHigh none
  have hBLow := hMassPoint P M hs n Q a u g₀ dB hP hM hu ha
    (fun θ x => ⟨(hChart θ x).1,(hChart θ x).2.1,
      (hChart θ x).2.2.1.trans_le (min_le_right _ _),(hChart θ x).2.2.2⟩)
    hMatch hComp hB₀ hEntry (fun i j => hLow (i.succ,j)) hdB
  have hA_W : G*μ ≤ A*μ := mul_le_mul_of_nonneg_right hGA hμ.le
  let H' := Hcut + (L₀-1)*μ
  have hH' : 0 ≤ H' := add_nonneg hHcut (mul_nonneg (sub_nonneg.mpr hL₀) hμ.le)
  have hX' : μ + 2*E + H' = X := by dsimp only [H',X]; ring
  have hCost (j : ReducedComponent) := hn a u (E := 2*E) (H := H') hE₂ hH'
    (hX'.symm ▸ hXcap') hu ha hP (fun θ x k => (hChart θ x).1 k) hMass
    ⟨dB,hdB,hRealB,hRealD,
      fun θ x => (hBLow.1 θ x).trans (mul_le_mul_of_nonneg_right
        (by dsimp only [Am]; nlinarith only [mul_nonneg hKmp hG]) hμ.le),
      fun i θ x => (hBLow.2 i θ x).trans ((mul_le_mul_of_nonneg_left
        (add_le_add_right (hTail' Jmp (le_max_right _ _)) _) hKmp).trans_eq
          (by dsimp only [Am]; ring)),
      hBHigh.trans (hMassBound Kb (le_max_left _ _) H
        ((by dsimp only [U]; linarith only [hE₂,hGμ] : H ≤ U).trans hUcap')),
      fun i => (hDHigh i).trans (hMassBound Km (le_max_right _ _) U hUcap')⟩
    (fun k => ⟨carrierCutJetDensity_reality n _
      ((cylinderRealityReflection_eq_iff _).mp (hu (.inr k))),
      fun θ x => by simpa only [← cylinderCutReadout_apply] using (hLow k θ x).trans hA_W, hRates k⟩)
    (hX'.symm ▸ hCoeFn) (hX'.symm ▸ hCoeDeriv) j
  refine ⟨hCoeFn,hCoeDeriv,fun j => (hCost j).trans_eq ?_⟩
  dsimp only [H']
  ring_nf

set_option maxHeartbeats 6000000 in
theorem exists_eventually_carrierReached_divided_prices_of_bootstrap {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 2 ≤ s)
    {B Bg B₀ G : ℝ} (hB : 0 ≤ B) (hBg : 0 ≤ Bg) (hB₀ : 0 ≤ B₀) (hG : 0 ≤ G) :
    ∃ δZ δz A D : ℝ, 0 < δZ ∧ 0 < δz ∧ 1 ≤ A ∧ G ≤ A ∧ 0 ≤ D ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S*Real.log S^(1/20 : ℝ) →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (g₀ : Axis → ReducedComponent → CylinderL2) {E Hcut : ℝ},
    0 ≤ E → 0 ≤ Hcut →
    let Z := configurationSources s n a u
    let z θ x := reachedConfigurationReadout s n Q θ x a u
    let H := B*μ^2+Hcut
    let X := μ+2*E+Hcut
    let L k := normalizedCylinderCoefficient s (coefficientTail P s Z k)
    let dL (i : Axis) (k : Index) := normalizedCylinderCoefficientDerivative s (by omega) Q i
      (coefficientTail P s Z (.inl (i,k)))
    E ≤ cap*μ → H ≤ cap*μ^2 →
    u.FourierReal → (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    P.Fits s Z → M.Fits s Z → ‖cylinderMassSource M s Z‖ < 1 → ‖Z‖ < δZ →
    (∀ θ x, (∀ k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      z θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius ∧ ‖z θ x‖ < δz ∧ ‖z θ x‖ ≤ μ) →
    (∀ k, cylinderCut n (u k) = u k) →
    (∀ i j l, (fun ξ => g₀ i j (l,ξ)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l) →
    (∀ i j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => g₀ i j (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B₀) →
    (∀ i j, carrierRescaledNorm ε 5 (fun l ξ => g₀ i j (l,ξ)) ≤ ENNReal.ofReal (Bg*μ)) →
    (∀ i j, u (.inr (i.succ,j)) = cylinderCut n (g₀ i j) + cylinderCutDerivative Q n i (u (.inl j))) →
    (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ ENNReal.ofReal H) →
    (∀ k : ReducedRate, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤
      ENNReal.ofReal (2*E)) →
    (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u (.inr k))).re‖ ≤ G*μ) →
    (∀ k, ModeConjugateSymmetric (fun l ξ => L k (l,ξ)) ∧
      (∀ θ x, ‖(evalMode 0 (fun l ξ => L k (l,ξ)) θ x).re‖ ≤ A*μ) ∧
      carrierRescaledNorm ε 5 (fun l ξ => L k (l,ξ)) ≤ ENNReal.ofReal (A*X)) ∧
    (∀ i b, ModeConjugateSymmetric (fun l ξ => dL i b (l,ξ)) ∧
      (∀ θ x, ‖(evalMode 0 (fun l ξ => dL i b (l,ξ)) θ x).re‖ ≤ A*μ) ∧
      carrierRescaledNorm ε 5 (fun l ξ => dL i b (l,ξ)) ≤ ENNReal.ofReal (A*X)) ∧
    ∀ j : ReducedComponent,
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      carrierDividedRescaledNorm ε Q 5
        (cylinderCompressedField P M s n Q a u (.inr (0,j)) - cylinderCut n f) ≤
          ENNReal.ofReal (D*(μ^2+μ*(2*E+Hcut))) := by
  obtain ⟨δZ,δz,A,D,hδZ,hδz,hA,hG,hD,h⟩ :=
    exists_eventually_carrierReached_divided_prices_of_entrance_loss P M hs hB hBg hB₀ hG
  refine ⟨δZ,δz,A,D,hδZ,hδz,hA,hG,hD,?_⟩
  filter_upwards [h,eventually_gt_atTop (1 : ℝ)] with S h hS
  intro Q hSQ hQmax ε μ cap
  filter_upwards [h Q hSQ hQmax] with n hn
  simpa only [mul_one,one_mul] using hn (L₀ := 1) le_rfl
    (Real.one_le_rpow hS.le (by norm_num : (0 : ℝ) ≤ 1/100))

end QG.Scalar.Geometry.AuxiliaryPrice
