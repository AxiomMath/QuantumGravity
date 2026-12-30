import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitCompression
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitMass
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitAcceleration
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitInputs
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenDividedReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedMassPointwise
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-! Assemble the divided compression row on the original compatible
order-44 bootstrap orbit, including its mass coefficient suppliers. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem exists_eventually_carrierReached_compression_fortyFour_of_energy_cap {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 2 ≤ s)
    {γ B B₀ G K : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1/2000)
    (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hG : 0 ≤ G) (hK : 0 ≤ K) :
    ∃ J : ℝ, 0 ≤ J ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S^(-γ)
    let μ := weakScale S
    let cap := S^(1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (g : Axis → ReducedComponent → CylinderL2) {E : ℝ}, 0 ≤ E →
    let Z := configurationSources s n a u
    let z θ x := reachedConfigurationReadout s n Q θ x a u
    let N (v : CylinderL2) := carrierRescaledNorm ε 22 (fun l ξ => v (l,ξ))
    let H := carrierReachedConfigurationHigh ε 22 n u
    let p := K*(μ^2+μ*(E+H))
    E ≤ 2*(cap*μ) → H ≤ cap*μ^2 →
    u.FourierReal →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    P.Fits s Z → M.Fits s Z → M.Fits s a → ‖cylinderMassSource M s Z‖ < 1 →
    (∀ θ x, (∀ q, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius q)) ∧
      z θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius ∧ ‖z θ x‖ ≤ μ) →
    (∀ t x, (fun j => (evalMode Q (sourceDensity s (a j)) t x).re) ∈
      eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ k, cylinderCut n (u k) = u k) →
    (∀ i j l, (fun ξ => g i j (l,ξ)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l) →
    (∀ i j, u (.inr (i.succ,j)) = cylinderCut n (g i j) + cylinderCutDerivative Q n i (u (.inl j))) →
    (∀ i j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => g i j (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B₀) →
    (∀ i k, modeSourceNorm 44 1 (liftedCoefficientInputs s Q i a k) ≤ ENNReal.ofReal (B*μ)) →
    (∀ i j, N (cylinderCut n (g i j)) ≤ ENNReal.ofReal (B*μ)) →
    (∀ k : ReducedRate, N (cylinderCut n (u (.inr k))) ≤ ENNReal.ofReal E) →
    (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u (.inr k))).re‖ ≤ G*μ) →
    (∀ j,
      (∀ i b, N (cylinderConfigurationFlux P s n a u j i b) ≤ ENNReal.ofReal p) ∧
      (∀ i b, N (cylinderConvolution (normalizedCylinderCoefficientDerivative s (by omega) Q i
        (coefficientTail P s Z (.inl (i,b)))) (cylinderCut n (u (.inr (b,j))))) ≤ ENNReal.ofReal p) ∧
      (∀ k l, N (accelerationToCylinder s (applyCoefficient P s Z (.inr (j,k,l))
        (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))) ≤ ENNReal.ofReal p)) →
    ∀ j, let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      carrierDividedRescaledNorm ε Q 22
        (cylinderCompressedField P M s n Q a u (.inr (0,j)) - cylinderCut n f) ≤
          ENNReal.ofReal (J*(μ^2+μ*(E+H))) := by
  obtain ⟨δ,Km,hδ,hKm,hMass⟩ := exists_carrierReached_mass_frozen_split (m := 22) M
  obtain ⟨L,hL,hInputs⟩ := exists_reached_liftedCoefficientInputs_split_prices (m := 22) (by decide)
  obtain ⟨δp,Kp,Jp,hδp,hKp,hJp,hPoint⟩ := exists_reached_massSource_liftedGradient_pointwise c
  obtain ⟨Ja,hJa,hAcc⟩ := exists_carrierReached_dividedAcceleration_le_of_split_rows P hK
  let A₀ := Km.toReal*B
  let Ap := Kp*(G+1)
  let A := Ap + ‖auxFourierNormalization‖*A₀
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hAp : 0 ≤ Ap := by dsimp only [Ap]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨C,hC,hDef⟩ := exists_eventually_carrierReachedDuhamel_defect_split_le P M
    (m := 22) (by decide) hA₀ hA hJa
  let d := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  have hd' : d < ∞ := (min_le_right _ _).trans_lt (by norm_num)
  have hdR : 0 < d.toReal := ENNReal.toReal_pos hd.ne' hd'.ne
  let w (S : ℝ) := S^(3/2*γ+1/100 : ℝ)*weakScale S
  have hw : Tendsto w atTop (𝓝 0) := tendsto_weakScale_power (by linarith)
  have hInputSmall := (weakScale_tendsto_zero.const_mul B).add (hw.const_mul (L.toReal*(3+B)))
  have hInvSmall := ((weakScale_tendsto_zero.const_mul A₀).add
    (((weakScale_tendsto_zero.const_mul A).add (hw.const_mul (Km.toReal*(3+B)))).const_mul C))
  simp only [mul_zero,add_zero] at hInputSmall hInvSmall
  refine ⟨2*(A₀+C*A)*Ja+1,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),weakScale_tendsto_zero.eventually_lt_const zero_lt_one,
    weakScale_tendsto_zero.eventually_lt_const hδp, hInputSmall.eventually_lt_const hdR,
    hInvSmall.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)]
    with S hS hμ₁ hμδ hSmallS hInvS
  intro Q _hSQ _hQmax ε μ cap
  have hS₀ := zero_lt_one.trans hS
  have hε : 0 < ε := Real.rpow_pos_of_pos hS₀ _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.le (by linarith)
  have hε' : |ε| ≤ 1 := by rwa [abs_of_pos hε]
  have hμ : 0 < μ := by
    dsimp [μ,weakScale]
    exact mul_pos (Real.rpow_pos_of_pos hS₀ _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hcap : 1 ≤ cap := Real.one_le_rpow hS.le (by norm_num)
  have hCap₀ : 0 ≤ cap := zero_le_one.trans hcap
  let Xcap := (3+B)*(cap*μ)
  let Hmass := Km.toReal*Xcap
  let Fmax := Ja*(4*(cap*μ))
  have hXcap : 0 ≤ Xcap := by dsimp only [Xcap]; positivity
  have hHmass : 0 ≤ Hmass := by dsimp only [Hmass]; positivity
  have hFmax : 0 ≤ Fmax := by dsimp only [Fmax]; positivity
  have hScale : ε^(-3/2 : ℝ)*Xcap = (3+B)*w S := by
    have hExp : ε^(-3/2 : ℝ)*cap = S^(3/2*γ+1/100 : ℝ) := by
      dsimp only [ε,cap]
      rw [← Real.rpow_mul hS₀.le,← Real.rpow_add hS₀]
      congr 1
      ring
    dsimp only [Xcap,w]
    calc
      _ = (3+B)*((ε^(-3/2 : ℝ)*cap)*μ) := by ring
      _ = _ := by rw [hExp]
  have hLowCap : ENNReal.ofReal (B*μ) + L*ENNReal.ofReal (ε^(-3/2 : ℝ))*ENNReal.ofReal Xcap ≤ δ := by
    rw [← ENNReal.ofReal_toReal hL.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      mul_assoc, hScale]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ((ENNReal.ofReal_toReal hd'.ne).le.trans (min_le_left _ _))
    simpa only [mul_assoc,Function.comp_def] using hSmallS.le
  have hAbsorb : A₀*μ+C*(A*μ+Hmass*ε^(-3/2 : ℝ)) ≤ 1/2 := by
    rw [show Hmass*ε^(-3/2 : ℝ) = Km.toReal*((3+B)*w S) by
      rw [← hScale]; dsimp only [Hmass]; ring]
    simpa only [mul_assoc,Function.comp_def] using hInvS.le
  have hBase : Tendsto (fun n : ℕ => 1+(n : ℝ)^2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hTail : Tendsto (fun n : ℕ => Jp*(1+(n : ℝ)^2)⁻¹*B₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul] using ((tendsto_inv_atTop_zero.comp hBase).const_mul Jp).mul_const B₀
  filter_upwards [hDef hε hε₁ s Q hμ hHmass hFmax hAbsorb,
    hTail.eventually_lt_const hμ] with n hn hTailμ
  intro a u g E hE Z z N H p hEcap hHcap hu har hP hM haM hMassNorm hChart haBall hProj
    hg hCompat hEntry hFixed hEntryHigh hRate hRateSup hRows j f
  have hH : 0 ≤ H := norm_nonneg _
  have hμsq : μ^2 ≤ μ := by
    simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁.le hμ.le
  have hμcap : μ ≤ cap*μ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcap hμ.le
  have hHC : H ≤ cap*μ := hHcap.trans (mul_le_mul_of_nonneg_left hμsq hCap₀)
  have hX : H+E+B*μ ≤ Xcap := by
    dsimp only [Xcap]
    nlinarith only [hHC,hEcap,mul_le_mul_of_nonneg_left hμcap hB]
  have hInput (i : Axis) := hInputs hε s n Q i a u (g i) hE (mul_nonneg hB hμ.le) (hg i) (hCompat i)
    (fun k => by simpa only [hProj] using hRate (i.succ,k)) (hEntryHigh i) (hFixed i)
  let h := ENNReal.ofReal (B*μ) + L*ENNReal.ofReal (ε^(-3/2 : ℝ))*ENNReal.ofReal Xcap
  have hh₀ : ENNReal.ofReal (B*μ) ≤ h := le_add_right le_rfl
  obtain ⟨hBr,hDr,hB₀price,hBH,dD,hdD,hdDr,hdDH⟩ := hMass hε' (by omega : 0 < s) n Q a u hLowCap hh₀
    (ENNReal.ofReal_lt_top (r := Xcap)) hM haM
    (modeConjugateSymmetric_configurationSources s n a har u hu) har
    (fun θ x => (hChart θ x).2.1) haBall
    (fun i k => ((hInput i).2 k).trans (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hX))))
    hFixed (fun i k => ((hInput i).1 k).trans (ENNReal.ofReal_le_ofReal hX))
  rw [← ENNReal.ofReal_toReal hKm.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hB₀price hBH
  have hB₀' : carrierDividedCoefficientPrice ε Q 22 (cylinderMassSource M s a) ≤ ENNReal.ofReal (A₀*μ) := by
    simpa only [A₀,mul_assoc] using hB₀price
  let tail (X : ReducedComponent → HarmonicLp 1) :=
    (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum X
  let dA (i : Axis) := normalizedCylinderCoefficientDerivative s (by omega) Q i (tail Z)
  let dA₀ (i : Axis) := normalizedCylinderCoefficientDerivative s (by omega) Q i (tail a)
  have hDA (i : Axis) : ⇑(dA i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (cylinderMassSource M s Z) :=
    normalizedCylinderCoefficientDerivative_ae s (by omega) Q i (tail Z)
  have hDA₀ (i : Axis) : ⇑(dA₀ i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (cylinderMassSource M s a) :=
    normalizedCylinderCoefficientDerivative_ae s (by omega) Q i (tail a)
  obtain ⟨hValue,hGrad⟩ := hPoint P M hs n Q a u g dA hP hM hu har
    (fun θ x => ⟨(hChart θ x).1,(hChart θ x).2.1,((hChart θ x).2.2.trans_lt hμδ),(hChart θ x).2.2⟩)
    hg hCompat hB₀ hEntry (fun i j => hRateSup (i.succ,j)) hDA
  have hPoint' (i : Axis) (θ : ℝ) (x : Space3) :=
    norm_cylinderL1Readout_split_gradient_le ε Q 22 (cylinderMassSource M s Z) (cylinderMassSource M s a)
      i (dA i) (dA₀ i) (dD i) (hDA i) (hDA₀ i) (hdD i) (mul_nonneg hA₀ hμ.le) hB₀' θ x
      (show ‖(cylinderL1Readout 0 θ x (cylinderMassSource M s Z)).re‖ ≤ Ap*μ from
        (hValue θ x).trans (by dsimp only [Ap]; nlinarith only [mul_nonneg hKp (mul_nonneg hG hμ.le)]))
      (show ‖(cylinderL1Readout 0 θ x (dA i)).re‖ ≤ Ap*μ from
        (hGrad i θ x).trans (by
          rw [show Ap*μ = Kp*(G*μ+μ) by dsimp only [Ap]; ring]
          exact mul_le_mul_of_nonneg_left (add_le_add_right hTailμ.le (G*μ)) hKp))
  have hBsup θ x := (hPoint' 0 θ x).1
  have hDsup i θ x := (hPoint' i θ x).2
  have hHX : H ≤ Xcap := (le_add_of_nonneg_right (show 0 ≤ E+B*μ by positivity)).trans
    (by simpa only [add_assoc] using hX)
  have hBH' := hBH.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hHX ENNReal.toReal_nonneg))
  have hdDH' i : carrierRescaledNorm ε 22 (fun l ξ => dD i (l,ξ)) ≤ ENNReal.ofReal Hmass :=
    (hdDH i).trans_eq (by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKm.ne])
  have hInst := hAcc (by omega : 0 < s) n ε Q 22 a u j hμ.le hμ₁.le hE hH
    (fun b => hRate (b,j)) (hRows j).1 (hRows j).2.1 (hRows j).2.2
  have hCapPrice : carrierDividedRescaledNorm ε Q 22 f ≤ ENNReal.ofReal Fmax := by
    apply hInst.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hJa))
    linarith only [hHC,hEcap,hμcap]
  have hdD' (i : Axis) : ↑↑(dD i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i
      (⇑(cylinderMassSource M s Z - cylinderMassSource M s a)) := by
    filter_upwards [hdD i,Lp.coeFn_sub (cylinderMassSource M s Z) (cylinderMassSource M s a)] with p hp hsub
    change dD i p = auxModeMultiplier Q i p.1 p.2 * (cylinderMassSource M s Z - cylinderMassSource M s a) p
    rw [hp]
    simp only [cylinderDerivativeDensity, hsub, Pi.sub_apply]
    rfl
  refine hn a u j hE hH hMassNorm hB₀' ⟨dD,hdD',hBr,hDr,hdDr,?_,?_,hBH',hdDH'⟩
    (cylinderReducedAcceleration_fourierReal P s n Q a u hu har hP (fun θ x => (hChart θ x).1) j)
    hCapPrice hInst
  · intro θ x
    simpa only [cylinderL1Readout_apply,A,mul_add,add_mul,mul_assoc] using hBsup θ x
  · intro i θ x
    simpa only [cylinderL1Readout_apply,A,mul_add,add_mul,mul_assoc] using hDsup i θ x

end QG.Scalar.Geometry.AuxiliaryPrice
