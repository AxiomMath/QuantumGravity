import QG.Scalar.Fields.Energy.Traces.PhysicalTraceFittedQuartet
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeStage
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceEnergyCutoffLegs

/-! The literal installed fitted energy, with three deterministic energy derivatives. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
  NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol NativePairCoherent
open ScalarModel.BH (Schedule units)
open private linear_jet_le fitted_bilinear_jets from QG.Scalar.Fields.Energy.Traces.PhysicalTraceFittedQuartet
open private nativeEnergyScreen from QG.Scalar.Fields.Energy.Traces.PhysicalTraceEnergyCutoffLegs
open private normAmp_scalar_part_le from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth
open private physicalTrace_translate_pair_congr physicalTrace_translate_label_congr
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceGerm

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {s : Schedule} {j : ℕ} {b : ℝ}

private theorem fitRep_norm (z : SignedFreeNativeEnergy b) :
    normAmp (toEnergy units (signedFreeNativeEnergyRep z)) ≤ ‖z‖ :=
  (signedFreeNativeEnergyRep_norm z).le

private theorem fitRep_scalar_energy_eq (z : SignedFreeNativeEnergy b) :
    toEnergy units (scalar (signedFreeNativeEnergyRep z)) =
      scalar (toEnergy units (signedFreeNativeEnergyRep z)) := by
  funext k c
  cases c <;> simp [scalar, toEnergy, weightedAmp]

private def fitProjection (S : Stage s j) (y : Space3) :
    SignedFreeNativeEnergy b →L[ℝ] NativeCollarEnergySpace S :=
  physicalTrace_energyMap signedFreeNativeEnergyRep signedFreeNativeEnergyRep_energy_valid
    fitRep_norm signedFreeNativeEnergyRep_add signedFreeNativeEnergyRep_smul S y

private theorem fitProjection_apply (S₀ : Stage s j) (y : Space3) (z : SignedFreeNativeEnergy b) :
    fitProjection (nativeRadialScalarStage S₀) y z =
      nativeCollarProjectedLabel (nativeRadialScalarStage S₀)
        (DS.translate y (signedFreeNativeEnergyRep z)) :=
  physicalTrace_energyMap_apply _ _ _ _ _ _ rfl y z

private theorem fitProjection_continuous (S₀ : Stage s j) :
    Continuous (fitProjection (b := b) (nativeRadialScalarStage S₀)) :=
  physicalTrace_energyMap_continuous _ _ _ _ _ _ rfl

private theorem fitProjection_norm (S₀ : Stage s j) (y : Space3) :
    ‖fitProjection (b := b) (nativeRadialScalarStage S₀) y‖ ≤ 2 :=
  physicalTrace_energyMap_norm_le _ _ _ _ _ _ rfl
    (nativeRadialScalarStage_project S₀) signedFreeNativeEnergyRep_valid y

private theorem fitFree_jets (S : Stage s j) :
    ContDiff ℝ 3 (fun z : SignedFreeNativeEnergy b =>
      regularEnergyNativeFree S (signedFreeNativeEnergyRep z)) ∧
    ∀ m ≤ 3, ∀ z : SignedFreeNativeEnergy b,
      ‖iteratedFDeriv ℝ m (fun w => regularEnergyNativeFree S (signedFreeNativeEnergyRep w)) z‖ ≤
        8 * (1 + ‖z‖) ^ 2 := by
  let w (k : Space3) := S.taper ‖k‖
  have ht : Continuous S.taper := by
    have ht' : Continuous (fun t => 1 - (1 - S.taper t)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using ht'
  have hw : Measurable w := ht.measurable.comp measurable_norm
  have hW (k) : |w k| ≤ 1 :=
    (abs_of_nonneg (taper_interval S ‖k‖).1).trans_le (taper_interval S ‖k‖).2
  let W := (normalTraceWeight hw zero_le_one hW).comp (nativeEnergyScreen b)
  have hNorm : ‖W‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun z => normalTrace_weight_bound hw zero_le_one hW (nativeEnergyScreen b z)
  have hRep (z : SignedFreeNativeEnergy b) : frameRep (W z) =ᵐ[volume]
      toEnergy units (weightedAmp (signedFreeNativeEnergyRep z) w) := by
    refine (normalTrace_weight_rep hw zero_le_one hW (nativeEnergyScreen b z)).trans ?_
    filter_upwards [signedFreeNativeEnergyRep_energy z] with k hk
    change weightAmp w (frameRep (z : RealFrameAmbient)) k = _
    rw [weightAmp, ← hk]
    funext i
    simp only [toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, mul_comm (w k : ℂ), mul_assoc]
  have hf (z : SignedFreeNativeEnergy b) : regularEnergyNativeFree S (signedFreeNativeEnergyRep z) =
      ⟪W z, W z⟫_ℝ := by
    have hNormRep : normAmp (frameRep (W z)) = ‖W z‖ :=
      (ampLp_norm (screen_valid _)).symm.trans (congrArg norm (screen_rep _))
    rw [regularEnergyNativeFree, ScalarModel.BH.e₀, real_inner_self_eq_norm_sq, ← hNormRep, normAmp, normAmp,
      realFrame_pair_congr (hRep z) (hRep z)]
  simp_rw [hf]
  let p : screenSpace →L[ℝ] screenSpace →L[ℝ] ℝ := innerSL ℝ
  change ContDiff ℝ 3 (fun z => p (W z) (W z)) ∧
    ∀ m ≤ 3, ∀ z, ‖iteratedFDeriv ℝ m (fun z => p (W z) (W z)) z‖ ≤ _
  refine ⟨(p.contDiff.comp W.contDiff).clm_apply W.contDiff, fun m hm z => ?_⟩
  have hJet (k : ℕ) (_hk : k ≤ 3) : ‖iteratedFDeriv ℝ k W z‖ ≤ 1 + ‖z‖ :=
    (linear_jet_le W z k).trans (mul_le_of_le_one_left (by positivity) hNorm)
  simpa only [pow_two] using
    fitted_bilinear_jets p (norm_innerSL_le ℝ) W.contDiff W.contDiff z hJet hJet m hm

/-- The native scalar fitted energy with the stage's free term, the original
exterior translated probes and the installed projected collar. -/
def physicalTraceNativeFitSymbol (S₀ : Stage s j)
    (β : NativeCollarEnergySpace (nativeRadialScalarStage S₀) → ℝ)
    (z : SignedFreeNativeEnergy b) : ℝ :=
  let S := nativeRadialScalarStage S₀
  let u := signedFreeNativeEnergyRep z
  regularEnergyNativeFree S u + ∫ y : Space3,
    (regularEnergyProbePower S.probe (DS.translate y u)) ^ 2 *
      β (nativeCollarProjectedLabel S (DS.translate y u))

/-- A uniform jet price through order three with four original probe prices,
two of them measured by Plancherel, and the installed projection price two. -/
def physicalTraceNativeFitPrice (S₀ : Stage s j) (B : ℕ → ℝ) (R : ℝ) : ℝ :=
  let S := nativeRadialScalarStage S₀
  let K := registeredTraceProbePrice S
  8 * (1 + R) ^ 2 + (2 * (S.count : ℝ)) ^ 2 *
    (4096 * ((2 * Real.pi) ^ (3 : ℕ) * K ^ 4) *
      (∑ m ∈ Finset.range 4, |B m| * (2 : ℝ) ^ m) * (1 + R) ^ 4)

/-- The full fitted symbol has three energy derivatives priced by the
actual exterior readouts and the given derivative bounds of the collar. -/
theorem physicalTraceNativeFitSymbol_jets (S₀ : Stage s j)
    (β : NativeCollarEnergySpace (nativeRadialScalarStage S₀) → ℝ)
    (hβ : ContDiff ℝ 3 β) (B : ℕ → ℝ) (hB : ∀ m ≤ 3, ∀ p, ‖iteratedFDeriv ℝ m β p‖ ≤ B m) :
    ContDiff ℝ 3 (physicalTraceNativeFitSymbol (b := b) S₀ β) ∧
      ∀ m ≤ 3, ∀ z : SignedFreeNativeEnergy b,
        ‖iteratedFDeriv ℝ m (physicalTraceNativeFitSymbol S₀ β) z‖ ≤
          physicalTraceNativeFitPrice S₀ B ‖z‖ := by
  let S := nativeRadialScalarStage S₀
  let Q := fitProjection (b := b) S
  let U := SignedFreeNativeEnergy b
  let ι := Fin S.count × Bool
  let K := registeredTraceProbePrice S
  let J := Real.sqrt ((2 * Real.pi) ^ (3 : ℕ)) * K
  let C := ∑ m ∈ Finset.range 4, |B m| * (2 : ℝ) ^ m
  let l (a : ι) (z : U) (y : Space3) := physicalTraceProbe S a y (signedFreeNativeEnergyRep z)
  have hEnergy (z : U) : Amplitude (toEnergy units (scalar (signedFreeNativeEnergyRep z))) := by
    rw [fitRep_scalar_energy_eq]
    exact amplitude_scalar_part (signedFreeNativeEnergyRep_energy_valid z)
  have hNorm (z : U) : normAmp (toEnergy units (scalar (signedFreeNativeEnergyRep z))) ≤ ‖z‖ := by
    rw [fitRep_scalar_energy_eq]
    exact (normAmp_scalar_part_le (signedFreeNativeEnergyRep_energy_valid z)).trans (fitRep_norm z)
  have hRead (a : ι) :=
    physicalTrace_probe_energy_profiles S a signedFreeNativeEnergyRep
      signedFreeNativeEnergyRep_valid hEnergy hNorm signedFreeNativeEnergyRep_add
      signedFreeNativeEnergyRep_smul
  choose L V hL hV hLRep hVRep using hRead
  let I (a : ι × ι) (z : U) := ∫ y : Space3, (l a.1 z y * l a.1 z y) *
    (l a.2 z y * l a.2 z y) * β (Q y z)
  have hQMeas : AEStronglyMeasurable Q volume :=
    (fitProjection_continuous (b := b) S₀).comp_aestronglyMeasurable aestronglyMeasurable_id
  have hI (a : ι × ι) := physicalTrace_fitted_quartet_jets β hβ B hB Q hQMeas
    (by norm_num : 0 ≤ (2 : ℝ)) (fitProjection_norm (b := b) S₀)
    (L a.1) (V a.2) (l a.1) (l a.2) (hLRep a.1) (hVRep a.2)
  let free (z : U) := regularEnergyNativeFree S (signedFreeNativeEnergyRep z)
  have hEq : physicalTraceNativeFitSymbol (b := b) S₀ β = free + fun z => ∑ a, I a z := by
    funext z
    change free z + (∫ y : Space3, _) = free z + ∑ a, I a z
    congr 1
    rw [← integral_finsetSum _ (fun a _ => (hI a).2.1 z)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change (regularEnergyProbePower S.probe (DS.translate y (signedFreeNativeEnergyRep z))) ^ 2 *
        β (nativeCollarProjectedLabel S (DS.translate y (signedFreeNativeEnergyRep z))) =
        ∑ a : ι × ι, (l a.1 z y * l a.1 z y) *
          (l a.2 z y * l a.2 z y) * β (Q y z)
      have hQRead : Q y z = nativeCollarProjectedLabel S (DS.translate y (signedFreeNativeEnergyRep z)) :=
        fitProjection_apply S₀ y z
      rw [← hQRead, physicalTrace_probeQuartets, Fintype.sum_prod_type (α₁ := ι) (α₂ := ι)]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
      simp [Fin.prod_univ_four, physicalTraceQuartet, l, mul_assoc]
  obtain ⟨hf, hfPrice⟩ := fitFree_jets (b := b) S
  have hIS : ContDiff ℝ 3 (fun z => ∑ a, I a z) := ContDiff.sum fun a _ => (hI a).1
  rw [hEq]
  refine ⟨hf.add hIS, fun m hm z => ?_⟩
  have hm' : (m : ℕ∞ω) ≤ 3 := by exact_mod_cast hm
  rw [iteratedFDeriv_add (hf.of_le hm') (hIS.of_le hm'), Pi.add_apply,
    iteratedFDeriv_fun_sum_apply (fun a _ => ((hI a).1.of_le hm').contDiffAt)]
  refine (norm_add_le _ _).trans (add_le_add (hfPrice m hm z) ?_)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (by positivity)
  have hL' (a : ι) : ‖L a‖ ≤ J := hL a
  have hV' (a : ι) : ‖V a‖ ≤ K := hV a
  have hJK : J ^ 2 * K ^ 2 = (2 * Real.pi) ^ (3 : ℕ) * K ^ 4 := by
    dsimp only [J]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  let D := 4096 * ((2 * Real.pi) ^ (3 : ℕ) * K ^ 4) * C * (1 + ‖z‖) ^ 4
  have hBound (a : ι × ι) : ‖iteratedFDeriv ℝ m (I a) z‖ ≤ D := by
    refine ((hI a).2.2 m hm z).trans ?_
    change 4096 * (‖L a.1‖ ^ 2 * ‖V a.2‖ ^ 2) * C * (1 + ‖z‖) ^ 4 ≤ D
    dsimp only [D]
    rw [← hJK]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) (hL' _) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hV' _) 2) (sq_nonneg _) (sq_nonneg _))
        (by norm_num)) hC) (by positivity)
  have hCard : (Fintype.card (ι × ι) : ℝ) = (2 * (S.count : ℝ)) ^ 2 := by
    simp only [ι, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    ring
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (fun a _ => hBound a)).trans_eq ?_
  change (∑ _a : ι × ι, D) = (2 * (S.count : ℝ)) ^ 2 * D
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard]

/-- Recover the full literal fitted germ at each admitted high-band input.
The free term and all the exterior readouts use the same Fourier representative. -/
theorem physicalTraceNativeFitSymbol_germ (S₀ : Stage s j)
    (β : NativeCollarEnergySpace (nativeRadialScalarStage S₀) → ℝ) (F : Amp → ℝ)
    (z : SignedFreeNativeEnergy b) (u : Amp) (hb : 2 ≤ s.band j)
    (hHigh : signedFreeNativeEnergyRep z =ᵐ[volume] registeredTrace_highBand (s.band j) u)
    (hInactive : let S := nativeRadialScalarStage S₀
      ∀ p, nativeCollarPower S p ≤ S.edge → β p = 0)
    (hIn : let S := nativeRadialScalarStage S₀
      ∀ y ∈ closedBall (0 : Space3) (s.band j),
        β =ᶠ[𝓝 (nativeCollarProjectedLabel S (DS.translate y u))]
          nativeCollarLiteralQuotient S F)
    (hExt : let S := nativeRadialScalarStage S₀
      ∀ y ∉ closedBall (0 : Space3) (s.band j),
        probePower S.probe (S.project (DS.translate y u)) ≤ S.edge / 2) :
    let S := nativeRadialScalarStage S₀
    physicalTraceNativeFitSymbol S₀ β =ᶠ[𝓝 z] fun v =>
      regularNativeEnergySymbol S.probe (regularEnergyNativeFree S)
        (regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)) S.project
        (signedFreeNativeEnergyRep v) := by
  classical
  intro S
  let rep (v : SignedFreeNativeEnergy b) :=
    Function.update signedFreeNativeEnergyRep z (registeredTrace_highBand (s.band j) u) v
  have hre (v : SignedFreeNativeEnergy b) : rep v =ᵐ[volume] signedFreeNativeEnergyRep v := by
    by_cases h : v = z
    · simpa only [rep, h, Function.update_self] using hHigh.symm
    · simp only [rep, Function.update_of_ne h]
      exact EventuallyEq.rfl
  have hPow (v : SignedFreeNativeEnergy b) (y : Space3) :
      regularEnergyProbePower S.probe (DS.translate y (rep v)) =
        regularEnergyProbePower S.probe (DS.translate y (signedFreeNativeEnergyRep v)) := by
    simp only [regularEnergyProbePower, physicalTrace_translate_pair_congr _ y (hre v)]
  have hProj (v : SignedFreeNativeEnergy b) (y : Space3) :
      S.project (DS.translate y (rep v)) = S.project (DS.translate y (signedFreeNativeEnergyRep v)) := by
    change amplitude S (projectCoefficients S (label S.modes (DS.translate y (rep v)))) =
      amplitude S (projectCoefficients S (label S.modes (DS.translate y (signedFreeNativeEnergyRep v))))
    rw [physicalTrace_translate_label_congr S y (hre v)]
  have hEq (v : SignedFreeNativeEnergy b) (y : Space3) :
      fitProjection S y v = nativeCollarProjectedLabel S (DS.translate y (rep v)) :=
    (fitProjection_apply S₀ y v).trans (physicalTrace_translate_projected_congr S y (hre v)).symm
  have hCont : Continuous (fun y => fitProjection S y z) := (fitProjection_continuous S₀).clm_apply continuous_const
  have hGerm := registeredTrace_native_integral_germ S rfl hb β F u z rep
    (Function.update_self ..) (fitProjection S) hEq (fitProjection_norm (b := b) S₀)
    hCont hInactive hIn hExt
  filter_upwards [hGerm] with v hv
  have hv' : (∫ y : Space3, (regularEnergyProbePower S.probe (DS.translate y (signedFreeNativeEnergyRep v))) ^ 2 *
      β (nativeCollarProjectedLabel S (DS.translate y (signedFreeNativeEnergyRep v)))) =
      ∫ y : Space3, (regularEnergyProbePower S.probe (DS.translate y (signedFreeNativeEnergyRep v))) ^ 2 *
        regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
          (S.project (DS.translate y (signedFreeNativeEnergyRep v))) := by
    have hQRead (y : Space3) : fitProjection S y v =
        nativeCollarProjectedLabel S (DS.translate y (signedFreeNativeEnergyRep v)) :=
      fitProjection_apply S₀ y v
    simpa only [hPow, hProj, hQRead] using hv
  exact congrArg (regularEnergyNativeFree S (signedFreeNativeEnergyRep v) + ·) hv'

end QG.Scalar.Fields
