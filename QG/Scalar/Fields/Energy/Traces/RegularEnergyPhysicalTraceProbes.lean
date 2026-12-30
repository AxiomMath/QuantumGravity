import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarTraceThrough
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceHessian
import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceCoefficient
import Mathlib.Analysis.Complex.OperatorNorm
import QG.Scalar.Fields.Operators.LabelDual

/-! The actual real exterior factors before the projected quotient. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap Metric Set
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry NativePairCoherent
open ScalarModel.BH (Schedule units)
open private pair_scalar from QG.Scalar.Geometry.CalibrationNative.NativeAperture
open private amplitude_translated normAmp_translate_exact normAmp_scalar_part_le
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private scalar_annular_bound scalar_probe_product_memLp from QG.Scalar.Geometry.Radial.Mesh.RadialActivationFractionCost
open private scalar_probe_pair_continuous from QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles
open private norm_toLp_sq from QG.Scalar.Geometry.Radial.Mesh.RadialActivationFractionCost

variable {s : Schedule} {j : ℕ}

def physicalTraceQuadrature (q : Bool) : ℂ →L[ℝ] ℝ :=
  if q then Complex.imCLM else Complex.reCLM

theorem physicalTraceQuadrature_norm (q : Bool) : ‖physicalTraceQuadrature q‖ ≤ 1 := by
  cases q <;> simp [physicalTraceQuadrature, Complex.reCLM_norm, Complex.imCLM_norm]

def physicalTraceProbe (S : Stage s j) (a : Fin S.count × Bool) (y : Space3) (z : Amp) : ℝ :=
  physicalTraceQuadrature a.2 (pairAmp (S.probe a.1) (DS.translate y z))

def physicalTraceQuartet (S : Stage s j) (a b : Fin S.count × Bool)
    (y : Space3) (z : Amp) : Fin 4 → ℝ :=
  ![physicalTraceProbe S a y z, physicalTraceProbe S a y z,
    physicalTraceProbe S b y z, physicalTraceProbe S b y z]

/-- The actual uncompressed exterior probe power, squared, has exactly the
ordered quartets of real and imaginary probe quadratures. -/
theorem physicalTrace_probeQuartets (S : Stage s j) (y : Space3) (z : Amp) :
    (regularEnergyProbePower S.probe (DS.translate y z)) ^ 2 =
      ∑ a, ∑ b, ∏ i, physicalTraceQuartet S a b y z i := by
  have hp : regularEnergyProbePower S.probe (DS.translate y z) =
      ∑ a : Fin S.count × Bool, (physicalTraceProbe S a y z) ^ 2 := by
    rw [regularEnergyProbePower, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [physicalTraceProbe, physicalTraceQuadrature, Bool.false_eq_true, ↓reduceIte,
      Complex.reCLM_apply, Complex.imCLM_apply, Fintype.sum_bool]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hp, pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [Fin.prod_univ_four, physicalTraceQuartet, pow_two, mul_assoc]

private theorem physicalTrace_norm_toLp_real_sq {f : Space3 → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [Lp.norm_toLp, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [Real.rpow_two, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ‖f x‖)

private theorem physicalTrace_probe_profiles {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Stage s j) (a : Fin S.count × Bool) (rep : E → Amp)
    (hRep : ∀ z, Amplitude (rep z))
    (hAdd : ∀ u v, rep (u + v) =ᵐ[volume] rep u + rep v)
    (hSmul : ∀ (r : ℝ) u, rep (r • u) =ᵐ[volume] (r : ℂ) • rep u)
    {K J : ℝ} (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hG : ∀ z, let g (y : Space3) := pairAmp (S.probe a.1) (scalar (DS.translate y (rep z)))
      MemLp g 2 volume ∧ (∀ y, ‖g y‖ ≤ K * ‖z‖) ∧ (∫ y, ‖g y‖ ^ (2 : ℕ)) ≤ (J * ‖z‖) ^ 2) :
    ∃ L : E →L[ℝ] Lp ℝ 2 (volume : Measure Space3),
    ∃ B : E →L[ℝ] Lp ℝ ⊤ (volume : Measure Space3),
      ‖L‖ ≤ J ∧
      ‖B‖ ≤ K ∧
      (∀ z, ⇑(L z) =ᵐ[volume] fun y => physicalTraceProbe S a y (rep z)) ∧
      ∀ z, ⇑(B z) =ᵐ[volume] fun y => physicalTraceProbe S a y (rep z) := by
  let f (z : E) (y : Space3) := physicalTraceProbe S a y (rep z)
  have hF (z : E) (y : Space3) :
      f z y = physicalTraceQuadrature a.2 (pairAmp (S.probe a.1) (scalar (DS.translate y (rep z)))) :=
    congrArg (physicalTraceQuadrature a.2) (pair_scalar (S.probes a.1).2 _).symm
  let g (z : E) (y : Space3) := pairAmp (S.probe a.1) (scalar (DS.translate y (rep z)))
  have h2 (z : E) : MemLp (f z) 2 volume := by
    exact MemLp.ae_eq (.of_forall fun y => (hF z y).symm)
      ((physicalTraceQuadrature a.2).comp_memLp' (hG z).1)
  have hAbs (z : E) (y : Space3) : ‖f z y‖ ≤ ‖g z y‖ := by
    rw [hF]
    exact ((physicalTraceQuadrature a.2).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (physicalTraceQuadrature_norm a.2) (norm_nonneg _)).trans_eq
        (one_mul _))
  have hTop (z : E) : MemLp (f z) ⊤ volume :=
    memLp_top_of_bound (h2 z).aestronglyMeasurable (K * ‖z‖) (.of_forall fun y =>
      (hAbs z y).trans ((hG z).2.1 y))
  have hPlus (u v : E) (y : Space3) : f (u + v) y = f u y + f v y := by
    unfold f physicalTraceProbe
    rw [← pairAmp_translate_probe, ← pairAmp_translate_probe, ← pairAmp_translate_probe]
    rw [realFrame_pair_congr EventuallyEq.rfl (hAdd u v),
      pair_add_right (hRep u) (hRep v) (amplitude_translated (S.probes a.1).1.1 (-y)), map_add]
  have hScale (r : ℝ) (u : E) (y : Space3) : f (r • u) y = r • f u y := by
    unfold f physicalTraceProbe
    rw [← pairAmp_translate_probe, ← pairAmp_translate_probe,
      realFrame_pair_congr EventuallyEq.rfl (hSmul r u), pair_smul_right]
    change physicalTraceQuadrature a.2 (r • pairAmp _ _) = _
    rw [map_smul]
  let lift (p : ℝ≥0∞) (hLp : ∀ z, MemLp (f z) p volume) : E →ₗ[ℝ] Lp ℝ p volume :=
    { toFun := fun z => (hLp z).toLp (f z)
      map_add' := fun u v => Lp.ext (by
        filter_upwards [(hLp (u + v)).coeFn_toLp, (hLp u).coeFn_toLp, (hLp v).coeFn_toLp,
          Lp.coeFn_add ((hLp u).toLp (f u)) ((hLp v).toLp (f v))] with y huv hu hv hadd
        exact huv.trans ((hPlus u v y).trans (by simp only [hadd, Pi.add_apply, hu, hv])))
      map_smul' := fun r u => Lp.ext (by
        filter_upwards [(hLp (r • u)).coeFn_toLp, (hLp u).coeFn_toLp,
          Lp.coeFn_smul r ((hLp u).toLp (f u))] with y hru hu hs
        exact hru.trans ((hScale r u y).trans (by
          simp only [RingHom.id_apply, hs, Pi.smul_apply, hu]))) }
  have hL (z : E) : ‖lift 2 h2 z‖ ≤ J * ‖z‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity : 0 ≤
      J * ‖z‖) (by decide : (2 : ℕ) ≠ 0)).mp
    change ‖(h2 z).toLp (f z)‖ ^ 2 ≤ _
    rw [physicalTrace_norm_toLp_real_sq]
    calc
      _ ≤ ∫ y, ‖g z y‖ ^ (2 : ℕ) := integral_mono
        ((memLp_two_iff_integrable_sq_norm (h2 z).aestronglyMeasurable).mp (h2 z))
        ((memLp_two_iff_integrable_sq_norm (hG z).1.aestronglyMeasurable).mp (hG z).1)
        (fun y => pow_le_pow_left₀ (norm_nonneg _) (hAbs z y) _)
      _ ≤ _ := (hG z).2.2
  have hB (z : E) : ‖lift ⊤ hTop z‖ ≤ K * ‖z‖ := by
    apply registeredTrace_LInf_bound (by positivity)
    filter_upwards [(hTop z).coeFn_toLp] with y hy
    change ((hTop z).toLp (f z)) y = _ at hy
    change ‖((hTop z).toLp (f z)) y‖ ≤ _
    rw [hy]
    exact (hAbs z y).trans ((hG z).2.1 y)
  let L := (lift 2 h2).mkContinuous _ hL
  let B := (lift ⊤ hTop).mkContinuous _ hB
  exact ⟨L, B, (lift 2 h2).mkContinuous_norm_le (by positivity) hL,
    (lift ⊤ hTop).mkContinuous_norm_le hK hB, fun z => (h2 z).coeFn_toLp,
    fun z => (hTop z).coeFn_toLp⟩

/-- Both Lebesgue realizations of each original exterior readout in a native
energy chart. The amplitude representative can be any a.e. linear section
whose scalar energy norm is bounded by the coordinate norm. -/
theorem physicalTrace_probe_energy_profiles {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Stage s j) (a : Fin S.count × Bool) (rep : E → Amp)
    (hRep : ∀ z, Amplitude (rep z)) (hEnergy : ∀ z, Amplitude (toEnergy units (scalar (rep z))))
    (hNorm : ∀ z, normAmp (toEnergy units (scalar (rep z))) ≤ ‖z‖)
    (hAdd : ∀ u v, rep (u + v) =ᵐ[volume] rep u + rep v)
    (hSmul : ∀ (r : ℝ) u, rep (r • u) =ᵐ[volume] (r : ℂ) • rep u) :
    ∃ L : E →L[ℝ] Lp ℝ 2 (volume : Measure Space3),
    ∃ B : E →L[ℝ] Lp ℝ ⊤ (volume : Measure Space3),
      ‖L‖ ≤ Real.sqrt ((2 * Real.pi) ^ (3 : ℕ)) * registeredTraceProbePrice S ∧
      ‖B‖ ≤ registeredTraceProbePrice S ∧
      (∀ z, ⇑(L z) =ᵐ[volume] fun y => physicalTraceProbe S a y (rep z)) ∧
      ∀ z, ⇑(B z) =ᵐ[volume] fun y => physicalTraceProbe S a y (rep z) := by
  let K := registeredTraceProbePrice S
  have hK : 0 ≤ K := registeredTraceProbePrice_nonneg S
  apply physicalTrace_probe_profiles S a rep hRep hAdd hSmul hK (by positivity)
  intro z
  have h := registeredTrace_installed_annular_profile S a.1 (hRep z) (hEnergy z)
  refine ⟨h.1, fun y => (h.2.1 y).trans (mul_le_mul_of_nonneg_left (hNorm z) hK), h.2.2.trans ?_⟩
  change (2 * Real.pi) ^ (3 : ℕ) * (K ^ 2 * normAmp (toEnergy units (scalar (rep z))) ^ 2) ≤ _
  let P := (2 * Real.pi) ^ (3 : ℕ)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  change P * (K ^ 2 * normAmp (toEnergy units (scalar (rep z))) ^ 2) ≤ ((Real.sqrt P * K) * ‖z‖) ^ 2
  rw [mul_pow (Real.sqrt P * K), mul_pow (Real.sqrt P) K, Real.sq_sqrt hP, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hNorm z) _) (sq_nonneg K)) (by positivity)

/-- The unweighted screened amplitude chart has both original translated
profiles on spatial Lebesgue measure. They agree with the same readouts
used in the deterministic energy chart. -/
theorem physicalTrace_probe_amplitude_profiles (S : Stage s j) (a : Fin S.count × Bool) :
    ∃ L : screenSpace →L[ℝ] Lp ℝ 2 (volume : Measure Space3),
    ∃ B : screenSpace →L[ℝ] Lp ℝ ⊤ (volume : Measure Space3),
      (∀ z, ⇑(L z) =ᵐ[volume] fun y => physicalTraceProbe S a y (frameRep z)) ∧
      ∀ z, ⇑(B z) =ᵐ[volume] fun y => physicalTraceProbe S a y (frameRep z) := by
  let K := normAmp (S.probe a.1)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  obtain ⟨C, hC, hBound⟩ := scalar_annular_bound (S.probes a.1).1
  let J := Real.sqrt ((2 * Real.pi) ^ (3 : ℕ)) * C
  have hJ : 0 ≤ J := mul_nonneg (Real.sqrt_nonneg _) hC
  have hAdd (u v : screenSpace) :
      frameRep (u + v : screenSpace) =ᵐ[volume] frameRep u + frameRep v := frameRep_add _ _
  have hSmul (r : ℝ) (u : screenSpace) :
      frameRep (r • u : screenSpace) =ᵐ[volume] (r : ℂ) • frameRep u := frameRep_smul _ _
  obtain ⟨L, B, _, _, hL, hB⟩ := physicalTrace_probe_profiles S a (fun z : screenSpace => frameRep z)
    screen_valid hAdd hSmul hK hJ (K := K) (J := J) (by
      intro z
      let w := frameRep z
      let g (y : Space3) := pairAmp (S.probe a.1) (scalar (DS.translate y w))
      have hw := screen_valid z
      have hA : normAmp w = ‖z‖ := by rw [← ampLp_norm hw, screen_rep z]; rfl
      obtain ⟨hInt, hEq⟩ := scalar_probe_translation_power_integral (S.probes a.1).1 hw
      have hg : MemLp g 2 volume := (memLp_two_iff_integrable_sq_norm
        (scalar_probe_pair_continuous (S.probes a.1).1.1 hw).aestronglyMeasurable).2 hInt
      refine ⟨hg, fun y => ?_, ?_⟩
      · change ‖pairAmp (S.probe a.1) (scalar (DS.translate y w))‖ ≤ K * ‖z‖
        rw [QG.Canonical.BH.FractionSymbol.scalar_translate]
        have ht := pair_bound (S.probes a.1).1.1 (amplitude_translated (amplitude_scalar_part hw) y)
        rw [normAmp_translate_exact] at ht
        rw [← hA]
        exact ht.trans (mul_le_mul_of_nonneg_left (normAmp_scalar_part_le hw) hK)
      · rw [hEq]
        let P := (2 * Real.pi) ^ (3 : ℕ)
        have hP : 0 ≤ P := by dsimp only [P]; positivity
        change P * (∫ k, ‖S.probe a.1 k sc‖ ^ 2 * ‖w k sc‖ ^ 2) ≤ ((Real.sqrt P * C) * ‖z‖) ^ 2
        rw [mul_pow (Real.sqrt P * C), mul_pow (Real.sqrt P) C, Real.sq_sqrt hP, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hP
        have hz := (memLp_two_iff_integrable_sq_norm (hw.1 sc).aestronglyMeasurable).mp (hw.1 sc)
        have hp := (memLp_two_iff_integrable_sq_norm
          (scalar_probe_product_memLp (S.probes a.1).1 hw).aestronglyMeasurable).mp
          (scalar_probe_product_memLp (S.probes a.1).1 hw)
        simp only [norm_mul, Complex.norm_conj, mul_pow] at hp
        have hn : ∫ k, ‖w k sc‖ ^ 2 = normAmp (scalar w) ^ 2 := by
          rw [normAmp_scalar_eq_lpNorm hw,
            lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
              (hw.1 sc).aestronglyMeasurable, ENNReal.toReal_ofNat]
          simp only [Real.rpow_two, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
          exact (Real.sq_sqrt (integral_nonneg fun k => sq_nonneg ‖w k sc‖)).symm
        calc
          _ ≤ ∫ k, C ^ 2 * ‖w k sc‖ ^ 2 := integral_mono hp (hz.const_mul _) (fun k =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hBound k) _) (sq_nonneg _))
          _ = C ^ 2 * normAmp (scalar w) ^ 2 := by rw [integral_const_mul, hn]
          _ ≤ _ := by
            rw [← hA]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) (normAmp_scalar_part_le hw) _) (sq_nonneg _))
  exact ⟨L, B, hL, hB⟩

end QG.Scalar.Fields
