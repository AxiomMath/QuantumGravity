import QG.Scalar.Dynamics.Einstein.Rotations.SecantScale
import QG.Scalar.Dynamics.Einstein.MarkedWords.ClearSecant
import QG.Scalar.Dynamics.Einstein.MarkedWords.PlacedTaylor
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbePrice

/-! Transfer of the two shell and square tests through a single
differentiation. Apply them on both ends of a short chord of the
same physical group, before dividing by its length. -/

noncomputable section

open Set
open QG.Witness QG.Approximation
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private reached_wait_capped_power from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {R : ShiftRows c}
  {U W : ℝ → Unitary completedHilbert completedHilbert} {K q : ℝ}

private theorem high_order_six (R : ShiftRows c) (hU : R.OrdinaryBlock U) (hK : 1 ≤ K) :
    ∃ C ≥ (0:ℝ), ∀ L ≥ (1:ℝ), ∀ j v, R.Under (K*r j) v →
      (base c).F.energy.graphBound (46/15) (U L v) (C*(r j^(10:ℝ)*‖v‖)) := by
  obtain ⟨M,hM,cap⟩ := R.under_clipped_caps hK
  obtain ⟨D,hD,step⟩ := hU.2 6 (by norm_num)
  let E := (base c).F.energy
  have hE := (freeOrbit (base c).F c.quantum).positive
  refine ⟨D*(1+M)^(6:ℝ),by positivity,?_⟩
  intro L hL j v hv
  have hj := r_one_le j
  have hj₀ := zero_le_one.trans hj
  obtain ⟨a,ha,haN⟩ := reached_wait_capped_power E hE
    (by positivity : 0 ≤ M*r j^(5/3:ℝ)) (by norm_num : (0:ℝ) ≤ 6) (cap j v hv).1
  obtain ⟨b,hb,hbN⟩ := step L hL v a ha
  obtain ⟨y,hy,hyN⟩ := powerMono hE (by norm_num : (46/15:ℝ) ≤ 6) hb
  have he : (1+M*r j^(5/3:ℝ))^(6:ℝ) ≤ (1+M)^(6:ℝ)*r j^(10:ℝ) := by
    have hOne := Real.one_le_rpow hj (by norm_num : (0:ℝ) ≤ 5/3)
    rw [show (10:ℝ) = 5/3*6 by norm_num, Real.rpow_mul hj₀,
      ← Real.mul_rpow (by positivity) (by positivity),add_mul,one_mul]
    exact Real.rpow_le_rpow (by positivity) (add_le_add hOne le_rfl) (by norm_num)
  refine ⟨y,hy,(hyN.trans hbN).trans ?_⟩
  rw [mul_assoc D,← mul_assoc ((1+M)^(6:ℝ))]
  exact mul_le_mul_of_nonneg_left (haN.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))) hD

theorem Enclosed.secant_motion (hr : R.Enclosed)
    (F : FactorFamily (elementaryBoundary c)) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (w : Field (finalCut F p o)) (z : Label)
    (hIn : PowerOrderOn (base c).F.energy F.placement.map.symm univ (46/15) 3)
    (hProbe : let Γ := priceFrame (registeredFactors F p o)
      R.PricedFamily (fun a =>
        (Γ.trans (w.W (a.b • dilate a.L (amplitude c.hbar z)))).trans Γ.symm))
    (hU : R.OrdinaryBlock U) (hW : R.OrdinaryBlock W) (hK : 1 ≤ K) (hq : 0 ≤ q) :
    let Γ := priceFrame (registeredFactors F p o)
    ∃ D ≥ (1:ℝ), ∃ B ≥ (0:ℝ), ∀ L ≥ (1:ℝ), ∀ t : ℝ, |t| = L →
      ∀ j v, R.Under (K*r j) v → R.Retained (K*r j) v →
      (∀ i, R.col v i ≠ 0 → r j ≤ (2:ℝ)^i.2.2) → (v ≠ 0 → L ≤ r j^q) →
      ∀ d, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator (Γ (U L v)) d →
        ∃ y, R.Clear (D*r j) y ∧ ClippedCaps c D (r j) y ∧
          ‖W L (Γ.symm d)-y‖ ≤ B*r j^(-(12:ℝ))*‖v‖ := by
  intro Γ
  obtain ⟨C,hC,taylor⟩ := placed_kick_taylor (registeredFactors F p o)
    w (lateShear c) completedSectors whiteBasis rfl rfl hIn z
  obtain ⟨M,hM,top⟩ := high_order_six R hU hK
  have move := (PricedFamily.trans hU.1 hProbe).trans hW.1
  obtain ⟨D,hD,B,hB,run⟩ := hr.family_caps move hK
    (by positivity : 0 ≤ 34+3*q) hq
  refine ⟨D,hD,C*M+2*B,by positivity,?_⟩
  intro L hL t ht j v hv hvR hRow hLen d hd
  obtain ⟨τ,hτ,hSmall,hCost⟩ := response_secant_scale (C := C*M) (r_one_le j)
    hL hB (norm_nonneg v) (fun hn => hLen (norm_ne_zero_iff.mp hn))
  let g := t • dilate L (amplitude c.hbar z)
  have hg : Amplitude g :=
    line_valid (dilate_valid (zero_lt_one.trans_le hL) (amplitude_valid c.quantum z)) t
  have hCoeff : |τ*t| ≤ L⁻¹ := by rw [abs_mul,ht,abs_of_pos hτ]; exact hSmall
  let a : ProbePoint := ⟨L,τ*t,hL,hCoeff⟩
  let b : ProbePoint := ⟨L,0,hL,by rw [abs_zero]; positivity⟩
  obtain ⟨y,hy,hyCap,_,hyE⟩ := run a j v hv hvR hRow hLen
  obtain ⟨x,hx,hxCap,_,hxE⟩ := run b j v hv hvR hRow hLen
  let u := U L v
  have he : ‖W L (Γ.symm (w.W (τ • g) (Γ u))) - y‖ ≤ B*r j^(-(34+3*q))*‖v‖ := by
    rw [show τ • g = (τ*t) • dilate L (amplitude c.hbar z) from smul_smul ..]
    exact hyE
  have he₀ : ‖W L u - x‖ ≤ B*r j^(-(34+3*q))*‖v‖ := by
    change ‖W L (Γ.symm (w.W ((0:ℝ) • dilate L (amplitude c.hbar z)) (Γ u))) - x‖ ≤ _ at hxE
    rw [fieldLine_zero w (dilate_valid (zero_lt_one.trans_le hL) (amplitude_valid c.quantum z))] at hxE
    erw [Γ.symm_apply_apply u] at hxE
    exact hxE
  obtain ⟨u',hu',huN⟩ := top L hL j v hv
  have htay : ‖W L (Γ.symm (w.W (τ • g) (Γ u))) - W L u -
        ((τ:ℂ)*Complex.I) • (W L (Γ.symm d))‖ ≤
      τ^2 * ((C*M)*L^(3:ℝ)*(r j^(10:ℝ)*‖v‖)) := by
    erw [← (W L).map_smul,← (W L).map_sub,← (W L).map_sub, (W L).norm_map]
    refine (taylor hL t ht hu' hd τ).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left huN (by positivity : 0 ≤ C*L^(3:ℝ))).trans_eq (by ring)
  obtain ⟨r',hr',hrCap,hrE⟩ := hy.secant hx hyCap hxCap hτ he he₀ htay
  exact ⟨r',hr',hrCap,hrE.trans hCost⟩

end QG.Scalar.Dynamics.Radiation.ShiftRows
