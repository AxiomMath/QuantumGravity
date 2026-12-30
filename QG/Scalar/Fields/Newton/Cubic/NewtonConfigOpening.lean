import QG.ScalarModel.Newton
import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
import QG.Scalar.Integration.Propagation.RegisteredChargeFreeGraph
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Integration.Emission.RegisteredSignedWait
import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
import QG.Scalar.Integration.Propagation.RegisteredComovingPowers
import QG.Scalar.Integration.Propagation.RegisteredComovingDrift
import QG.Scalar.Integration.Propagation.RegisteredComovingShear
import QG.Scalar.Integration.Propagation.RegisteredJointMarginals
import QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
import QG.Scalar.Integration.Calibration.SelectedCutCenterWeights

/-! The actual scalar-configuration opening in the shifted first-energy graph. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Integration
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private weightAmp_real_smul ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private freeEnergyFrequency_measurable free_energy_center_pair
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyConjugation
open private center_budget weightAmp_budget labelWeight_nonneg labelWeight_mono frequency_labelWeight_le
  ordinary_linearLabel_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private selectedCutCenter_eq_add_drift from QG.Scalar.Integration.Calibration.SelectedCutCenterWeights
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption

set_option autoImplicit false
set_option maxHeartbeats 1700000

private theorem newtonOpening_centre {c : Constants} (A : Shear c) (z : Label) (m : ℕ) :
    ∃ H ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) {b : ℝ}, |b| ≤ 1 →
      let F := responseLargeKickCenterLabel A hL (b • amplitude c.hbar z)
      Amplitude (weightAmp (labelWeight m) F) ∧
        normAmp (weightAmp (labelWeight m) F) ≤ H * |b| := by
  let f := amplitude c.hbar z
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hw (j : ℕ) : Amplitude (weightAmp (labelWeight j) f) :=
    weighted_amplitude_valid j c.quantum z
  obtain ⟨C, hC, hP⟩ := RegisteredQuiet.shear_label_price A m
  obtain ⟨D, hD, hDrift⟩ := RegisteredQuiet.selectedCutDrift_comoving_weighted A m hC hP
  let P := normAmp (weightAmp (labelWeight m) f)
  let Q := normAmp (weightAmp (labelWeight (m+2)) f)
  refine ⟨P + D * Q^2, by exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hD (sq_nonneg Q)), ?_⟩
  intro L hL b hb F
  let u := b • f
  let g := dilate L (L • u)
  let drift := L⁻¹ • dilate L⁻¹ (configuration ((A.form (shift g)).drift (-1/c.hbar)))
  have hu : Amplitude u := line_valid hf b
  have hw' (j : ℕ) : Amplitude (weightAmp (labelWeight j) u) := by
    rw [show u = b • f from rfl, weightAmp_real_smul]
    exact line_valid (hw j) b
  have hN (j : ℕ) : normAmp (weightAmp (labelWeight j) u) =
      |b| * normAmp (weightAmp (labelWeight j) f) := by
    rw [show u = b • f from rfl, weightAmp_real_smul, normAmp_real_smul _ (hw j)]
  obtain ⟨hd, hDnorm⟩ := hDrift hL hu (hw' (m+2))
  change Amplitude (weightAmp (labelWeight m) drift) at hd
  change normAmp (weightAmp (labelWeight m) drift) ≤
    D * normAmp (weightAmp (labelWeight (m+2)) u)^2 at hDnorm
  rw [hN (m+2)] at hDnorm
  have he : u + drift =ᵐ[volume] F := by
    simpa only [selectedCutCenter_eq_add_drift A hL u] using
      selectedCutCenter_ae_responseLargeKickCenter A hL u
  have hW : weightAmp (labelWeight m) (u+drift) =ᵐ[volume]
      weightAmp (labelWeight m) F := he.mono (fun k hk => by simp only [weightAmp, hk])
  have hAdd : Amplitude (weightAmp (labelWeight m) (u+drift)) := by
    rw [weighted_amp_add]
    exact amplitude_add (hw' m) hd
  refine ⟨(amplitude_congr hW).mp hAdd, ?_⟩
  rw [← normAmp_congr hW, weighted_amp_add]
  have hAbs : |b|^2 ≤ |b| := by
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hb (abs_nonneg b)
  calc
    _ ≤ normAmp (weightAmp (labelWeight m) u) + normAmp (weightAmp (labelWeight m) drift) :=
      normAmp_add_bound (hw' m) hd
    _ ≤ |b| * P + D * (|b| * Q)^2 := add_le_add (hN m).le hDnorm
    _ = |b| * P + (D * Q^2) * |b|^2 := by ring
    _ ≤ |b| * P + (D * Q^2) * |b| := by gcongr
    _ = (P + D * Q^2) * |b| := by ring


private theorem newtonOpening_displacement {H : Hilbert} (c : Constants) (S : Sectors H) :
    ∃ K > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {F : Amp}, Amplitude F →
      Amplitude (weightAmp (labelWeight 2) F) →
      ∀ {B : ℝ}, 0 ≤ B → normAmp (weightAmp (labelWeight 2) F) ≤ B →
      ∀ {v y : H.E}, ‖v‖ = 1 → Graph ((S.fock c.hbar).energy.power 1) v y →
      (S.fock c.hbar).energy.graphBound 1
        (S.scaling L (S.displacement (L • F) v))
        (2 + (1 + K*B)*‖y‖ + L*c.hbar*B^2) := by
  let E := (S.fock c.hbar).energy
  let W := freeEnergyFrequency c.hbar
  obtain ⟨D,hD,hLinear⟩ := ordinary_linear_energy_graph S c.quantum 0
  refine ⟨D*c.hbar, mul_pos hD c.quantum, ?_⟩
  intro L hL F hF hF₂ B hB hBN v y hv hy
  have hL₀ := zero_lt_one.trans_le hL
  have hW := center_budget c.quantum.le hF (by decide : 0 < (2 : ℕ)) hF₂
  have hF₁ : Amplitude (weightAmp (labelWeight 1) F) := by
    exact (weightAmp_budget hF (LabelBounds.measurable_labelWeight 1) hF₂ zero_le_one
      (fun k => by
        rw [one_mul, abs_of_nonneg (labelWeight_nonneg 1 k),
          abs_of_nonneg (labelWeight_nonneg 2 k)]
        exact (labelWeight_mono (by decide)) k)).1
  have hW₁ : Amplitude (weightAmp W (weightAmp (labelWeight 1) F)) := by
    have he : weightAmp W (weightAmp (labelWeight 1) F) =
        weightAmp (fun k => W k * labelWeight 1 k) F := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
    rw [he]
    exact (weightAmp_budget hF ((freeEnergyFrequency_measurable c.hbar).mul
      (LabelBounds.measurable_labelWeight 1)) hF₂ c.quantum.le (fun k => by
        change |c.hbar * ‖k‖ * labelWeight 1 k| ≤ _
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg c.quantum.le (norm_nonneg k))
          (labelWeight_nonneg 1 k)), abs_of_nonneg (labelWeight_nonneg 2 k)]
        exact frequency_labelWeight_le c.quantum.le (by decide) k)).1
  let g := ordinaryFreeEnergyLinearLabel c.hbar F
  have hg : Amplitude g := amplitude_smul Complex.I hW.1
  have hBudget := ordinary_linearLabel_budget c.quantum.le hF (j := 1) (by decide) hF₂
  obtain ⟨X,hX⟩ := ordinaryStone_exists S hg
  obtain ⟨T,_,_,hT,_,_,hGraph,_,_⟩ := hLinear hg hBudget.1 hX
  have hInv := (Removal.graphInverse_iff (S.energyScale c.quantum).nonnegative 1 v y).mp (by simpa only [Nat.cast_one] using hy)
  have hZ : Graph X.operator v (T y) := hInv.symm ▸ hGraph y
  have hd : Graph E.operator v (y - v) :=
    (powerOne E v (y - v)).mp (by rwa [sub_add_cancel])
  have hBoundZ : ‖T y‖ ≤ (D*c.hbar)*B*‖y‖ := by
    refine (T.le_opNorm y).trans (mul_le_mul_of_nonneg_right (hT.trans ?_) (norm_nonneg _))
    calc
      _ ≤ D * (c.hbar * normAmp (weightAmp (labelWeight 2) F)) :=
        mul_le_mul_of_nonneg_left hBudget.2 hD.le
      _ ≤ D * (c.hbar * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBN c.quantum.le) hD.le
      _ = _ := by ring
  let U := (S.displacement (L • F)).trans (S.scaling L)
  let a := (pairAmp F (weightAmp W F)).re
  have hA : ‖(a : ℂ)‖ ≤ c.hbar*B^2 := by
    dsimp only [a, W]
    rw [free_energy_center_pair c.hbar F, Complex.ofReal_re]
    exact hW.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBN 2) c.quantum.le)
  have hc := RegisteredQuiet.charge_free_graph S c hL₀ hF hF₁ hW.1 hW₁ hX hd hZ
  change Graph (E.mult (fun t => ((t/L-a : ℝ) : ℂ))) (U v)
    (U (((L⁻¹ : ℝ) : ℂ) • (T y) + ((L⁻¹ : ℝ) : ℂ)^2 • (y-v))) at hc
  let d : ℝ → ℂ := fun t => ((t/L-a : ℝ) : ℂ)
  have hdₘ : Measurable d := by unfold d; fun_prop
  have hs : d + (fun _ : ℝ => (a : ℂ)) = fun t : ℝ => ((t/L : ℝ) : ℂ) := by
    funext t
    change ((t/L-a : ℝ) : ℂ) + (a : ℂ) = _
    rw [← Complex.ofReal_add, sub_add_cancel]
  have hAdd := graphAdd hdₘ measurable_const hc (graphConst E (U v) (a : ℂ))
  change Graph (E.mult (d + (fun _ : ℝ => (a : ℂ)))) _ _ at hAdd
  rw [hs, ← map_smul U, ← map_add U] at hAdd
  have ht : Measurable (fun t : ℝ => ((t/L : ℝ) : ℂ)) := by fun_prop
  have hUnscale := graphSmul ht hAdd (L : ℂ)
  have hSymbol : (L : ℂ) • (fun t : ℝ => ((t/L : ℝ) : ℂ)) = fun t : ℝ => (t : ℂ) := by
    funext t
    change (L : ℂ) * ((t/L : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hL₀.ne']
  rw [hSymbol, ← map_smul U, smul_add, smul_add] at hUnscale
  have hCoeLinear : (L : ℂ) • (((L⁻¹ : ℝ) : ℂ) • (T y)) = T y := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hL₀.ne', Complex.ofReal_one, one_smul]
  have hCoeFree : (L : ℂ) • (((L⁻¹ : ℝ) : ℂ)^2 • (y-v)) =
      (((L⁻¹ : ℝ) : ℂ) • (y-v)) := by
    rw [smul_smul, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 2
    field_simp
  rw [hCoeLinear, hCoeFree, smul_smul, ← Complex.ofReal_mul] at hUnscale
  have hE : Graph E.operator (U v) (U (T y + (((L⁻¹ : ℝ) : ℂ) • (y-v)) + ((L*a : ℝ) : ℂ) • v)) :=
    hUnscale
  refine ⟨_, (powerOne E _ _).mpr hE, ?_⟩
  have hInv₀ : 0 ≤ L⁻¹ := inv_nonneg.mpr hL₀.le
  have hInv₁ : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  calc
    ‖U (T y + ((L⁻¹ : ℝ) : ℂ) • (y-v) + ((L*a : ℝ) : ℂ) • v) + U v‖
        ≤ ‖T y‖ + ‖((L⁻¹ : ℝ) : ℂ) • (y-v)‖ + ‖((L*a : ℝ) : ℂ) • v‖ + ‖v‖ := by
      exact (norm_add_le _ _).trans (by
        rw [U.norm_map, U.norm_map]
        gcongr
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _))
    _ ≤ ((D*c.hbar)*B)*‖y‖ + (‖y‖+1) + L*(c.hbar*B^2) + 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hInv₀,
        norm_smul, Complex.ofReal_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hL₀.le, hv, mul_one]
      refine add_le_add (add_le_add (add_le_add hBoundZ ?_) ?_) le_rfl
      · exact (mul_le_of_le_one_left (norm_nonneg _) hInv₁).trans
          ((norm_sub_le _ _).trans_eq (by rw [hv]))
      · exact mul_le_mul_of_nonneg_left hA hL₀.le
    _ = 2 + (1 + (D*c.hbar)*B)*‖y‖ + L*c.hbar*B^2 := by ring


/-- A single signed opening radius works uniformly for the exact installed
field and true first energy, including the full affine shear and vacuum twist. -/
theorem newtonOpening_small_firstGraph {c : Constants} {x : Realized c}
    {factors : Factors x} (hAssigned : Assigned x factors) (hOrders : RegisteredCutOrders x)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ b : ℝ, |b| ≤ δ →
      x.D.energy.graphBound 1 (launch w (b • z) L) (L*ε) := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hJ : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hAssigned
  let f := amplitude c.hbar z
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hw (j : ℕ) : Amplitude (weightAmp (labelWeight j) f) :=
    weighted_amplitude_valid j c.quantum z
  let N := normAmp (weightAmp (labelWeight 6) f)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  obtain ⟨Q,hQ,hQuadratic⟩ := RegisteredQuiet.quadratic_power A S B hN 1
  obtain ⟨H,hH,hCentre⟩ := newtonOpening_centre A z 2
  obtain ⟨K,hK,hDisplacement⟩ := newtonOpening_displacement c S
  obtain ⟨M,hM,hForward⟩ := hOrders.forward 1 zero_le_one
  intro ε hε
  let e := ε / (3*(1+M))
  have he : 0 < e := by dsimp [e]; positivity
  let δ := min 1 (e/(1+c.hbar*H^2))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity [c.quantum])
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hSmall₀ : ∀ᶠ L : ℝ in atTop, 2 ≤ L*e := by
    filter_upwards [eventually_ge_atTop (2/e)] with L hL
    exact (div_le_iff₀ he).mp hL
  have hCoef : 0 < (1 + K*H)*Q := by positivity
  have hSmall₁ : ∀ᶠ L : ℝ in atTop,
      RegisteredQuiet.scaleCost L^18 ≤ (e/((1 + K*H)*Q))*L := by
    simpa only [mul_one, Real.rpow_one] using
      scaleCost_pow_eventually_le one_pos one_pos (div_pos he hCoef) 18
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),hSmall₀,hSmall₁] with L hL hZero hLog
  intro b hb
  have hL₀ := zero_lt_one.trans_le hL
  have hb₁ := hb.trans hδ₁
  let u := b • f
  have hu : Amplitude u := line_valid hf b
  have hwu (j : ℕ) : Amplitude (weightAmp (labelWeight j) u) := by
    rw [show u = b • f from rfl, weightAmp_real_smul]
    exact line_valid (hw j) b
  have hNu : normAmp (weightAmp (labelWeight 6) u) ≤ N := by
    rw [show u = b • f from rfl, weightAmp_real_smul, normAmp_real_smul _ (hw 6)]
    exact mul_le_of_le_one_left hN hb₁
  let F := responseLargeKickCenterLabel A hL₀ u
  let P := responseLargeKickQuadratic A hL₀ u
  let v := P.action S B (-1/c.hbar) S.vac
  have hv : ‖v‖ = 1 := by simp only [v, LinearIsometryEquiv.norm_map, S.vac_norm]
  obtain ⟨hFA,ζ,hζ,hFactor⟩ := response_large_first_kick_displaced_center w A S B hx hL₀ hu
  obtain ⟨hFW,hFN⟩ := hCentre hL₀ hb₁
  have hVac := relativeEntry_vacuum_joint_graph S c.hbar 1
  obtain ⟨r,hr,hrN⟩ := hQuadratic hL₀ hu hwu hNu (by simpa only [Nat.cast_one] using hVac)
  rw [Nat.cast_one] at hr
  change Graph ((S.jointEnergy c.hbar 1).power 1) v r at hr
  have hrN' : ‖r‖ ≤ Q * RegisteredQuiet.scaleCost L^18 := by
    simpa only [S.vac_norm, mul_one] using hrN
  obtain ⟨y,hy,hyN⟩ := (JointOrders.marginals c.quantum zero_le_one hr).2
  have hBudget := hDisplacement hL hFA hFW (mul_nonneg hH (abs_nonneg b)) hFN hv hy
  let U := S.scaling L (S.displacement (L • F) v)
  obtain ⟨t,ht,htN⟩ := hBudget
  change Graph ((S.fock c.hbar).energy.power 1) U t at ht
  have hLaunch : launch w (b • z) L = x.J (ζ • U) := by
    have he := congrArg x.J (hFactor S.vac)
    rw [S.scaling_vac hL₀,hJ,LinearIsometryEquiv.apply_symm_apply] at he
    rw [launch, amplitude_smul_label]
    change w.W (L • dilate L u) x.o = _
    rw [show L • dilate L u = dilate L (L • u) from (dilate_smul_amp L L u).symm]
    exact he
  have hCut : Graph (x.F.energy.power 1) (ζ • U) (ζ • t) := by
    rw [hF]
    exact graphMem.mpr (((S.fock c.hbar).energy.power 1).graph.smul_mem ζ (graphMem.mp ht))
  obtain ⟨s,hs,hsN⟩ := hForward _ _ hCut
  refine ⟨s, ?_, ?_⟩
  · rw [hLaunch]
    exact hs
  · have hbδ : |b|^2 ≤ δ := by
      calc
        _ ≤ |b| * 1 := by rw [pow_two]; gcongr
        _ = |b| := mul_one _
        _ ≤ δ := hb
    have hBquad : c.hbar * (H*|b|)^2 ≤ e := by
      have hd : δ ≤ e/(1+c.hbar*H^2) := min_le_right _ _
      have hi : δ * (1+c.hbar*H^2) ≤ e := (le_div_iff₀ (by positivity [c.quantum])).mp hd
      calc
        _ = (c.hbar*H^2)*|b|^2 := by ring
        _ ≤ (c.hbar*H^2)*δ :=
          mul_le_mul_of_nonneg_left hbδ (mul_nonneg c.quantum.le (sq_nonneg H))
        _ ≤ δ * (1+c.hbar*H^2) := by
          rw [mul_comm (c.hbar*H^2),mul_add,mul_one]
          exact le_add_of_nonneg_left hδ.le
        _ ≤ e := hi
    have hPrice : ‖t‖ ≤ 3*(L*e) := by
      calc
        _ ≤ 2 + (1 + K*(H*|b|))*‖y‖ + L*c.hbar*(H*|b|)^2 := htN
        _ ≤ L*e + (1 + K*H)*(Q*RegisteredQuiet.scaleCost L^18) + L*e := by
          refine add_le_add (add_le_add hZero ?_) ?_
          · gcongr
            · exact mul_le_of_le_one_right hH hb₁
            · exact hyN.trans hrN'
          · rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hBquad hL₀.le
        _ ≤ L*e + L*e + L*e := by
          let C₀ := (1 + K*H)*Q
          have hi : C₀ * RegisteredQuiet.scaleCost L^18 ≤ C₀ * (e/C₀*L) :=
            mul_le_mul_of_nonneg_left hLog hCoef.le
          have heq : C₀ * (e/C₀*L) = L*e := by
            calc
              _ = (e/C₀*C₀)*L := by ring
              _ = _ := by rw [div_mul_cancel₀ _ hCoef.ne',mul_comm e L]
          have hMiddle : (1 + K*H)*(Q*RegisteredQuiet.scaleCost L^18) ≤ L*e := by
            rw [← mul_assoc]
            exact hi.trans_eq heq
          exact add_le_add_left (add_le_add_right hMiddle _) _
        _ = _ := by ring
    rw [norm_smul,hζ,one_mul] at hsN
    calc
      ‖s‖ ≤ M * ‖t‖ := hsN
      _ ≤ M * (3*(L*e)) := mul_le_mul_of_nonneg_left hPrice hM
      _ ≤ (1+M) * (3*(L*e)) := by gcongr; linarith
      _ = L*ε := by dsimp [e]; field_simp

/-- The opening used in the Newton tensor calibration includes the noncommuting
scalar-configuration Wick phase. -/
theorem newtonConfigOpening_small_firstGraph {c : Constants} {x : Realized c}
    {factors : Factors x} (hAssigned : Assigned x factors) (hOrders : RegisteredCutOrders x)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (f : Test) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ b : ℝ, |b| ≤ δ →
      x.D.energy.graphBound 1 (launch w (b • configPulse f) L) (L*ε) :=
  newtonOpening_small_firstGraph hAssigned hOrders w A S B hx (configPulse f)

end QG.Scalar.Fields
