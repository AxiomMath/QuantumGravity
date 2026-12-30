import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeInstalledJointState
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeInstalledSurface
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeFixedStatePrice
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeADMCharts
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeAperture

/-! The actual local fraction ratio on the original installed activation charts. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAperture NativeRadialRatio NativeCoefficientPlacedCover
  NativeMeshSmooth OuterSixSphereDifferential
open QG.Scalar.Integration (ScheduleInputs)
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private fixedStateDilationPrice fixedStateDilationPrice_ge
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeFixedStatePrice
open private tubeRatio_subpower_const tubeRatio_subpower_mul tubeRatio_subpower_max
  tubeRatio_subpower_pow tubeRatio_subpower_add tubeRatio_quotient_subpower tubeRatio_implicit_subpower
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option maxHeartbeats 3000000

private theorem scheduledTube_ratio_of_surface_price {s : Schedule} {j : ℕ} (S : Stage s j)
    {I : Set (Coeff S)} {O : Set (Coeff S × ℝ)} (hI : IsOpen I) (hO : IsOpen O)
    (k : ℕ) (hValid : S.valid) (hTube : ∀ p ∈ I, amplitude S p ∈ S.tube)
    {G T C δa δm H : ℝ} (hG : 1 ≤ G) (hT : 0 ≤ T) (hC : 0 ≤ C) (ha : 0 < δa) (hm : 0 < δm)
    (hSupport : ∀ p ∈ I, Function.support (weight S.probe S.cutoff (amplitude S p)) ⊆
      closedBall (0 : Space3) H)
    (hVolume : volume.real (closedBall (0 : Space3) H) ≤ G)
    (hProbe : (∑ i, normAmp (S.probe i)) ≤ G) (hRank : (S.modes.d : ℝ) ≤ G)
    (hCut : ∀ m, 1 ≤ m → m ≤ k → ∀ u : Fin S.count → ℂ,
      ‖iteratedFDeriv ℝ m (fun v : Fin S.count → ℂ => S.cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ G)
    (hApertureFloor : ∀ p ∈ I, δa ≤ aperture S p)
    (hADMFloor : ∀ p ∈ I, δm ≤ adm S p)
    (hGraph : MapsTo (fun p => (p, radius S p)) I O)
    (hF : ContDiffOn ℝ (k + 1 : ℕ) (equation (conformalTrace S)) O)
    (hADM : ContDiffOn ℝ k (adm S) I) (hArea : ContDiffOn ℝ k (area S) O)
    (hFJet : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ p ∈ I,
      ‖iteratedFDeriv ℝ i (equation (conformalTrace S)) (p, radius S p)‖ ≤ C)
    (hADMJet : ∀ i, 1 ≤ i → i ≤ k → ∀ p ∈ I, ‖iteratedFDeriv ℝ i (adm S) p‖ ≤ T ^ i)
    (hAreaJet : ∀ i ≤ k, ∀ p ∈ I, ‖iteratedFDeriv ℝ i (area S) (p, radius S p)‖ ≤ C) :
    let D := regularHeatScheduledQuotientPrice δa (G ^ 4)
      (regularHeatScheduledSixPrice δm T (regularHeatScheduledImplicitBase (1 / 2) C (k + 1)) C)
    ContDiffOn ℝ k (ratio S) I ∧ (∀ m, 0 ≤ D m) ∧
      ∀ m ≤ k, ∀ p ∈ I, ‖iteratedFDeriv ℝ m (ratio S) p‖ ≤ D m := by
  intro D
  have hG₀ := zero_le_one.trans hG
  have hSum₀ : 0 ≤ ∑ i, normAmp (S.probe i) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hAperture (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ k) (p : Coeff S) (hp : p ∈ I) :
      ‖iteratedFDeriv ℝ i (aperture S) p‖ ≤ (G ^ 4) ^ i := by
    refine (regularHeatScheduled_aperture_paid_coeff_deriv_le S hI hSupport i hp hG₀ (hCut i hi₁ hi)).trans ?_
    calc
      _ ≤ (G * (G * G) ^ i) * G := by gcongr
      _ ≤ (G ^ i * (G * G) ^ i) * G ^ i := by
        gcongr <;> exact le_self_pow₀ hG (by omega)
      _ = _ := by simp only [← mul_pow]; ring
  obtain ⟨hρ, hρPrice⟩ := regularHeatScheduled_radius_price S hI hO k hValid hTube
    hADM.continuousOn hGraph hF hC hFJet
  let R := regularHeatScheduledImplicitBase (1 / 2) C (k + 1)
  let N := regularHeatScheduledSixPrice δm T R C
  have hR : 0 ≤ R := zero_le_one.trans (regularHeatScheduled_implicit_base_one_le _ _ _)
  have hk : (k : ℕ∞ω) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
  obtain ⟨hSix, hN₀, hN⟩ := regularHeatScheduled_six_price S hI hO k (hρ.of_le hk)
    hArea hADM hGraph hm hT hR hC hADMFloor hADMJet
    (fun i hi₁ hi => hρPrice i hi₁ (hi.trans (Nat.le_succ _))) hAreaJet
  exact regularHeatScheduled_ratio_price S hI k hSix ha (pow_nonneg hG₀ _) hApertureFloor N hN₀ hN hAperture

/-- Fix the finite derivative order before choosing the common entrance and
depth cost. The admitted datum and weighted Fourier profile give the fixed-radius
state, the joint state at the greatest sphere, and the actual local ratio.
The only Fourier price consumed is at order `(k + 1) + 5`. -/
theorem regularHeatScheduledTube_paid_installed_ratio {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (k : ℕ) :
    ∃ ε : ℕ → Bool → ℝ, ∃ W : ℕ → ℝ,
      (∀ m i, 0 < ε m i ∧ ((ε m i)⁻¹) ^ (2 : ℕ) ≤ W m) ∧ (∀ m, 0 ≤ W m) ∧
      ∀ {s : Schedule} (S : ∀ j, Stage s j) {R₀ : ℝ}, 0 < R₀ →
      ∀ (X ρ H δa G F B : ℕ → ℝ),
      (∀ j, 1 ≤ F j ∧ 1 ≤ B j) →
      ∃ D : ℕ → ℕ → ℝ,
        (subpower atTop r G 0 → subpower atTop r F 0 → subpower atTop r B 0 →
          (∀ᶠ j in atTop, 0 < δa j ∧ (δa j)⁻¹ ≤ G j) →
          (∀ᶠ j in atTop, W (s.m j) ≤ r j ^ ScheduleInputs.exponent (s.m j)) →
          ∀ d ≤ k, subpower atTop r (fun j => D j d) 0) ∧
        ∀ j, (S j).valid →
          (1 ≤ G j ∧ 0 < δa j ∧ volume.real (closedBall (0 : Space3) (H j)) ≤ G j ∧
            (∑ i, normAmp ((S j).probe i)) ≤ G j ∧ ((S j).modes.d : ℝ) ≤ G j ∧
            (∀ m, 1 ≤ m → m ≤ k → ∀ u : Fin (S j).count → ℂ,
              ‖iteratedFDeriv ℝ m (fun v : Fin (S j).count → ℂ =>
                (S j).cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ G j)) →
          ∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
            let I := placedCoefficients (S j) (regularHeatScheduledTubeReference a γ) (X j) (ρ j)
            (a.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2 ∈
              regularHeatScheduledTubeSlab a (s.m j) γ.val.2.1 →
            (∀ p ∈ I, amplitude (S j) p ∈ (S j).tube ∧ δa j ≤ aperture (S j) p ∧
              Function.support (weight (S j).probe (S j).cutoff (amplitude (S j) p)) ⊆
                closedBall (0 : Space3) (H j) ∧
              xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (datum (S j) p)) -
                referencePath a γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1) →
            ContDiffOn ℝ (k + 1 : ℕ)
              (fun p => coordinates ((k + 1) + 5) (toEnergy units (datum (S j) p))) I →
            (∀ d ≤ k + 1, ∀ p ∈ I,
              ‖iteratedFDeriv ℝ d (fun q => coordinates ((k + 1) + 5) (toEnergy units (datum (S j) q))) p‖ ≤
                F j * B j ^ d) →
            ContDiffOn ℝ k (ratio (S j)) I ∧ (∀ d, 0 ≤ D j d) ∧
              ∀ d ≤ k, ∀ p ∈ I, ‖iteratedFDeriv ℝ d (ratio (S j)) p‖ ≤ D j d := by
  let n := k + 1
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hK (m : ℕ) (i : Bool) : IsCompact (regularHeatScheduledTubeSlab a m i) := isCompact_Icc
  have hK₀ (m : ℕ) (i : Bool) : (regularHeatScheduledTubeSlab a m i).Nonempty := by
    refine ⟨(a.ref i).evolution.launch 8, le_rfl, le_add_of_nonneg_right ?_⟩
    positivity
  choose εS hεS CS hCS hState using fun m i =>
    regularHeatScheduledTube_compact_fixed_state_price (a.ref i).evolution (hK m i) (hK₀ m i) n hn
  obtain ⟨εA, CA, hAPos, hADM⟩ := regularHeatScheduledTube_activation_ADM_radius_price a n
  obtain ⟨εG, lower, hGPos, hGeometry⟩ := regularHeatScheduledTube_activation_observables a
  obtain ⟨Cforce, K, hCforce, hK₀', hJoint⟩ := regularHeatScheduledTube_joint_state_of_paid_slices n hn
  let ε m i := min (εS m i) (min (εA m i) (εG m i))
  let δ m := min (lower m false) (lower m true)
  let M m := max 1 (max (max (CS m false) (CS m true)) (24 * max (CA m false) (CA m true)))
  have hε m i : 0 < ε m i := lt_min (hεS m i) (lt_min (hAPos m i).1 (hGPos m i).1)
  have hδ m : 0 < δ m := lt_min (hGPos _ _).2 (hGPos _ _).2
  have hδLower (m : ℕ) (i : Bool) : δ m ≤ lower m i := by
    cases i <;> first | exact min_le_left _ _ | exact min_le_right _ _
  have hM₁ m : 1 ≤ M m := le_max_left _ _
  have hMSC (m : ℕ) (i : Bool) : CS m i ≤ M m := by
    have h : CS m i ≤ max (CS m false) (CS m true) := by
      cases i <;> first | exact le_max_left _ _ | exact le_max_right _ _
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hMAC (m : ℕ) (i : Bool) : 24 * CA m i ≤ M m := by
    have h : CA m i ≤ max (CA m false) (CA m true) := by
      cases i <;> first | exact le_max_left _ _ | exact le_max_right _ _
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  choose Csurface hCs hSurface using fun m => regularHeatScheduledTube_surface_of_installed_state n (M m)
  let W m := M m + Csurface m + (δ m)⁻¹ +
    (((ε m false)⁻¹) ^ (2 : ℕ) + ((ε m true)⁻¹) ^ (2 : ℕ))
  have hPayParts (m : ℕ) : M m ≤ W m ∧ Csurface m ≤ W m ∧ (δ m)⁻¹ ≤ W m ∧
      ∀ i, ((ε m i)⁻¹) ^ (2 : ℕ) ≤ W m := by
    have hM : 0 ≤ M m := zero_le_one.trans (hM₁ m)
    have hInv := inv_nonneg.mpr (hδ m).le
    have h₀ := sq_nonneg ((ε m false)⁻¹)
    have h₁ := sq_nonneg ((ε m true)⁻¹)
    dsimp only [W]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith only [hCs m, hInv, h₀, h₁]
    · linarith only [hM, hInv, h₀, h₁]
    · linarith only [hM, hCs m, h₀, h₁]
    · intro i
      cases i
      · linarith only [hM, hCs m, hInv, h₁]
      · linarith only [hM, hCs m, hInv, h₀]
  have hW m : 0 ≤ W m := (zero_le_one.trans (hM₁ m)).trans (hPayParts m).1
  refine ⟨ε, W, fun m i => ⟨hε m i, (hPayParts m).2.2.2 i⟩, hW, ?_⟩
  intro s S R₀ hR₀ X ρ H δa G F B hFB
  let c j := δ (s.m j)
  let M' j := M (s.m j)
  let C' j := Csurface (s.m j)
  let U j := fixedStateDilationPrice * (F j * B j)
  let P j := max (M' j) (max (max (M' j) 1) (Cforce * F j))
  let Jprice j := regularHeatScheduledTubeEvolutionPrice (P j)
    (K * (1 + P j) ^ 3 * (1 + (2 * c j)⁻¹ + (1 : ℝ)⁻¹) ^ (n + 7)) n
  let T j := max 1 (max (4 * (n ! : ℝ) * M' j) (Jprice j)) * U j
  let C j := (n ! : ℝ) * C' j * T j ^ n
  let D j := regularHeatScheduledQuotientPrice (δa j) (G j ^ 4)
    (regularHeatScheduledSixPrice (c j) (T j) (regularHeatScheduledImplicitBase (1 / 2) (C j) n) (C j))
  have hU (j : ℕ) : 1 ≤ U j :=
    one_le_mul_of_one_le_of_one_le fixedStateDilationPrice_ge
      (one_le_mul_of_one_le_of_one_le (hFB j).1 (hFB j).2)
  have hT j : 1 ≤ T j := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (hU j)
  refine ⟨D, ?_, ?_⟩
  · intro hG hF hB hGeom hPaid
    have hMd := regularHeatScheduledTube_subpower_of_paid_depth s M'
      (hPaid.mono fun j hj => ⟨zero_le_one.trans (hM₁ _), (hPayParts _).1.trans hj⟩)
    have hCd := regularHeatScheduledTube_subpower_of_paid_depth s C'
      (hPaid.mono fun j hj => ⟨hCs _, (hPayParts _).2.1.trans hj⟩)
    have hc := regularHeatScheduledTube_subpower_of_paid_depth s (fun j => (c j)⁻¹)
      (hPaid.mono fun j hj => ⟨inv_nonneg.mpr (hδ _).le, (hPayParts _).2.2.1.trans hj⟩)
    have ha : subpower atTop r (fun j => (δa j)⁻¹) 0 := by
      intro e he
      filter_upwards [hGeom, hG e he] with j hj hGrow
      exact (abs_of_nonneg (inv_nonneg.mpr hj.1.le)).trans_le
        (hj.2.trans ((le_abs_self _).trans hGrow))
    have hP : subpower atTop r P 0 := tubeRatio_subpower_max hMd
      (tubeRatio_subpower_max (tubeRatio_subpower_max hMd (tubeRatio_subpower_const 1))
        (tubeRatio_subpower_mul (tubeRatio_subpower_const Cforce) hF))
    have hR : subpower atTop r (fun j => (2 * c j)⁻¹) 0 := by
      simpa only [mul_inv] using tubeRatio_subpower_mul (tubeRatio_subpower_const ((2 : ℝ)⁻¹)) hc
    have hJ : subpower atTop r Jprice 0 :=
      regularHeatScheduledTube_constraint_polynomial_subpower hP hP hR
        (tubeRatio_subpower_const (1 : ℝ)⁻¹) K n
    have hTs : subpower atTop r T 0 :=
      tubeRatio_subpower_mul (tubeRatio_subpower_max (tubeRatio_subpower_const 1)
        (tubeRatio_subpower_max (tubeRatio_subpower_mul (tubeRatio_subpower_const _) hMd) hJ))
        (tubeRatio_subpower_mul (tubeRatio_subpower_const _) (tubeRatio_subpower_mul hF hB))
    have hC : subpower atTop r C 0 := tubeRatio_subpower_mul
      (tubeRatio_subpower_mul (tubeRatio_subpower_const _) hCd) (tubeRatio_subpower_pow hTs n)
    intro m _
    apply tubeRatio_quotient_subpower ha (tubeRatio_subpower_pow hG 4) m
    intro i _
    unfold regularHeatScheduledSixPrice
    exact tubeRatio_subpower_add (tubeRatio_subpower_const _)
        (tubeRatio_quotient_subpower hc hTs i fun d _ =>
          tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const _) hC)
            (tubeRatio_subpower_pow
              (tubeRatio_subpower_max (tubeRatio_subpower_const _) (tubeRatio_implicit_subpower hC n)) d))
  intro j hValid hGeom γ I hDate hChart hCoord hJets
  obtain ⟨hG₁, hδa, hVol, hProbe, hRank, hCut⟩ := hGeom
  let i := γ.val.2.1
  let m := s.m j
  let S₀ := S j
  let O := I ×ˢ Ioi (0 : ℝ)
  let L := γ.val.1 / r j
  let e (p : Coeff S₀) := toEnergy units (datum S₀ p)
  let Y (p : Coeff S₀) := dilatedEnergy L⁻¹ (e p)
  let u := radialConstraintState (datum S₀) (S₀.solve ∘ datum S₀) (conformalTrace S₀)
  have hL : L ∈ Icc (1 / 4 : ℝ) 4 := active_ratio _ _ γ.property.2.1
  have hL₀ : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1
  have hLi : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 := by
    exact ⟨(le_inv_comm₀ (by norm_num) hL₀).mpr (by simpa using hL.2),
      (inv_le_iff_one_le_mul₀ hL₀).mpr (by linarith [hL.1])⟩
  have hw : Amplitude (regularHeatScheduledTubeReference a γ) :=
    (continuation_active_native_fourier (a.ref i).evolution
      ((a.ref i).evolution.launch 8 + γ.val.2.2) γ.val.1 j γ.property.2.1).1
  have hI : IsOpen I := isOpen_placedCoefficients S₀ hw (X j) (ρ j)
  have hO : IsOpen O := hI.prod isOpen_Ioi
  have hTube p hp := (hChart p hp).1
  have hNear p hp := (hChart p hp).2.2.2
  have hAper p hp := (hChart p hp).2.1
  have hSupport p hp := (hChart p hp).2.2.1
  have hSmooth (p : Coeff S₀) : SmoothEnergy (e p) :=
    stage_radialData_smoothEnergy S₀ (amplitude_valid S₀ p)
  obtain ⟨hGraph, _, _, _, hLowerChart⟩ := hGeometry S₀ hValid hR₀ γ hDate
    (fun p hp => ⟨hTube p hp, (hNear p hp).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)
  have hLower (p : Coeff S₀) (hp : p ∈ I) : c j ≤ adm S₀ p :=
    (hδLower m i).trans (hLowerChart p hp)
  have hNormal (d : ℕ) (hd₀ : 1 ≤ d) (hd : d ≤ n) (p : Coeff S₀) (hp : p ∈ I) :
      ‖iteratedFDeriv ℝ d (fun q => coordinates (n + 5) (e q)) p‖ ≤ (F j * B j) ^ d := by
    rw [mul_pow]
    exact (hJets d hd p hp).trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (hFB j).1 (by omega)) (pow_nonneg (zero_le_one.trans (hFB j).2) _))
  have hFB₀ := one_le_mul_of_one_le_of_one_le (hFB j).1 (hFB j).2
  obtain ⟨V, hV, hVEq⟩ := regularHeatScheduledTube_inverse_coordinate_map hLi
    (show 6 ≤ n + 5 by dsimp [n]; omega)
  have hVE : (fun p => coordinates 6 (Y p)) = V ∘ (fun p => coordinates (n + 5) (e p)) :=
    funext fun p => (hVEq _ (hSmooth p)).symm
  have hY : ContDiffOn ℝ n (fun p => coordinates 6 (Y p)) I := by
    rw [hVE]
    exact V.contDiff.comp_contDiffOn hCoord
  have hYJet (d : ℕ) (hd₀ : 1 ≤ d) (hd : d ≤ n) (p : Coeff S₀) (hp : p ∈ I) :
      ‖iteratedFDeriv ℝ d (fun q => coordinates 6 (Y q)) p‖ ≤ U j ^ d := by
    rw [hVE]
    refine (V.norm_iteratedFDeriv_comp_left (hCoord.contDiffAt (hI.mem_nhds hp))
      (by exact_mod_cast hd)).trans ?_
    rw [show U j = fixedStateDilationPrice * (F j * B j) from rfl, mul_pow]
    exact mul_le_mul (hV.trans (le_self_pow₀ fixedStateDilationPrice_ge (by omega)))
      (hNormal d hd₀ hd p hp) (norm_nonneg _) (pow_nonneg (zero_le_one.trans fixedStateDilationPrice_ge) _)
  obtain ⟨hAdm, hAdmJet, hRadius⟩ := hADM S₀ hValid hR₀ γ hDate (hδ m)
    (zero_le_one.trans (hU j)) (fun p hp => ⟨hTube p hp, hLower p hp,
      (hNear p hp).trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩) hY hYJet
  have hSolve (p : Coeff S₀) (hp : p ∈ I) :
      regularSolve (datum S₀ p) (S₀.solve (datum S₀ p)) (conformalTrace S₀ p) ∧
      ScalarOnly (e p) ∧ radialScalar (datum S₀ p) := by
    obtain ⟨_, _, _, _, _, hLaw⟩ := hValid
    exact ⟨(hLaw _ (hTube p hp)).2.2.2.2.1, scalarOnly_spherical_energy _, spherical_is_radial _⟩
  have hEnergy (w : ℕ) : ContDiffOn ℝ ∞ (fun p => coordinates w (e p)) I := by
    apply contDiffOn_infty.mpr
    intro d p hp
    have h := (mesh_coordinates_contDiffAt S₀ p (hδa.trans_le (hAper p hp))
      (D := 1) one_pos w d).contDiffWithinAt (s := I)
    simpa only [show ∀ v : Amp, dilatedEnergy 1 v = v by intro v; ext x c; simp [dilatedEnergy]] using h
  have hSlice (R : ℝ) (hR : 0 < R) :
      ContDiffOn ℝ n (fun p => u (p, R)) I ∧
      ∀ d ≤ n, ∀ p ∈ I, ‖iteratedFDeriv ℝ d (fun q => u (q, R)) p‖ ≤ M' j * U j ^ d := by
    obtain ⟨hDiff, hPrice⟩ := hState m i ⟨_, hDate⟩ S₀ hValid hL hI
      (fun p hp => ⟨hTube p hp, (hNear p hp).trans_le (min_le_left _ _)⟩)
      hCoord hFB₀ hNormal R hR
    exact ⟨hDiff, fun d hd p hp => (hPrice d hd p hp).trans
      (mul_le_mul_of_nonneg_right (hMSC m i) (pow_nonneg (zero_le_one.trans (hU j)) _))⟩
  have hB_U : B j ≤ U j := by
    exact (le_mul_of_one_le_left (zero_le_one.trans (hFB j).2) (hFB j).1).trans
      (le_mul_of_one_le_left (zero_le_one.trans hFB₀) fixedStateDilationPrice_ge)
  obtain ⟨hStateJoint, hJointJet⟩ := hJoint hI hSolve hEnergy (zero_le_one.trans (hM₁ m))
    (zero_le_one.trans (hFB j).1) (hU j)
    (fun d hd p hp => (hJets d hd p hp).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (hFB j).2) hB_U d) (zero_le_one.trans (hFB j).1)))
    (M := M' j) hSlice
  obtain ⟨hEq, hArea, hSPrice⟩ := hSurface m S₀ hI hSolve hStateJoint hAdm
  have hAdmValue (p : Coeff S₀) (hp : p ∈ I) : ‖adm S₀ p‖ ≤ M' j := by
    have h := hAdmJet 0 (Nat.zero_le _) p hp
    simp only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one] at h
    exact h.trans ((by linarith only [(hAPos m i).2] : 4 * CA m i ≤ 24 * CA m i).trans (hMAC m i))
  have hRadius' (p : Coeff S₀) (hp : p ∈ I) : radius S₀ p ≤ M' j :=
    (hRadius p hp).2.trans (hMAC m i)
  have hTBound (d : ℕ) (hd₀ : 1 ≤ d) (a : ℝ) (ha : a ≤ max (4 * (n ! : ℝ) * M' j) (Jprice j)) :
      a * U j ^ d ≤ T j ^ d := by
    let Z := max 1 (max (4 * (n ! : ℝ) * M' j) (Jprice j))
    have hZ : 1 ≤ Z := le_max_left _ _
    calc
      a * U j ^ d ≤ Z ^ d * U j ^ d := mul_le_mul_of_nonneg_right
        ((ha.trans (le_max_right _ _)).trans (le_self_pow₀ hZ (by omega : d ≠ 0)))
        (pow_nonneg (zero_le_one.trans (hU j)) _)
      _ = T j ^ d := (mul_pow Z (U j) d).symm
  have hAdmPrice (d : ℕ) (hd₀ : 1 ≤ d) (hd : d ≤ n) (p : Coeff S₀) (hp : p ∈ I) :
      ‖iteratedFDeriv ℝ d (adm S₀) p‖ ≤ T j ^ d := by
    have hFac : (d ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hd
    have hCA : CA m i ≤ M' j := (by linarith only [(hAPos m i).2] :
      CA m i ≤ 24 * CA m i).trans (hMAC m i)
    have hScale : 4 * ((d ! : ℝ) * CA m i) ≤ 4 * (n ! : ℝ) * M' j := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hFac hCA (hAPos m i).2 (Nat.cast_nonneg _))
        (by norm_num)
    refine (hAdmJet d hd p hp).trans ?_
    calc
      4 * ((d ! : ℝ) * CA m i * U j ^ d) = (4 * ((d ! : ℝ) * CA m i)) * U j ^ d := by ring
      _ ≤ T j ^ d := hTBound d hd₀ _ (hScale.trans (le_max_left _ _))
  have hPrice (p : Coeff S₀) (hp : p ∈ I) :=
    hSPrice (p, radius S₀ p) (hGraph hp)
      (max_le ((Real.norm_of_nonneg (show 0 < radius S₀ p from (hGraph hp).2).le).le.trans (hRadius' p hp))
        (max_le (hAdmValue p hp) (by
          simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using
            (hSlice (radius S₀ p) (hGraph hp).2).2 0 (Nat.zero_le _) p hp)))
      (hT j)
      (fun d hd₀ hd => (hJointJet (2 * c j) (by positivity [hδ m]) (p, radius S₀ p) hp
        (hRadius p hp).1.le (hRadius' p hp) d hd).trans (hTBound d hd₀ (Jprice j) (le_max_right _ _)))
      (fun d hd₀ hd => hAdmPrice d hd₀ hd p hp)
  have hFlat (d : ℕ) (hd : d ≤ n) : (d ! : ℝ) * C' j * T j ^ d ≤ C j := by
    have hFac : (d ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hd
    exact mul_le_mul (mul_le_mul_of_nonneg_right hFac (hCs m)) (pow_le_pow_right₀ (hT j) hd)
      (pow_nonneg (zero_le_one.trans (hT j)) _) (mul_nonneg (Nat.cast_nonneg _) (hCs m))
  have hk : (k : ℕ∞ω) ≤ n := by exact_mod_cast Nat.le_succ k
  exact scheduledTube_ratio_of_surface_price S₀ hI hO k hValid hTube hG₁ (zero_le_one.trans (hT j))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCs m)) (pow_nonneg (zero_le_one.trans (hT j)) _)) hδa (hδ m) hSupport hVol hProbe hRank hCut hAper hLower hGraph hEq
    (hAdm.of_le hk) (hArea.of_le hk)
    (fun d _ hd p hp => ((hPrice p hp).1 d hd).trans (hFlat d hd))
    (fun d hd₀ hd p hp => hAdmPrice d hd₀ (hd.trans (Nat.le_succ _)) p hp)
    (fun d hd p hp => ((hPrice p hp).2 d (hd.trans (Nat.le_succ _))).trans (hFlat d (hd.trans (Nat.le_succ _))))

end QG.Scalar.Fields
