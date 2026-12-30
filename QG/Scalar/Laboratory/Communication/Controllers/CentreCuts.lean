import QG.Scalar.Laboratory.Communication.Controllers.ControllerOrders
import QG.Scalar.Laboratory.Communication.Controllers.ControllerScale
import QG.Scalar.Laboratory.Communication.WorkingSpace.CentredFollows

/-! Sharp energy and occupation cuts on the complete list at the centres. -/

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Spectral Canonical.InstalledSupply
open ScalarModel.Lab (Program centres)
open Canonical.Timing (lowWait Preset StockBand)
open private scaled_dial_cuts from QG.Scalar.Laboratory.Communication.Controllers.UnitFlight
open private cut_tail from QG.Scalar.Laboratory.Communication.Controllers.UnitTails

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {S : Sectors x.H}

private theorem centre_cut_tails (hF : x.F = S.fock c.hbar) {j : ℕ} {R C : ℝ}
    (hj : 1 ≤ (j : ℝ)) (hR : (j : ℝ) ≤ R * physicalS j) {v : x.H.E}
    (hv : (S.jointEnergy c.hbar 1).graphBound (1 : ℕ) ((S.scaling (physicalS j)).symm v) C) :
    ‖v - x.F.energy.P (Iic R) v‖ ≤ (j : ℝ)⁻¹ * C ∧
      ‖v - x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) v‖ ≤ (j : ℝ)⁻¹ * C := by
  have hp : 0 < (j : ℝ) := zero_lt_one.trans_le hj
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  let u := (S.scaling (physicalS j)).symm v
  obtain ⟨y, hy, hC⟩ := hv
  have hm : x.F.number.graphBound (1 : ℕ) u ‖y‖ ∧ x.F.energy.graphBound (1 : ℕ) u ‖y‖ := by
    rw [hF]
    exact QG.Scalar.Integration.JointOrders.marginals c.quantum (Nat.cast_nonneg 1) hy
  have hu : S.scaling (physicalS j) u = v := LinearIsometryEquiv.apply_symm_apply _ _
  have hN : (j : ℝ) ≤ ((j^2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact le_self_pow₀ hj (by decide)
  have hEnergy := ScaledStockCap.energyCutoff_scaling S hF hS (R * physicalS j) u
  rw [mul_div_cancel_right₀ _ hS.ne', hu] at hEnergy
  have hCount : x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) (S.scaling (physicalS j) u) =
      S.scaling (physicalS j) (x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) u) := by
    rw [hF]
    exact QG.Scalar.Integration.fock_number_scaling (S.fock c.hbar) hS measurableSet_Iic u
  rw [hu] at hCount
  have hPrice := mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hp.le)
  constructor
  · rw [hEnergy, ← hu, ← map_sub, LinearIsometryEquiv.norm_map]
    exact (by simpa only [pow_one] using cut_tail (m := 1) x.F.energy hp hR hm.2 :
      ‖u - x.F.energy.P (Iic (R * physicalS j)) u‖ ≤ (j : ℝ)⁻¹ * ‖y‖).trans hPrice
  · rw [hCount, ← hu, ← map_sub, LinearIsometryEquiv.norm_map]
    exact (by simpa only [pow_one] using cut_tail (m := 1) x.F.number hp hN hm.1 :
      ‖u - x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) u‖ ≤ (j : ℝ)⁻¹ * ‖y‖).trans hPrice

variable {w₀ : Field x} {n m r : ℕ} {E₀ : Equipment w₀ 1 n}
  {install : Program → State x.H} {F : Canonical.Spares.Frame E₀.D m}
  {ε M ρ κ δ R η : ℝ} {P : UnitTable E₀ install F ε M ρ κ δ}

/-- The entire centred list admits sharp energy and count cuts with a
uniform squared error. The cut columns retain the unit mass bound. -/
theorem UnitController.eventually_centreCuts (K : UnitController E₀ install F P R η r)
    (e : ℕ ≃ Occupations (StageIndex n) m r) (w : Field x)
    (A β : ℝ) (hA : 0 < A) (hβ : 0 < β) :
    ∀ᶠ j : ℕ in atTop,
      ∀ (E : Equipment w (physicalS j) n) (U : StockBand E.modes j ε),
        E.D = ScaledSpares.stageOrdinary E₀ E →
        U.d = carry (E₀.B.scaling (physicalS j)) K.d →
        ∀ (s : Preset) (Q : Op x.H), Q ∈ returns E.ordinaryRows → ∀ t h : ℝ,
          ∃ z : ℕ → x.H.E,
            (∀ i, x.F.energy.P (Iic A) (z i) = z i) ∧
            (∀ i, x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) (z i) = z i) ∧
            (∑' i, ENNReal.ofReal (‖z i‖^2)) ≤ 1 ∧
            centreColumnError (fun i => lowWait U centres h
              (Q (lowWait U centres (t + physicalS j) ((K.scaledPulse e j s).vec i)))) z ≤
                ENNReal.ofReal β := by
  let _ : Finite Preset := Fields.preset_finite
  let S := E₀.B
  have hF := PresetScale.unit_fock E₀
  obtain ⟨B, N, hB, hCut⟩ := scaled_dial_cuts hF K.conjugate
  obtain ⟨l, _, C, _, hRow⟩ := (Equipment.ordinary_orders (j := 0) E₀).returns_price
    (S.joint_nonnegative c.quantum zero_le_one) 1
  choose g hg hFin using fun s => K.pulse_orders e s l
  let W (m : ℕ) := 1 + 2 * (1 + (B + (N : ℝ))) ^ m
  let K₀ := W 1 * (C * W l)
  let T (s : Preset) := ENNReal.ofReal (K₀^2) * ∑' i, ENNReal.ofReal (g s i ^ 2)
  have hT (s : Preset) : T s < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFin s)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  obtain ⟨j₀, hj₀⟩ := exists_nat_ge (4 / β)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop j₀,
    hlim.eventually_lt_const hA, eventually_all.mpr fun s => eventually_ofReal_nat (hT s)]
    with j hj hjβ hScale hStage
  intro E U hD hDrive s Q hQ t h
  have hJ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjPos := zero_lt_one.trans_le hJ
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hStageCut : (j : ℝ) ≤ A * physicalS j :=
    ((div_lt_iff₀ hS).mp (by simpa only [pow_one, physicalS] using hScale)).le
  have hQNorm := returns_norm E.ordinaryRows_norm Q hQ
  let V := S.scaling (physicalS j)
  have hRows := ScaledList.ordinaryRows_scale E₀ E hD
  rw [← hRows, returns_carry] at hQ
  obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
  have he : ∀ v, x.F.energy.P (Iic (B / physicalS j)) (U.d v) = U.d v := by
    rw [hDrive]
    exact (hCut j).1
  have hn : ∀ v, finiteCount x N (U.d v) := by
    rw [hDrive]
    exact (hCut j).2
  let τ := K.scaledPulse e j s
  let f (i : ℕ) := lowWait U centres h (carry V Q₀ (lowWait U centres (t + physicalS j) (τ.vec i)))
  have hGraph (i : ℕ) : (S.jointEnergy c.hbar 1).graphBound (1 : ℕ) (V.symm (f i)) (K₀ * g s i) := by
    have hIn : (S.jointEnergy c.hbar 1).graphBound l (V.symm (τ.vec i)) (g s i) := by
      change (S.jointEnergy c.hbar 1).graphBound l
        (V.symm (V ((K.pulse e s).vec i))) (g s i)
      rw [V.symm_apply_apply]
      exact hg s i
    have hWait := lowWait_unitGraph U hF hB he hn centres (t + physicalS j) hIn
    have hOpen := hRow Q₀ hQ₀ hWait
    have hEq (v : x.H.E) : Q₀ (V.symm v) = V.symm (carry V Q₀ v) := by
      rw [carryApply, V.symm_apply_apply]
    rw [hEq] at hOpen
    simpa only [f, K₀, W, mul_assoc] using lowWait_unitGraph U hF hB he hn centres h hOpen
  let L := x.F.energy.P (Iic A)
  let Z := x.F.number.P (Iic ((j^2 : ℕ) : ℝ))
  let z (i : ℕ) := L (Z (f i))
  have hL : IsStarProjection L := ⟨by
    change L * L = L
    unfold L
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self],
    x.F.energy.symm _ measurableSet_Iic⟩
  have hZ : IsStarProjection Z := ⟨by
    change Z * Z = Z
    unfold Z
    rw [← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self],
    x.F.number.symm _ measurableSet_Iic⟩
  have hContract {Q' : Op x.H} (hQ' : IsStarProjection Q') (v : x.H.E) : ‖Q' v‖ ≤ ‖v‖ :=
    (Q'.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hQ'.norm_le)
  have hMass : (∑' i, ENNReal.ofReal (‖z i‖^2)) ≤ 1 := by
    have hPoint (i : ℕ) : ‖z i‖ ≤ ‖τ.vec i‖ := by
      refine (hContract hL _).trans ((hContract hZ _).trans ?_)
      dsimp only [f]
      rw [QG.Scalar.Laboratory.labLowWait_norm, ← QG.Scalar.Laboratory.labLowWait_norm U centres (t + physicalS j) (τ.vec i)]
      exact ((carry V Q₀).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hQNorm)
    refine (ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (hPoint i) 2)).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) τ.trace_one.summable,
      τ.trace_one.tsum_eq, ENNReal.ofReal_one]
  refine ⟨z, ?_, ?_, hMass, ?_⟩
  · intro i
    change (L * (L * Z)) (f i) = (L * Z) (f i)
    rw [← mul_assoc, hL.1]
  · intro i
    change (Z * (L * Z)) (f i) = (L * Z) (f i)
    have hComm : Commute Z L := QG.Scalar.Integration.fockNumber_event_commutes_energy x.F measurableSet_Iic measurableSet_Iic
    rw [← mul_assoc, hComm.eq, mul_assoc, hZ.1]
  · change (∑' i, ENNReal.ofReal (‖f i - z i‖^2)) ≤ ENNReal.ofReal β
    have hPoint (i : ℕ) : ‖f i - z i‖ ≤ 2 * ((j : ℝ)⁻¹ * (K₀ * g s i)) := by
      obtain ⟨hE, hN⟩ := centre_cut_tails hF hJ hStageCut (hGraph i)
      have hDiff : ‖L (f i) - z i‖ ≤ ‖f i - Z (f i)‖ := by
        change ‖L (f i) - L (Z (f i))‖ ≤ _
        rw [← map_sub]
        exact hContract hL _
      exact ((norm_sub_le_norm_sub_add_norm_sub (f i) (L (f i)) (z i)).trans
        (add_le_add hE (hDiff.trans hN))).trans_eq (by ring)
    have hPrice : 0 ≤ 4 * ((j : ℝ)⁻¹)^2 := by positivity
    have hSmall : 4 * (j : ℝ)⁻¹ ≤ β := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hjPos).mpr (by
        have h := (div_le_iff₀ hβ).mp (hj₀.trans (Nat.cast_le.mpr hjβ))
        simpa only [mul_comm] using h)
    calc
      _ ≤ ∑' i, ENNReal.ofReal ((4 * ((j : ℝ)⁻¹)^2) * (K₀ * g s i)^2) := by
        apply ENNReal.tsum_le_tsum
        intro i
        apply ENNReal.ofReal_le_ofReal
        exact (pow_le_pow_left₀ (norm_nonneg _) (hPoint i) 2).trans_eq (by ring)
      _ = ENNReal.ofReal (4 * ((j : ℝ)⁻¹)^2) * T s := by
        dsimp only [T]
        simp_rw [ENNReal.ofReal_mul hPrice, mul_pow, ENNReal.ofReal_mul (sq_nonneg K₀)]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (4 * ((j : ℝ)⁻¹)^2) * ENNReal.ofReal j := by gcongr; exact hStage s
      _ = ENNReal.ofReal (4 * (j : ℝ)⁻¹) := by
        rw [← ENNReal.ofReal_mul hPrice]
        congr 1
        field_simp
      _ ≤ ENNReal.ofReal β := ENNReal.ofReal_le_ofReal hSmall

end QG.Scalar.Measurements.Laboratory
