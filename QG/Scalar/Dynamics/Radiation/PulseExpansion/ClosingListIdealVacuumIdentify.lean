import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumIdentifyAlgebra
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStoneRegistered
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareOrientationPhysical

/-! Identify the ideal vacuum tangent with the actual Stone derivative
from a comparison at one auxiliary strength. -/
noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private assigned_spectral_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph
open private idealVacuumIdentify_phase idealVacuumIdentify_displacement from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumIdentifyAlgebra

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c}

/-- The registered Taylor estimate has the literal spectral derivative
as its column by uniqueness at zero. -/
private theorem closingList_spectral_taylor_derivative
    {f : Factors x} (hf : Assigned x f) (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z)) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      let d := closingPulse c T z hz
      let W (t : ℝ) := closingSpectralRun w d L t x.F.o
      let u := rareReturn_exitDerivative w d L
      ⟪S.vac,u⟫_ℂ = 0 ∧ ∀ t : ℝ, ‖W t-S.vac-(t:ℂ) • u‖ ≤ D*L^(7/2:ℝ)*t^2 := by
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  have hF₀ : x.F.o = S.vac := by rw [hF]; rfl
  obtain ⟨D,hD,_,_,hRows⟩ := closingList_registered_stoneRows w A S B hx hF hf
    (closingPulse c T z hz) (closingPulse_closing c T z hz).1
    (closingPulse_scalarList c T z hz hs) 0 le_rfl
  refine ⟨D,hD,?_⟩
  filter_upwards [hRows, eventually_gt_atTop (0:ℝ)] with L hRows hL
  intro d W u
  obtain ⟨v,K,hRow,hK,_⟩ := hRows
  obtain ⟨u',hApprox⟩ := closingList_stoneWord_spectral_taylor w hL (assigned_spectral_vacuum hf) hRow
  obtain ⟨hZero,hDer,hOrth⟩ := closingList_rareOrientation_spectral_derivative hf w A S B hx T z hz hL
  have hT (t : ℝ) : ‖W t-S.vac-(t:ℂ) • u'‖ ≤ D*L^(7/2:ℝ)*t^2 :=
    (by simpa only [W,d,hF₀] using hApprox t : _ ≤ K*t^2).trans
      (mul_le_mul_of_nonneg_right hK (sq_nonneg _))
  have hDer' : HasDerivAt W u' 0 := by
    have hBig : (fun t : ℝ => W t-S.vac-t • u') =O[𝓝 (0 : ℝ)] (fun t => t^2) := by
      refine Asymptotics.IsBigO.of_bound (D*L^(7/2:ℝ)) (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg t), ← Complex.coe_smul]
      exact hT t
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hSmall := hBig.trans_isLittleO
      (by simpa only [pow_one] using
        (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by decide : 1 < 2)) :
        (fun t : ℝ => t^2) =o[𝓝 0] fun t => t)
    simpa only [show W 0 = S.vac from hZero, sub_sub, zero_add] using hSmall
  have hEq : u' = u := hDer'.unique hDer
  exact ⟨hOrth, fun t => hEq ▸ hT t⟩

/-- One auxiliary strength determines the first variation of the ideal
closing word in the same physical output identification. -/
theorem closingList_idealVacuum_identify
    {f : Factors x} (hf : Assigned x f) (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z)) :
    ∀ᶠ L : ℝ in atTop,
      let d := closingPulse c T z hz
      let W (t : ℝ) := closingSpectralRun w d L t x.F.o
      let u := rareReturn_exitDerivative w d L
      let t := L^(-(8:ℝ))
      ∀ (P : Unitary x.H x.H), P S.vac = S.vac → ∀ (v Y Z : x.H.E) (q : ℂ) (g : Amp),
        (∀ m ≠ 2, S.wave m v =ᵐ[volume] 0) → ‖v‖ ≤ L^(1/8:ℝ) →
        ‖P.symm u-v‖ ≤ 2*L^(-(1/2:ℝ)) → ⟪S.vac,Y⟫_ℂ = 0 →
        ‖q‖ = 1 → Amplitude g → normAmp g ≤ L^2*t^2 →
        ‖q • W t - P (S.displacement g Z)‖ ≤ L^(-(1/2:ℝ))*|t| →
        ‖Z - S.vac - t • Y‖ ≤ L^(-(1:ℝ))*|t| →
        ‖Y-P.symm u‖ ≤ L^(-(1/3:ℝ)) := by
  obtain ⟨D,hD,hRow⟩ := closingList_spectral_taylor_derivative hf w A S B hx T z hz hs
  filter_upwards [hRow, eventually_ge_atTop (3:ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (4:ℝ))).eventually_ge_atTop D,
    (tendsto_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).eventually_ge_atTop (54:ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (1/6:ℝ))).eventually_ge_atTop (30:ℝ)]
    with L hRow hThree hCost hFifty hThirty
  intro d W u t P hP v Y Z q g hv hvN haN hY hq hg hgN hClose hZ
  obtain ⟨hu,hTaylor⟩ := hRow
  let r := L^(-(1/2:ℝ))
  let a := P.symm u
  let G := S.displacement g
  let X := S.vac+(t:ℂ) • a
  let U := G.symm (P.symm (W t))
  have hL : 1 ≤ L := by linarith
  have hL₀ : 0 < L := by linarith
  have ht : 0 < t := Real.rpow_pos_of_pos hL₀ _
  have htOne : t ≤ 1 := by
    rw [← Real.rpow_zero L]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hL₀.le _
  have hr {p : ℝ} (hp : p ≤ -(1/2:ℝ)) : L^p ≤ r :=
    Real.rpow_le_rpow_of_exponent_le hL hp
  have hrV : r ≤ L^(1/8:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hPS : P.symm S.vac = S.vac := P.symm_apply_eq.mpr hP.symm
  have ha : ⟪S.vac,a⟫_ℂ = 0 := by
    rw [← hPS, show a = P.symm u from rfl, P.symm.inner_map_map, hu]
  have hSmall : t*‖a‖ ≤ 1 := by
    have haB : ‖a‖ ≤ 3*L^(1/8:ℝ) := by
      have h := norm_le_norm_sub_add a v
      linarith
    calc
      _ ≤ t*(3*L^(1/8:ℝ)) := mul_le_mul_of_nonneg_left haB ht.le
      _ = 3*L^(-(63/8:ℝ)) := by dsimp only [t]; rw [mul_left_comm, ← Real.rpow_add hL₀]; norm_num
      _ ≤ 3*L^(-(1:ℝ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)
      _ ≤ 1 := by rw [Real.rpow_neg_one, ← div_eq_mul_inv]; exact (div_le_one hL₀).mpr hThree
  have htaylor : ‖P.symm (W t)-X‖ ≤ r*t := by
    have hMap : P.symm (W t-S.vac-(t:ℂ) • u) = P.symm (W t)-X := by
      rw [map_sub, map_sub, map_smul, hPS, sub_sub]
    rw [← hMap, P.symm.norm_map]
    refine (hTaylor t).trans ?_
    calc
      _ ≤ L^(4:ℝ)*L^(7/2:ℝ)*t^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCost (Real.rpow_nonneg hL₀.le _)) (sq_nonneg _)
      _ = r*t := by
        rw [pow_two, ← mul_assoc, ← Real.rpow_add hL₀]
        change (L^((4:ℝ)+7/2)*L^(-(8:ℝ)))*t = _
        rw [← Real.rpow_add hL₀]
        norm_num [r]
  have hVac : normAmp g ≤ r*t := by
    refine hgN.trans ?_
    rw [pow_two t, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ht.le
    change L^2*L^(-(8:ℝ)) ≤ r
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL₀]
    exact hr (by norm_num)
  have hPair : 54*normAmp g*‖v‖ ≤ r := by
    calc
      _ ≤ L^(1/2:ℝ)*(L^2*t^2)*L^(1/8:ℝ) := by
        have hgn : 0 ≤ normAmp g := Real.sqrt_nonneg _
        exact mul_le_mul (mul_le_mul hFifty hgN hgn (Real.rpow_nonneg hL₀.le _))
          hvN (norm_nonneg _) (by positivity)
      _ ≤ L^(1/2:ℝ)*(L^2*t)*L^(1/8:ℝ) := by
        gcongr
        simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left htOne ht.le
      _ = L^(-(43/8:ℝ)) := by
        dsimp only [t]
        rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL₀, ← Real.rpow_add hL₀,
          ← Real.rpow_add hL₀]
        congr 1
        norm_num
      _ ≤ r := hr (by norm_num)
  have hDisp : ‖G.symm X-X‖ ≤ 6*r*t := by
    rw [← G.norm_map (G.symm X-X), map_sub, G.apply_symm_apply, norm_sub_rev]
    refine (idealVacuumIdentify_displacement S hg hv ht.le).trans ?_
    calc
      _ ≤ r*t + t*(2*(2*r)+r) := add_le_add hVac (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left haN (by norm_num)) hPair) ht.le)
      _ = _ := by ring
  have hPull : ‖U-X‖ ≤ 7*r*t := by
    refine (norm_sub_le_norm_sub_add_norm_sub U (G.symm X) X).trans ?_
    have h : ‖U-G.symm X‖ ≤ r*t := by
      change ‖G.symm (P.symm (W t))-G.symm X‖ ≤ _
      rw [← map_sub, G.symm.norm_map]
      exact htaylor
    exact (add_le_add h hDisp).trans_eq (by ring)
  have hQ : ‖q • U-Z‖ ≤ r*t := by
    have hEq : G.symm (P.symm (q • W t - P (G Z))) = q • U-Z := by
      simp only [map_sub,map_smul,P.symm_apply_apply,G.symm_apply_apply,U]
    rw [← hEq, G.symm.norm_map, P.symm.norm_map]
    simpa only [abs_of_pos ht] using hClose
  have hZ' : ‖Z-(S.vac+(t:ℂ) • Y)‖ ≤ r*t := by
    rw [← sub_sub, Complex.coe_smul]
    exact (by simpa only [abs_of_pos ht] using hZ : _ ≤ L^(-(1:ℝ))*t).trans
      (mul_le_mul_of_nonneg_right (hr (by norm_num)) ht.le)
  have hAll : ‖q • X-(S.vac+(t:ℂ) • Y)‖ ≤ (10*r)*t := by
    have h : ‖q • X-q • U‖ ≤ 7*r*t := by
      rw [← smul_sub, norm_smul, hq, one_mul, norm_sub_rev]
      exact hPull
    refine (norm_sub_le_norm_sub_add_norm_sub (q • X) (q • U) _).trans ?_
    refine (add_le_add h (norm_sub_le_norm_sub_add_norm_sub _ Z _)).trans ?_
    calc
      _ ≤ 7*r*t + (r*t+r*t) := add_le_add le_rfl (add_le_add hQ hZ')
      _ = 9*r*t := by ring
      _ ≤ (10*r)*t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) hr₀) ht.le
  have hFinal := idealVacuumIdentify_phase S.vac_norm ha hY ht hAll hSmall
  refine hFinal.trans ?_
  calc
    _ = 30*r := by ring
    _ ≤ L^(1/6:ℝ)*r := mul_le_mul_of_nonneg_right hThirty hr₀
    _ = L^(-(1/3:ℝ)) := by dsimp only [r]; rw [← Real.rpow_add hL₀]; norm_num

end QG.Scalar.Dynamics.Radiation
