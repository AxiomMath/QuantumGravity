import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftChargeTransport
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftReachedEnergy
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSuffixData
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInner

/-! Actual small-entry charge prices from fitted residual transport. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson Recognition Canonical Scattering QG.Spectral Fields
open private toAmp_smul_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private graphBound_add_rare graphBound_smul_rare
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem softCharge_first_graph (E : Spectrum x.H) (hE : E.nonnegative)
    {l R D B H : ℝ} (hl : 1 ≤ l) (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hHD : H+D ≤ l^(1/8:ℝ)) (hGrow : 2 ≤ l^(1/16:ℝ)) {z u : x.H.E}
    (hNorm : ‖z-u‖ ≤ l^(-(1/4:ℝ))*B)
    (hZ : E.graphBound 2 z (H*R^2*B))
    (hU₁ : E.graphBound 1 u (D*R*B)) (hU₂ : E.graphBound 2 u (D*R^2*B)) :
    E.graphBound 1 z ((D+1)*R*B) := by
  have hl₀ := zero_lt_one.trans_le hl
  let A := l^(-(1/4:ℝ))*B
  let ρ := R*l^(3/16:ℝ)
  have hρ : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le hR
    (Real.one_le_rpow hl (by norm_num))
  have hUNeg : E.graphBound 2 (-u) (D*R^2*B) := by
    simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using
      graphBound_smul_rare (-1 : ℂ) hU₂
  have hTop := graphBound_add_rare hZ hUNeg
  rw [← sub_eq_add_neg] at hTop
  have hDiff : E.graphBound (2:ℕ) (z-u) (A*ρ^2) := by
    apply graphBound_mono_carry E (by simpa only [Nat.cast_ofNat] using hTop)
    calc
      _ = (H+D)*R^2*B := by ring
      _ ≤ l^(1/8:ℝ)*R^2*B := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hHD (sq_nonneg _)) hB
      _ = A*ρ^2 := by
        dsimp only [A,ρ]
        rw [mul_pow, ← Real.rpow_mul_natCast hl₀.le, Nat.cast_ofNat]
        have hPow : l^(-(1/4:ℝ)) * l^(3/16*2:ℝ) = l^(1/8:ℝ) := by
          rw [← Real.rpow_add hl₀]; norm_num
        rw [← hPow]
        ring
  have hFirst := softBall_intermediate E hE hρ hNorm hDiff
    (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ) ≤ (↑(2:ℕ):ℝ) by norm_num)
  have hErr : E.graphBound 1 (z-u) (R*B) := by
    apply graphBound_mono_carry E hFirst
    rw [Real.rpow_one]
    dsimp only [ρ]
    have hPow : l^(-(1/4:ℝ)) * l^(3/16:ℝ) = l^(-(1/16:ℝ)) := by
      rw [← Real.rpow_add hl₀]; norm_num
    calc
      _ = 2 * (l^(-(1/4:ℝ)) * l^(3/16:ℝ)) * (R*B) := by ring
      _ ≤ _ := by
        rw [hPow, Real.rpow_neg hl₀.le]
        have hRate : 2 * (l^(1/16:ℝ))⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hl₀ _), one_mul]
          exact hGrow
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hRate
          (mul_nonneg (zero_le_one.trans hR) hB)
  have hAll := graphBound_add_rare hErr hU₁
  rw [sub_add_cancel] at hAll
  exact graphBound_mono_carry E hAll (by ring_nf; exact le_rfl)

set_option maxHeartbeats 1000000 in
/-- Transport and the low-count comparison supply the full three fitted
charge prices with the original small-entry cutoff and broad witness. -/
theorem fittedChargePrices_of_transport (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1) :
    ∃ ε > (0 : ℝ), ∀ (w : Field x) (e : Canonical.Background x) (d : History)
        (L b : ℕ → ℝ) (y grad : ℕ → Amp) (F : ℝ → Amp → ℝ) (r : Amp),
      FittedEndpoint e d L b y grad F → SmallSignal L b → Canonical.ReturnWave e d r →
      FittedChargeTransport w f S d L b y grad F R₀.d.windows ε →
      FittedChargePrices w f S d L b y grad F := by
  obtain ⟨ε,hε,hInsertion⟩ := softEnergy_reached_radial_pullback R₀ S hF hControl hLower hUpper hOrder
  refine ⟨ε,hε,?_⟩
  intro w e d L b y grad F r hEnd hsmall hr hTransport
  obtain ⟨κ,G,D,hD,hκ,hG,hGeo,hStage,hOrders,hHilbert,hBroad⟩ := hTransport
  choose H hH hBand using hOrders
  let U (n : ℕ) := fittedDisplacement (x := x) S (L n) (b n) (y n)
  let Jf (n : ℕ) := fittedFrame f S (L n) (b n) (y n)
  let s := countScale L b
  let E := (S.fock c.hbar).energy
  let out (n : ℕ) (v : x.H.E) := exitRun w d (L n) (b n) (x.F.scaling (L n) v)
  let z (n : ℕ) (v : x.H.E) := (Jf n).symm (out n v)
  have hEx : x.F.energy = E := by rw [hF]
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have hL := hsmall.1.eventually_ge_atTop 1
  have hb := hsmall.2.eventually self_mem_nhdsWithin
  have hAmp := (hEnd.1.limits hr hsmall.2).1.2.1
  obtain ⟨M,hM,hYM⟩ := softSuffix_label_bounds hEnd hsmall hr
  let Raw (n : ℕ) (C : ℝ) := κ n * |b n| ≤ 1 →
    ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(9/10:ℝ) →
    ∀ v : x.H.E, rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) →
    ∀ {a : x.H.E}, Graph x.F.energy.operator (U n (z n v)) (U n a) →
      ∃ err, Graph x.F.energy.operator (f.radial (U n (z n v))) (f.radial (U n (a+err))) ∧
        ‖err‖ ≤ C * (L n)^(-(3:ℝ)) * ((2:ℝ)^j)^3 * ‖v‖
  have hMono : ∀ᶠ n in atTop, ∀ C C', 0 ≤ C → C ≤ C' → Raw n C → Raw n C' := by
    filter_upwards [hL] with n hn
    intro C C' _ hCC' hRaw hSmall j hj v hv a ha
    refine (hRaw hSmall j hj v hv ha).imp fun _ h => ⟨h.1,h.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg (zero_le_one.trans hn) _))
      (by positivity)) (norm_nonneg _)
  have hPrice : ∀ ξ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, Raw n (C*(L n)^ξ) := by
    intro ξ hξ
    obtain ⟨k,_,hApply⟩ := hInsertion M hM (half_pos hξ)
    refine ⟨1,zero_le_one,?_⟩
    filter_upwards [hsmall.1.eventually hApply,hL,hb,hAmp,hStage,hBand 0,hBand k,
      hH 0 (ξ/2) (half_pos hξ),hH k (ξ/2) (half_pos hξ)]
      with n hApply hL hbₙ hAmpₙ hStage hB₀ hBₖ hH₀ hHₖ
    intro hSmall j hj v hv a ha
    let R := (2:ℝ)^j
    let B := (L n)^(ξ/2) * ‖v‖
    have hb₀ : b n ≠ 0 := hbₙ
    have hL₀ := zero_lt_one.trans_le hL
    have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
    have hAmp' : Amplitude (toAmp c (y n)) := by
      have h := line_valid hAmpₙ (b n ^ 2)
      rw [toAmp_smul_eq, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hb₀),
        one_smul] at h
      exact h
    have hNorm : ‖z n v‖ ≤ B := by
      obtain ⟨q,hq,hqN⟩ := hB₀ hSmall j hj v hv
      have hq' := (powerZero E (z n v) q).mp (by simpa only [Nat.cast_zero] using hq)
      rw [← hq'] at hqN
      have hqN' : ‖z n v‖ ≤ |H 0 n| *‖v‖ := by simpa only [pow_zero,mul_one] using hqN
      exact hqN'.trans (mul_le_mul_of_nonneg_right
        (by simpa only [zero_add] using hH₀) (norm_nonneg _))
    have hGraph : x.F.energy.graphBound k (z n v) (B*R^k) := by
      rw [hEx]
      apply graphBound_mono_carry E (hBₖ hSmall j hj v hv)
      dsimp only [B]
      calc
        _ ≤ (L n)^(ξ/2)*R^k*‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by simpa only [zero_add] using hHₖ) (by positivity))
          (norm_nonneg _)
        _ = _ := by ring
    have hU := fittedDisplacement_eq_soft S (u := L n) hb₀ (y n)
    change Graph x.F.energy.operator (U n (z n v)) (U n a) at ha
    have hUD : U n = (S.displacement (L n • toAmp c (y n))).trans (S.scaling (L n)) := hU
    rw [hUD] at ha
    obtain ⟨err,herr,hN⟩ := hApply (hEnd.1.1 n) (fun m => hYM m n) hAmp' (hStage hSmall)
      hR hj hNorm hGraph ha
    refine ⟨err,?_,hN.trans_eq ?_⟩
    · rwa [hUD]
    · change (L n)^(-3+ξ/2)*R^3*B = (1*(L n)^ξ)*(L n)^(-(3:ℝ))*R^3*‖v‖
      dsimp only [B]
      calc
        _ = ((L n)^(-3+ξ/2)*(L n)^(ξ/2))*R^3*‖v‖ := by ring
        _ = ((L n)^ξ * (L n)^(-(3:ℝ)))*R^3*‖v‖ := by
          rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
          congr 3
          ring
        _ = _ := by ring
  obtain ⟨G₀,hG₀,hRaw⟩ := subpower_of_eventual_prices hsmall.1 Raw hMono hPrice
  let Q (n : ℕ) := |G n| + |H 1 n| + |G₀ n|
  have hQ : subpower atTop L Q 0 := by
    have h := subpower_zero_add hsmall.1 (subpower_zero_add hsmall.1 hG (hH 1)) hG₀
    have hAbs (n : ℕ) : abs (|G n| + |H 1 n|) = |G n| + |H 1 n| :=
      abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    simpa only [Q,hAbs] using h
  have hQn (n : ℕ) : 0 ≤ Q n := by dsimp only [Q]; positivity
  have hQG (n : ℕ) : |G n| ≤ |Q n| := by
    rw [abs_of_nonneg (hQn n)]
    dsimp only [Q]
    linarith [abs_nonneg (H 1 n),abs_nonneg (G₀ n)]
  have hQ₁ (n : ℕ) : |H 1 n| ≤ |Q n| := by
    rw [abs_of_nonneg (hQn n)]
    dsimp only [Q]
    linarith [abs_nonneg (G n),abs_nonneg (G₀ n)]
  have hQ₀ (n : ℕ) : |G₀ n| ≤ |Q n| := by
    rw [abs_of_nonneg (hQn n)]
    dsimp only [Q]
    linarith [abs_nonneg (G n),abs_nonneg (H 1 n)]
  have hGrow := Tendsto.eventually_ge_atTop
    ((tendsto_rpow_atTop (show 0 < (1/16:ℝ) by norm_num)).comp hsmall.1) (max 2 D)
  have hLowFirst : ∀ᶠ n in atTop, κ n * |b n| ≤ 1 → s n ≤ (L n)^(1/4:ℝ) →
      ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(1/100:ℝ) →
      ∀ v : x.H.E, rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) →
      E.graphBound 1 (z n v) ((D+1)*(2:ℝ)^j*‖v‖) := by
    filter_upwards [hHilbert,hBand 2,hH 2 (1/16) (by norm_num),hGrow,hL]
      with n hHilbert hBand hSub hGrow hLn
    intro hS hs j hj v hv
    have hj' := hj.trans (Real.rpow_le_rpow_of_exponent_le hLn (show (1/100:ℝ) ≤ 9/10 by norm_num))
    obtain ⟨u,hNorm,hU₁,hU₂⟩ := hHilbert hS hs j hj v hv
    have hHD : |H 2 n| + D ≤ (L n)^(1/8:ℝ) := by
      have hGrow' := (le_max_left 2 D).trans hGrow
      calc
        _ ≤ (L n)^(1/16:ℝ) + (L n)^(1/16:ℝ) :=
          add_le_add (by simpa only [zero_add] using hSub) ((le_max_right 2 D).trans hGrow)
        _ = 2*(L n)^(1/16:ℝ) := by ring
        _ ≤ (L n)^(1/16:ℝ) * (L n)^(1/16:ℝ) := mul_le_mul_of_nonneg_right hGrow'
          (Real.rpow_nonneg (zero_le_one.trans hLn) _)
        _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hLn)]; norm_num
    exact softCharge_first_graph E hE hLn (one_le_pow₀ (by norm_num)) (norm_nonneg _) hHD
      ((le_max_left 2 D).trans hGrow) hNorm (hBand hS j hj' v hv) hU₁ hU₂
  refine ⟨κ,Q,D+1,by linarith,hκ,hQ,?_,?_,?_⟩
  · filter_upwards [hGeo,hLowFirst,hBand 1,hL,hRaw] with n hGeo hLow hBand hLn hRaw
    intro hS j hj v hv
    let R := (2:ℝ)^j
    let A := if s n ≤ (L n)^(1/4:ℝ) then 1 else |Q n|
    have hj' := hj.trans (Real.rpow_le_rpow_of_exponent_le hLn (show (1/100:ℝ) ≤ 9/10 by norm_num))
    have hOneQ : 1 ≤ |Q n| := hGeo.2.trans ((le_abs_self _).trans (hQG n))
    have hR₀ : 0 ≤ R := by positivity
    change E.graphBound 1 (z n v) (A*((D+1)*R)*‖v‖) ∧
      ∀ {a : x.H.E}, Graph x.F.energy.operator (U n (z n v)) (U n a) → ∃ err,
        Graph x.F.energy.operator (f.radial (U n (z n v))) (f.radial (U n (a+err))) ∧
          ‖err‖ ≤ A*(|Q n| *(L n)^(-(3:ℝ))*R^3)*‖v‖
    constructor
    · by_cases hs : s n ≤ (L n)^(1/4:ℝ)
      · simpa only [A,ite_eq_left hs,one_mul] using hLow hS hs j hj v hv
      · apply graphBound_mono_carry E (by simpa only [Nat.cast_one,pow_one] using hBand hS j hj' v hv)
        rw [show A = |Q n| from ite_eq_right hs]
        calc
          _ ≤ |Q n| * R * ‖v‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hQ₁ n) hR₀) (norm_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left hR₀ (by linarith)) (abs_nonneg _)) (norm_nonneg _)
    · intro a ha
      obtain ⟨err,herr,hN⟩ := hRaw hS j hj' v hv ha
      refine ⟨err,herr,hN.trans ?_⟩
      have hA : 1 ≤ A := by dsimp only [A]; split_ifs; exacts [le_rfl,hOneQ]
      calc
        _ ≤ |Q n| *(L n)^(-(3:ℝ))*R^3*‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hQ₀ n)
            (Real.rpow_nonneg (zero_le_one.trans hLn) _)) (pow_nonneg hR₀ _)) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
          (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hLn) _))
            (pow_nonneg hR₀ _)) hA) (norm_nonneg _)
  · filter_upwards [hBand 1] with n hBand
    intro hS j _ hj v hv
    rw [hEx]
    apply graphBound_mono_carry E (by simpa only [Nat.cast_one,pow_one] using hBand hS j hj v hv)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hQ₁ n) (by positivity))
      (norm_nonneg _)
  · filter_upwards [hBroad,hL] with n hBroad hLn
    intro hS j hj v hv
    obtain ⟨φ,hNorm,hGraph,hComp⟩ := hBroad hS j hj v hv
    refine ⟨φ,hNorm.trans ?_,graphBound_mono_carry E hGraph ?_,softCharge_raw_mono ?_ hComp⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (Real.rpow_nonneg (zero_le_one.trans hLn) _)) (Real.rpow_nonneg (by positivity) _))
        (norm_nonneg _)
    all_goals
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hQG n) (by positivity))
        (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
