import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadClock
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftUpperSuffix

/-! Fitted moment prices when the inverse strength grows subpolynomially. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Fields QG.Spectral
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {d : History}
    {L b : ℕ → ℝ} {y grad : ℕ → Amp} {r : Amp} {F : ℝ → Amp → ℝ}

private theorem broadMoment_graph_error (S : Sectors x.H) (hL : Tendsto L atTop atTop)
    {u v : ℕ → x.H.E}
    (hTop : ∀ m : ℕ, ∀ ξ > (0 : ℝ), ∀ᶠ n in atTop,
      (S.fock c.hbar).energy.graphBound m (u n) ((L n)^ξ) ∧
      (S.fock c.hbar).energy.graphBound m (v n) ((L n)^ξ))
    (hNorm : ∀ᶠ n in atTop, ‖u n - v n‖ ≤ (L n)^(-(1/4:ℝ))) :
    ∀ k : ℕ, ∀ᶠ n in atTop,
      (S.fock c.hbar).energy.graphBound k (u n - v n) ((L n)^(-(1/16:ℝ))) := by
  intro k
  let E := (S.fock c.hbar).energy
  let N := 8*(k+1)
  let σ : ℝ := 1/(16*((k:ℝ)+1))
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσN : σ*(N:ℝ) = 1/2 := by
    dsimp only [σ,N]
    push_cast
    field_simp
    norm_num
  have hσk : σ*(k:ℝ) ≤ 1/16 := by
    calc
      _ ≤ σ*((k:ℝ)+1) := mul_le_mul_of_nonneg_left (by linarith) hσ.le
      _ = _ := by dsimp only [σ]; field_simp
  have hkN : (k:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast (show k ≤ N by dsimp only [N]; omega)
  have hTwo := ((tendsto_rpow_atTop (show 0 < (1/16:ℝ) by norm_num)).comp hL).eventually_ge_atTop 2
  filter_upwards [hTop N (1/16) (by norm_num),hNorm,hL.eventually_ge_atTop 1,hTwo]
    with n ⟨hu,hv⟩ hNorm hn hTwo
  have hl := zero_lt_one.trans_le hn
  change 2 ≤ (L n)^(1/16:ℝ) at hTwo
  have hInput : E.graphBound N (u n - v n) ((L n)^(-(1/4:ℝ))*((L n)^σ)^N) := by
    obtain ⟨p,hp,hpN⟩ := hu
    obtain ⟨q,hq,hqN⟩ := hv
    refine ⟨p-q,graphSub hp hq,(norm_sub_le _ _).trans ((add_le_add hpN hqN).trans ?_)⟩
    calc
      _ = 2*(L n)^(1/16:ℝ) := by ring
      _ ≤ (L n)^(1/16:ℝ)*(L n)^(1/16:ℝ) :=
        mul_le_mul_of_nonneg_right hTwo (by positivity)
      _ ≤ (L n)^(-(1/4:ℝ))*((L n)^σ)^N := by
        rw [← Real.rpow_mul_natCast hl.le,hσN,← Real.rpow_add hl,← Real.rpow_add hl]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hMid := softBall_intermediate E (S.energyScale c.quantum).nonnegative
    (Real.one_le_rpow hn hσ.le) hNorm hInput (Nat.cast_nonneg k) hkN
  apply graphBound_mono_carry E hMid
  calc
    _ = 2*(L n)^(-(1/4:ℝ)+σ*(k:ℝ)) := by
      rw [← Real.rpow_mul hl.le,mul_assoc,← Real.rpow_add hl]
    _ ≤ 2*(L n)^(-(3/16:ℝ)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by norm_num)
    _ ≤ (L n)^(1/16:ℝ)*(L n)^(-(3/16:ℝ)) :=
      mul_le_mul_of_nonneg_right hTwo (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hl]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

set_option maxHeartbeats 1000000 in
/-- The broad regime needs only the tangent comparison and the raw time
insertion on higher input graphs. -/
theorem fittedMomentPrices_of_broad (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hsmall : SmallSignal L b)
    (hb : subpower atTop L (fun n => |b n|⁻¹) 0)
    (hr : Canonical.ReturnWave e d r) (hs : Tendsto (countScale L b) atTop atTop)
    (hEnd : FittedEndpoint e d L b y grad F)
    (v : ℕ → x.H.E) (α : ℕ → ℂ) (V : ℕ → Unitary x.H x.H)
    (hα : ∀ n, ‖α n‖ = 1) (hv : ∀ᶠ n in atTop, ‖v n‖ = 1)
    (hClose : rapid atTop L (fun n => ‖v n - α n • exitRun w d (L n) (b n) x.o‖))
    (hV : FittedTangentAt S V atTop)
    (hTop : ∀ m : ℕ, ∀ ξ > (0 : ℝ), ∀ᶠ n in atTop,
      (S.fock c.hbar).energy.graphBound m ((fittedFrame f S (L n) (b n) (y n)).symm (v n))
        ((L n)^ξ) ∧ (S.fock c.hbar).energy.graphBound m (V n S.vac) ((L n)^ξ))
    (hVac : ∀ᶠ n in atTop,
      ‖(fittedFrame f S (L n) (b n) (y n)).symm (v n) - V n S.vac‖ ≤ (L n)^(-(1/4:ℝ)))
    (hRaw : ∀ m : ℕ, ∃ k : ℕ, ∀ᶠ n in atTop,
      BroadTimeGraph f S (L n) (b n) (y n) (grad n) (F (L n) (y n)) m k) :
    FittedMomentPrices w f S d L b y grad F := by
  let E := (S.fock c.hbar).energy
  let Jf (n : ℕ) := fittedFrame f S (L n) (b n) (y n)
  let small := {n | |b n| ≤ L n ^ (-(1/8:ℝ))}
  let upper : Filter ℕ := atTop ⊓ 𝓟 smallᶜ
  have hUpper : upper ≤ atTop := inf_le_left
  have hLower : atTop ⊓ 𝓟 small = (⊥ : Filter ℕ) := by
    apply inf_principal_eq_bot.mpr
    filter_upwards [hb (1/16) (by norm_num),hsmall.1.eventually_gt_atTop 1,
      hsmall.2.eventually self_mem_nhdsWithin] with n hInv hn hb₀
    have hb₀ : 0 < |b n| := abs_pos.mpr hb₀
    have hl := zero_lt_one.trans hn
    have hInv' : |b n|⁻¹ ≤ (L n)^(1/16:ℝ) := by
      simpa only [abs_inv,abs_abs,zero_add] using hInv
    have hStrength : (L n)^(-(1/16:ℝ)) ≤ |b n| := by
      rw [Real.rpow_neg hl.le]
      exact (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hl _)).mpr
        (by simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hb₀).mp hInv')
    exact not_le.mpr ((Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num)).trans_le hStrength)
  have hTangent : ∀ k : ℕ, ∀ᶠ n in upper, E.graphBound k (V n S.vac)
      ((L n)^(1/(32*((k:ℝ)+1)))) := by
    intro k
    exact ((hTop k _ (by positivity)).mono (fun _ hn => hn.2)).filter_mono hUpper
  have hError := broadMoment_graph_error S hsmall.1 hTop hVac
  have hTime := softUpperSuffix_clockReachedTime S hF hEnd hsmall hr hs v V hTangent
    (fun k => (hError k).filter_mono hUpper) (fun m => by
      obtain ⟨k,hk⟩ := hRaw m
      exact ⟨k,hk.filter_mono hUpper⟩)
  apply fittedMomentPrices_of_raw w f S hF hr hsmall hs hEnd
  refine ⟨v,α,V,hα,hv,hClose,?_,?_,?_⟩
  · obtain ⟨T,P,B,hT,hInv,hB,hW⟩ := hV
    exact ⟨T,P,B,hT,fun u => (hInv u).mono_left hUpper,hB.filter_mono hUpper,
      hW.filter_mono hUpper⟩
  · intro k
    rw [hLower]
    exact eventually_bot
  · intro k
    filter_upwards [hTangent k,(hError k).filter_mono hUpper,hTime k] with n hT hE hTime
    exact ⟨hT,hE,hTime⟩

end QG.Scalar.Dynamics.Radiation
