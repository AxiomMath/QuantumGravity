import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadCharge
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJoint
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadMoment

/-! Normalized broad exit columns from all-precision forward comparison. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral QG.Scalar.Dynamics.Einstein
open private inverse_scale_column from QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {d : History}
    {L b : ℕ → ℝ} {y grad : ℕ → Amp} {r : Amp} {F : ℝ → Amp → ℝ}

set_option maxHeartbeats 1400000 in
/-- A diagonal of the higher precision columns is normalized without losing
either the rapid Hilbert approximation or the subpower free-energy bounds. -/
private theorem broadExit_column (S : Sectors x.H) (hL : Tendsto L atTop atTop)
    (U : ℕ → Unitary x.H x.H)
    (hApprox : ∀ k : ℕ, ∃ u : ℕ → x.H.E, JointColumn (S.jointEnergy c.hbar 1) L u ∧
      ∀ᶠ n in atTop, ‖u n - U n S.vac‖ ≤ L n ^ (-((k : ℝ) + 1))) :
    ∃ v : ℕ → x.H.E, (∀ᶠ n in atTop, ‖v n‖ = 1) ∧
      (∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖v n - U n S.vac‖ ≤ 2 * L n ^ (-p)) ∧
      ∀ m : ℕ, ∀ ξ > (0 : ℝ), ∀ᶠ n in atTop,
        (S.fock c.hbar).energy.graphBound m (v n) (L n ^ ξ) := by
  classical
  choose u hu hErr using hApprox
  let E := (S.fock c.hbar).energy
  let Ready (n k : ℕ) :=
    (∀ m : Fin (k + 1), E.graphBound (m : ℕ) (u k n) (L n ^ (1 / ((k : ℝ) + 1)))) ∧
      ‖u k n - U n S.vac‖ ≤ L n ^ (-((k : ℝ) + 1))
  have hReady (k : ℕ) : ∀ᶠ n in atTop, Ready n k := by
    have hm : ∀ᶠ n in atTop, ∀ m : Fin (k + 1),
        E.graphBound (m : ℕ) (u k n) (L n ^ (1 / ((k : ℝ) + 1))) :=
      eventually_all.mpr fun m => jointColumn_energy (u k) S hL (hu k) m _ (by positivity)
    exact hm.and (hErr k)
  let k (n : ℕ) := Nat.findGreatest (Ready n) n
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j, hReady j] with n hn h
    exact Nat.le_findGreatest hn h
  have hSelected : ∀ᶠ n in atTop, Ready n (k n) :=
    (hReady 0).mono fun n hn => Nat.findGreatest_spec (Nat.zero_le n) hn
  let w (n : ℕ) := u (k n) n
  let v (n : ℕ) := (‖w n‖⁻¹ : ℂ) • w n
  have hVac (n : ℕ) : ‖U n S.vac‖ = 1 := by rw [LinearIsometryEquiv.norm_map, S.vac_norm]
  have hHalf : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ ‖w n‖ := by
    filter_upwards [hSelected, hL.eventually_ge_atTop 2] with n hSel hn
    have hOne : 1 ≤ L n := (by norm_num : (1 : ℝ) ≤ 2).trans hn
    have hSmall : ‖w n - U n S.vac‖ ≤ 1 / 2 := by
      refine hSel.2.trans ((Real.rpow_le_rpow_of_exponent_le hOne
        (show -((k n : ℝ) + 1) ≤ -1 by
          linarith [show (0 : ℝ) ≤ (k n : ℝ) from Nat.cast_nonneg _])).trans ?_)
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by norm_num) hn
    have h := norm_sub_norm_le (U n S.vac) (w n)
    rw [hVac n, norm_sub_rev] at h
    linarith
  have hVnorm : ∀ᶠ n in atTop, ‖v n‖ = 1 := by
    filter_upwards [hHalf] with n hn
    have hw : 0 < ‖w n‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hn
    dsimp only [v]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw.le, inv_mul_cancel₀ hw.ne']
  have hNormCost : ∀ᶠ n in atTop, ‖v n - U n S.vac‖ ≤ 2 * ‖w n - U n S.vac‖ := by
    filter_upwards [hHalf] with n hn
    have hw : 0 < ‖w n‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hn
    have hMove : ‖v n - w n‖ = |1 - ‖w n‖| := by
      rw [show v n - w n = ((‖w n‖⁻¹ : ℂ) - 1) • w n by simp [v, sub_smul],
        norm_smul, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      calc
        _ = |‖w n‖⁻¹ - 1| * |‖w n‖| := by rw [abs_of_nonneg hw.le]
        _ = |1 - ‖w n‖| := by rw [← abs_mul, sub_mul, inv_mul_cancel₀ hw.ne', one_mul]
    have hDelta := abs_norm_sub_norm_le (U n S.vac) (w n)
    rw [hVac n, norm_sub_rev, ← hMove] at hDelta
    exact (norm_sub_le_norm_sub_add_norm_sub _ (w n) _).trans (by linarith)
  refine ⟨v, hVnorm, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj⟩ := exists_nat_gt p
    filter_upwards [hSelected, hNormCost, hk.eventually_ge_atTop j, hL.eventually_ge_atTop 1]
      with n hSel hNorm hK hScale
    have hJ : (j : ℝ) ≤ k n := by exact_mod_cast hK
    exact hNorm.trans (mul_le_mul_of_nonneg_left
      (hSel.2.trans (Real.rpow_le_rpow_of_exponent_le hScale (by linarith))) (by norm_num))
  · intro m ξ hξ
    obtain ⟨j, hj⟩ := exists_nat_gt (2 / ξ)
    let M := max m j
    have hGrow := ((tendsto_rpow_atTop (half_pos hξ)).comp hL).eventually_ge_atTop 2
    filter_upwards [hSelected, hHalf, hk.eventually_ge_atTop M, hL.eventually_ge_atTop 1, hGrow]
      with n hSel hN hK hScale hGrow
    have hm : m < k n + 1 := Nat.lt_succ_of_le ((le_max_left m j).trans hK)
    have hjn : (j : ℝ) ≤ k n := by exact_mod_cast (le_max_right m j).trans hK
    have hExponent : 1 / ((k n : ℝ) + 1) ≤ ξ / 2 := by
      have hprod := (div_lt_iff₀ hξ).mp hj
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr hjn) hξ.le]
    have hw : 0 < ‖w n‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hN
    have hInv : ‖(‖w n‖⁻¹ : ℂ)‖ ≤ 2 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hw.le]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hN).trans_eq (by norm_num)
    obtain ⟨z, hz, hzN⟩ := hSel.1 ⟨m, hm⟩
    refine ⟨(‖w n‖⁻¹ : ℂ) • z,
      graphMem.mpr ((E.power m).graph.smul_mem _ (graphMem.mp hz)), ?_⟩
    rw [norm_smul]
    calc
      _ ≤ 2 * (L n ^ (ξ / 2)) := mul_le_mul hInv
        (hzN.trans (Real.rpow_le_rpow_of_exponent_le hScale hExponent)) (norm_nonneg _) (by norm_num)
      _ ≤ L n ^ (ξ / 2) * L n ^ (ξ / 2) :=
        mul_le_mul_of_nonneg_right hGrow (by positivity [zero_le_one.trans hScale])
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hScale), add_halves]

set_option maxHeartbeats 1600000 in
/-- The fitted exit moment bounds follow from a checked forward expansion
on the vacuum and from the supplied raw time graph comparisons. -/
theorem fittedMomentPrices_of_expansion (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hsmall : SmallSignal L b)
    (hb : subpower atTop L (fun n => |b n|⁻¹) 0)
    (hr : Canonical.ReturnWave e d r) (hs : Tendsto (countScale L b) atTop atTop)
    (hEnd : FittedEndpoint e d L b y grad F)
    (ha : Assigned x f) (hParticle : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    (V : ℕ → Unitary x.H x.H) (hV : FittedTangentAt S V atTop)
    (hv : JointColumn (S.jointEnergy c.hbar 1) L (fun n => V n S.vac))
    (hExp : ForwardExpansion (S.jointEnergy c.hbar 1) L
      (fun n => ((pulseLabFrame x S (L n) 0).trans
        ((f.particle.trans (exitRun w d (L n) (b n))).trans f.particle.symm)).trans
        (pulseLabFrame x S (L n) (L n • toAmp c (y n))).symm) V)
    (hRaw : ∀ m : ℕ, ∃ k : ℕ, ∀ᶠ n in atTop,
      BroadTimeGraph f S (L n) (b n) (y n) (grad n) (F (L n) (y n)) m k) :
    FittedMomentPrices w f S d L b y grad F := by
  let U (n : ℕ) := ((pulseLabFrame x S (L n) 0).trans
    ((f.particle.trans (exitRun w d (L n) (b n))).trans f.particle.symm)).trans
    (pulseLabFrame x S (L n) (L n • toAmp c (y n))).symm
  let J (n : ℕ) := fittedFrame f S (L n) (b n) (y n)
  have hL := hsmall.1
  have hVac := JointColumn.vacuum S c.hbar hL
  have hApprox (k : ℕ) : ∃ u : ℕ → x.H.E, JointColumn (S.jointEnergy c.hbar 1) L u ∧
      ∀ᶠ n in atTop, ‖u n - U n S.vac‖ ≤ L n ^ (-((k : ℝ) + 1)) := by
    obtain ⟨q, hq, hE⟩ := hExp _ hVac ((k : ℝ) + 1) (by positivity)
    refine ⟨fun n => V n S.vac - (L n : ℂ)⁻¹ • q n, hv.sub (inverse_scale_column hL hq), ?_⟩
    exact hE.mono fun n hn => by simpa only [norm_sub_rev, U] using hn
  obtain ⟨u, hUnit, hClose, hGraph⟩ := broadExit_column S hL U hApprox
  let v (n : ℕ) := J n (u n)
  have ho : x.o = S.vac := by rw [show x.o = x.F.o from x.Q.vacuum, hF]; rfl
  have hZero : Graph x.F.energy.operator S.vac 0 := by
    rw [← ho, show x.o = x.F.o from x.Q.vacuum]
    exact vacuum_energy x.F
  have hLaw : ∀ᵐ s ∂x.F.energy.law S.vac, s = 0 := by
    exact (eigenLaw x.F.energy 0 S.vac).mp (by simpa only [zero_smul] using hZero)
  have hEq : ∀ᶠ n in atTop, J n (U n S.vac) = exitRun w d (L n) (b n) x.o := by
    have hB : ∀ᶠ n in atTop, b n ≠ 0 := hsmall.2.eventually self_mem_nhdsWithin
    filter_upwards [fittedFrame_broad_eq w f S hF ha hParticle hL hB (d := d) (y := y),
      hL.eventually_ge_atTop 1] with n hE hn
    have hCap := Real.one_le_rpow hn (by norm_num : 0 ≤ (41/100 : ℝ))
    have hBand : rareReturnOutgoingBand x.F.energy S.vac 1 (L n ^ (41/100 : ℝ)) := by
      filter_upwards [hLaw] with s he
      rw [he, add_zero, mul_one]
      exact ⟨le_rfl, by norm_num, hCap⟩
    have h := hE 0 (by simpa only [pow_zero] using hCap) S.vac
      (by simpa only [pow_zero] using hBand)
    have hScale : x.F.scaling (L n) S.vac = x.o := by
      rw [ho, hF]
      exact S.scaling_vac (zero_lt_one.trans_le hn)
    rw [hScale] at h
    have hj := congrArg (J n) h
    exact (by simpa only [J, U, LinearIsometryEquiv.apply_symm_apply] using hj.symm)
  have hTopV := jointColumn_energy (fun n => V n S.vac) S hL hv
  have hNear : ∀ᶠ n in atTop, ‖U n S.vac - V n S.vac‖ ≤ 2 * L n ^ (-(1/2 : ℝ)) := by
    obtain ⟨q, hq, hE⟩ := hExp _ hVac 1 zero_lt_one
    filter_upwards [hE, jointColumn_energy q S hL hq 0 (1/2) (by norm_num),
      hL.eventually_ge_atTop 1] with n hN hG hn
    obtain ⟨z, hz, hzN⟩ := hG
    rw [Nat.cast_zero, powerZero] at hz
    rw [← hz] at hzN
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V n S.vac - (L n : ℂ)⁻¹ • q n) _).trans ?_
    rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hn)]
    calc
      _ ≤ L n ^ (-1 : ℝ) + (L n)⁻¹ * L n ^ (1/2 : ℝ) :=
        add_le_add hN (mul_le_mul_of_nonneg_left hzN (by positivity [zero_le_one.trans hn]))
      _ ≤ 2 * L n ^ (-(1/2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add (zero_lt_one.trans_le hn)]
        norm_num
        linarith only [Real.rpow_le_rpow_of_exponent_le hn (show (-1 : ℝ) ≤ -(1/2) by norm_num)]
  apply fittedMomentPrices_of_broad w f S hF hsmall hb hr hs hEnd v (fun _ => 1) V
    (fun _ => norm_one) (hUnit.mono fun n hn => by simpa only [v, LinearIsometryEquiv.norm_map] using hn)
    ?_ hV ?_ ?_ hRaw
  · intro p hp
    refine ⟨2, by norm_num, ?_⟩
    filter_upwards [hClose p hp, hEq, hL.eventually_ge_atTop 1] with n hn he hScale
    rw [one_smul, ← he, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hScale) _), show v n = J n (u n) from rfl,
      ← map_sub, LinearIsometryEquiv.norm_map]
    exact hn
  · intro m ξ hξ
    filter_upwards [hGraph m ξ hξ, hTopV m ξ hξ] with n hu hv
    refine ⟨?_, hv⟩
    change (S.fock c.hbar).energy.graphBound m ((J n).symm (J n (u n))) (L n ^ ξ)
    rwa [LinearIsometryEquiv.symm_apply_apply]
  · have hFour := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hL).eventually_ge_atTop 4
    filter_upwards [hClose (1/2) (by norm_num), hNear, hFour, hL.eventually_ge_atTop 1]
      with n hc hn hf hScale
    change ‖(J n).symm (J n (u n)) - V n S.vac‖ ≤ _
    rw [LinearIsometryEquiv.symm_apply_apply]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U n S.vac) _).trans
      ((add_le_add hc hn).trans ?_)
    calc
      _ = 4 * L n ^ (-(1/2 : ℝ)) := by ring
      _ ≤ L n ^ (1/4 : ℝ) * L n ^ (-(1/2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hf (by positivity [zero_le_one.trans hScale])
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hScale)]; norm_num

end QG.Scalar.Dynamics.Radiation
