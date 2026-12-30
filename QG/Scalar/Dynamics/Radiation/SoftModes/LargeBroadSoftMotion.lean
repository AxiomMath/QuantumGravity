import QG.Scalar.Dynamics.Radiation.Trials.BroadHistory
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadVacuumCountEnergy
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuumCount
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadNumberWait

/-! The signed radial wait in the growing ball and on the corrected joint columns. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral QG.Scalar.Dynamics.Einstein
open private movingPower_reached_flight from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerFlight
open private graphBound_to_norm_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem broadMotion_linear_correction {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {v : ℕ → H.E} (hv : JointColumn E L v)
    (hNorm : ∀ᶠ n in atTop, ‖v n‖ ≤ L n^(-(3/2:ℝ))) :
    JointColumn E L (fun n => (L n : ℂ) • v n) := by
  intro m ξ hξ
  obtain ⟨C,_,hHigh⟩ := hv (4*m) (1/4) (by norm_num)
  have hC := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hL).eventually_ge_atTop C
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [hHigh,hNorm,hC,hL.eventually_ge_atTop 1] with n hHigh hNorm hC hn
  have hl := zero_lt_one.trans_le hn
  obtain ⟨z,hz,hzN⟩ := hHigh
  have hTop : ‖z‖ ≤ (L n)^(1/2:ℝ) := by
    have hC' : C ≤ (L n)^(1/4:ℝ) := hC
    exact hzN.trans ((mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hl.le _)).trans_eq (by
      rw [← Real.rpow_add hl]; norm_num))
  have h0 := (powerZero E (v n) (v n)).mpr rfl
  obtain ⟨y,hy,hyN⟩ := powerMidpoint hE (Nat.cast_nonneg (4*m)) h0 hz
  rw [show (0+((4*m:ℕ):ℝ))/2 = (2*m:ℕ) by push_cast; ring] at hy
  have hyN' : ‖y‖ ≤ (L n)^(-(1/2:ℝ)) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg hl.le _)).mp
    refine hyN.trans ((mul_le_mul hNorm hTop (norm_nonneg _) (Real.rpow_nonneg hl.le _)).trans_eq ?_)
    rw [← Real.rpow_add hl, ← Real.rpow_mul_natCast hl.le]
    norm_num
  obtain ⟨u,hu,huN⟩ := powerMidpoint hE (Nat.cast_nonneg (2*m)) h0 hy
  rw [show (0+((2*m:ℕ):ℝ))/2 = m by push_cast; ring] at hu
  have huN' : ‖u‖ ≤ (L n)⁻¹ := by
    apply (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr hl.le)).mp
    refine huN.trans ((mul_le_mul hNorm hyN' (norm_nonneg _) (Real.rpow_nonneg hl.le _)).trans_eq ?_)
    rw [← Real.rpow_add hl, ← Real.rpow_neg_one, ← Real.rpow_mul_natCast hl.le]
    norm_num
  refine ⟨((L n):ℂ) • u,graphMem.mpr ((E.power m).graph.smul_mem _ (graphMem.mp hu)),?_⟩
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hl.le,one_mul]
  exact (mul_le_mul_of_nonneg_left huN' hl.le).trans
    ((mul_inv_cancel₀ hl.ne').le.trans (Real.one_le_rpow hn hξ.le))

set_option maxHeartbeats 2000000 in
/-- The installed wait admits the same leading signed flight on both the
broad band and all corrected joint columns. -/
theorem softBroadMotion (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n)
    (hOrder : QG.Scalar.Integration.JointOrders x.F f.radial) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ i, 0 ≤ M i) →
      ∀ {L : ℕ → ℝ}, Tendsto L atTop atTop → ∀ T : ℝ, ∀ {a g : ℕ → Amp},
      (∀ᶠ n in atTop, ∃ y, SmoothEnergy y ∧ (∀ i, xNorm i y ≤ M i) ∧ Amplitude (toAmp c y) ∧
        xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (L n^5) : ℝ)) ≤ ε ∧
        a n = L n • toAmp c y) →
      (∀ᶠ n in atTop, g n = freeFlight T (a n)) → BroadCentre c L a →
      (∀ᶠ n in atTop, normAmp (a n) ≤ (L n)^2) →
      BroadMotion x S L a g (fun n => pulseRadialWait f (L n*T)) := by
  have hFirst : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1 := by
    simpa only [Nat.cast_one] using (hOrders 1).1
  obtain ⟨εBand,hεBand,hBand⟩ := softBroadWait R₀ S hF hControl hLower hUpper
    hd₀ hRadial hRadialInv hOrders
  obtain ⟨εLarge,hεLarge,hLarge⟩ := broadWait_large_count R₀ S hF
    (hLower (1/2) (by norm_num) (by norm_num)) hUpper
  obtain ⟨εNorm,hεNorm,hNorm⟩ := movingPower_reached_flight R₀ S hF hControl hLower hUpper hFirst
  refine ⟨min εBand (min εLarge εNorm),lt_min hεBand (lt_min hεLarge hεNorm),?_⟩
  intro M hM L hL T a g hPos hg hCentre hPoly
  let U (n : ℕ) := ((pulseLabFrame x S (L n) (a n)).trans (pulseRadialWait f (L n*T))).trans
    (pulseLabFrame x S (L n) (g n)).symm
  let V (_ : ℕ) := translations x.F.charge c.hbar (-T,0)
  let E := S.jointEnergy c.hbar 1
  have ha : ∀ᶠ n in atTop, Amplitude (a n) := hPos.mono fun _ ⟨y,_,_,h,_,hy⟩ => hy ▸ line_valid h _
  obtain ⟨hTrans,hComparison⟩ := hBand M hM hL T
    (hPos.mono fun _ ⟨y,hy,hY,hA,hStage,hEq⟩ =>
      ⟨y,hy,hY,hA,hStage.trans (min_le_left _ _),hEq⟩) hg
  have hRapid := hLarge M hM hL T
    (hPos.mono fun _ ⟨y,hy,hY,hA,hStage,hEq⟩ =>
      ⟨y,hy,hY,hA,hStage.trans ((min_le_right _ _).trans (min_le_left _ _)),hEq⟩) hg
  have hU := broadWait_joint_of_large (f := f) S hF hL hOrder T ha hg hPoly
    (fun v hv m ξ hξ => ⟨m,broadWait_laboratory_energy S hF hL hCentre v hv m (ξ := ξ) hξ⟩)
    hTrans hRapid
  obtain ⟨hV,hVinv⟩ := broadWait_joint S hF L T
  obtain ⟨k,_,hNorm⟩ := hNorm M hM (ξ := 1/8) (by norm_num)
  have hSmall (v : ℕ → x.H.E) (hv : JointColumn E L v) :
      ∀ᶠ n in atTop, ‖V n (v n) - U n (v n)‖ ≤ L n^(-(3/2:ℝ)) := by
    have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
    have hGraph (j : ℕ) := jointColumn_energy v S hL hv j (1/8) (by norm_num)
    have hT := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hL).eventually_ge_atTop
      (|T|/c.hbar)
    filter_upwards [hL.eventually hNorm,hPos,hg,hL.eventually_ge_atTop 1,hGraph 0,hGraph k,hT]
      with n hNorm ⟨y,hy,hY,hA,hStage,hLabel⟩ hg hn hZero hK hT
    have hl := zero_lt_one.trans_le hn
    have hTop : x.F.energy.graphBound k (v n) (L n^(1/8:ℝ)*(1:ℝ)^k) := by
      simpa only [one_pow,mul_one,hF] using hK
    have h0 : ‖v n‖ ≤ L n^(1/8:ℝ) := graphBound_to_norm_rare (x := x)
      (by simpa only [hF,Nat.cast_zero] using hZero)
    have hClock : U n (v n) = softMovingClock f S (L n) T (L n • toAmp c y) (v n) := by
      simp only [U,LinearIsometryEquiv.trans_apply,pulseLabFrame,LinearIsometryEquiv.symm_trans,
        hScale,hg,hLabel,pulseRadialWait_apply,softMovingClock]
    rw [norm_sub_rev,hClock,show V n (v n) = x.F.free T (v n) by dsimp only [V]; rw [translations_time]]
    refine (hNorm hy hY hA (hStage.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (R := 1) le_rfl (Real.one_le_rpow hn (by norm_num)) h0 hTop T).trans ?_
    rw [one_pow,mul_one]
    calc
      _ ≤ (L n)^(1/4:ℝ) * L n^(-2+1/8:ℝ) * L n^(1/8:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg hl.le _))
          (Real.rpow_nonneg hl.le _)
      _ = _ := by rw [← Real.rpow_add hl,← Real.rpow_add hl]; norm_num
  refine ⟨⟨V,hComparison⟩,⟨V,fittedTangentAt_free S hF T atTop,hV,hVinv,?_⟩⟩
  intro v hv p _
  let q (n : ℕ) := V n (v n) - U n (v n)
  have hq : JointColumn E L q := (hV v hv).sub (hU v hv)
  refine ⟨fun n => (L n:ℂ) • q n,
    broadMotion_linear_correction E (S.joint_nonnegative c.quantum zero_le_one) hL hq (hSmall v hv),?_⟩
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  have hn₀ : (L n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hn).ne'
  change ‖U n (v n) - (V n (v n) - (L n:ℂ)⁻¹ • ((L n:ℂ) • q n))‖ ≤ _
  rw [smul_smul,inv_mul_cancel₀ hn₀,one_smul]
  have hDiff : V n (v n) - q n = U n (v n) := by dsimp only [q]; abel
  rw [hDiff,sub_self,norm_zero]
  exact Real.rpow_nonneg (zero_le_one.trans hn) _

end QG.Scalar.Dynamics.Radiation
