import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStoneRegistered
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListExit
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulse
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryPower

/-! Polynomial free-energy prices for the full physical exit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open QG.Canonical (graphControl_trans)
open private closingList_stoneWait_carry
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStoneRegistered
open private closingList_exit_cons physicalKickAmplitude physicalKickAmplitude_valid
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListExit
open private retained_shift_from_power from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryPower
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

/-- Each fixed exit order costs a fixed input order and a power of the scale. -/
theorem closingList_exit_polynomial (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (hf : Assigned x f) (hFactors : Canonical.FactorBounds f)
    {d : History} (hd : closing c d) {L b : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hb : ∀ᶠ n in atTop, |b n| ≤ 1) :
    ∀ p ≥ (0:ℝ), ∃ k ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      ∀ v z : x.H.E, Graph (x.F.energy.power k) v z →
        x.F.energy.graphBound p (exitRun w d (L n) (b n) v) (C * (L n)^D * ‖z‖) := by
  have hE := (freeOrbit x.F c.quantum).positive
  have hScale : ∀ᶠ n in atTop, 1 ≤ L n := hL.eventually_ge_atTop _
  have hKick (a : Label) (ha : Annular (amplitude c.hbar a)) (q : ℝ) (hq : 0 ≤ q) :
      ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E, Graph (x.F.energy.power q) v z →
        x.F.energy.graphBound q
          (x.J.symm (w.W (physicalKickAmplitude c (L n) (b n) a) (x.J v)))
          (C * (L n)^(q+1) * ‖z‖) := by
    obtain ⟨K, hK, hImpulse⟩ := shifted_impulse A S ha hq (ζ := 1) (K := 1) (M := 1)
      one_pos zero_le_one zero_le_one
    let Cq : ℝ := 2^q * (1 + 2^q)
    refine ⟨K * Cq, by positivity, ?_⟩
    filter_upwards [hScale, hb] with n hLn hb1
    intro v z hz
    have hLp := zero_lt_one.trans_le hLn
    let s := L n * (b n)^2
    have hs : 0 ≤ s := mul_nonneg hLp.le (sq_nonneg _)
    have hsL : s ≤ L n :=
      mul_le_of_le_one_right hLp.le (by nlinarith [sq_abs (b n), abs_nonneg (b n)])
    obtain ⟨v₀, hv₀, hv₀N⟩ := powerMono hE hq hz
    have hvN : ‖v‖ ≤ ‖z‖ := by rwa [← (powerZero x.F.energy _ _).mp hv₀] at hv₀N
    obtain ⟨z', hz', hz'N⟩ := retained_shift_from_power hE hs hq hz
    have hInput : ‖z'‖ ≤ Cq * (L n)^q * ‖z‖ := by
      have hPower : (1+s)^q ≤ 2^q * (L n)^q := by
        rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hLp.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hq
      calc
        _ ≤ 2^q * (‖z‖ + (1+s)^q * ‖v‖) := hz'N
        _ ≤ 2^q * ((L n)^q * ‖z‖ + (2^q * (L n)^q) * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow hLn hq))
              (mul_le_mul hPower hvN (norm_nonneg _) (by positivity))) (by positivity)
        _ = _ := by dsimp [Cq]; ring
    have hShift := (impulseShiftedEnergy_graph x.F.energy s q v z').mp hz'
    rw [hF] at hShift
    obtain ⟨y', hy', hy'N⟩ := hImpulse hLn hb1 (by rw [one_mul]) B hShift
    let g := dilate (L n) ((L n * b n) • amplitude c.hbar a)
    have hyShift : Graph ((impulseShiftedEnergy x.F.energy s).power q) (A.W S B g v) y' := by
      apply (impulseShiftedEnergy_graph x.F.energy s q _ _).mpr
      rw [hF]
      exact hy'
    obtain ⟨y, hy, hyN⟩ := impulse_power_from_shift hE hs hq le_rfl hyShift
    have hAmp : physicalKickAmplitude c (L n) (b n) a = g := by
      funext k i
      simp only [g, physicalKickAmplitude, amplitude_smul_label, dilate, Pi.smul_apply, Complex.real_smul]
      push_cast
      ring
    rw [field_action x A S B hx w (physicalKickAmplitude_valid hLp (b n) a), x.J.symm_apply_apply, hAmp]
    refine ⟨y, hy, ?_⟩
    simp only [sub_self, neg_zero, Real.rpow_zero, one_mul] at hyN
    rw [Real.rpow_one] at hy'N
    refine (hyN.trans (hy'N.trans (mul_le_mul_of_nonneg_left hInput (by positivity)))).trans_eq ?_
    rw [Real.rpow_add hLp, Real.rpow_one]
    ring
  have hCut (history : History) (hAnn : ∀ a ∈ history, Annular (amplitude c.hbar a.1))
      (p : ℝ) (hp : 0 ≤ p) :
      ∃ k ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
        ∀ v z : x.H.E, Graph (x.F.energy.power k) v z →
          x.F.energy.graphBound p (x.J.symm (exitRun w history (L n) (b n) (x.J v)))
            (C * (L n)^D * ‖z‖) := by
    induction history generalizing p with
    | nil =>
      refine ⟨p, hp, 0, le_rfl, 1, zero_le_one, Eventually.of_forall fun n v z hz => ⟨z, ?_, ?_⟩⟩
      · simpa only [closingList_exit_nil, LinearIsometryEquiv.symm_apply_apply] using hz
      · simp only [Real.rpow_zero, one_mul, le_refl]
    | cons entry tail ih =>
      obtain ⟨a, T⟩ := entry
      have ha := hAnn (a, T) List.mem_cons_self
      obtain ⟨q, hq, D, hD, C, hC, hTail⟩ := ih
        (fun e he => hAnn e (List.mem_cons_of_mem _ he)) p hp
      obtain ⟨k, hk, W, hW, hWait⟩ := closingList_stoneWait_carry hf hq
      obtain ⟨K, hK, hImpulse⟩ := hKick a ha k hk
      refine ⟨k, hk, D + k + 1, by positivity, C * W * K, by positivity, ?_⟩
      filter_upwards [hTail, hImpulse, hL.eventually_ge_atTop (1:ℝ)] with n hTail hImpulse hLn
      intro v z hz
      let u := w.W (physicalKickAmplitude c (L n) (b n) a) (x.J v)
      obtain ⟨g, hg, hgN⟩ := hImpulse v z hz
      obtain ⟨j, hj, hjN⟩ := hWait (L n * T) hg
      obtain ⟨y, hy, hyN⟩ := hTail (x.J.symm (x.wait (L n * T) u)) j hj
      refine ⟨y, ?_, ?_⟩
      · rw [closingList_exit_cons]
        simpa only [LinearIsometryEquiv.apply_symm_apply, u] using hy
      · have bound := hyN.trans (mul_le_mul_of_nonneg_left
          (hjN.trans (mul_le_mul_of_nonneg_left hgN hW)) (by positivity))
        refine bound.trans_eq ?_
        have hPow : (L n)^D * (L n)^(k+1) = (L n)^(D+k+1) := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hLn), show D + (k + 1) = D + k + 1 by ring]
        calc
          _ = (C * W * K) * ((L n)^D * (L n)^(k+1)) * ‖z‖ := by ring
          _ = _ := by rw [hPow]
  have hMap : GraphControl x.F.energy x.energyMap := by
    rw [hf.1]
    exact graphControl_trans (hFactors f.particle (by simp)).2 (hFactors f.radial (by simp)).1
  have hMapInv : GraphControl x.F.energy x.energyMap.symm := by
    rw [hf.1, LinearIsometryEquiv.symm_trans]
    exact graphControl_trans (hFactors f.radial (by simp)).2 (hFactors f.particle (by simp)).1
  have hJ : GraphControl x.F.energy x.J := by
    have hCancel : (x.J.trans x.energyMap).trans x.energyMap.symm = x.J := by
      ext u
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [← hCancel]
    exact graphControl_trans hf.2.2.2.1 hMapInv
  have hJInv : GraphControl x.F.energy x.J.symm := by
    have hComp := graphControl_trans hMap hf.2.2.2.2
    have hCancel : x.energyMap.trans (x.J.trans x.energyMap).symm = x.J.symm := by
      ext u
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
        LinearIsometryEquiv.symm_apply_apply]
    rwa [hCancel] at hComp
  intro p hp
  obtain ⟨q, C, hq, hC, hOut⟩ := hJ p hp
  obtain ⟨j, hj, D, hD, W, hW, hWord⟩ := hCut d hd.1 q hq
  obtain ⟨k, K, hk, hK, hIn⟩ := hJInv j hj
  refine ⟨k, hk, D, hD, C * W * K, by positivity, ?_⟩
  filter_upwards [hWord, hL.eventually_ge_atTop (1:ℝ)] with n hWord hLn
  intro v z hz
  obtain ⟨g, hg, hgN⟩ := closing_apply_graphControl hIn hz
  obtain ⟨y, hy, hyN⟩ := hWord (x.J.symm v) g hg
  obtain ⟨u, hu, huN⟩ := closing_apply_graphControl hOut hy
  simp only [LinearIsometryEquiv.apply_symm_apply] at hu
  refine ⟨u, hu, ?_⟩
  exact (huN.trans (mul_le_mul_of_nonneg_left
    (hyN.trans (mul_le_mul_of_nonneg_left hgN
      (mul_nonneg hW (Real.rpow_nonneg (zero_le_one.trans hLn) _)))) hC.le)).trans_eq (by ring)

/-- On the vacuum, the free polynomial price transfers to the actual energy. -/
theorem closingList_vacuum_price (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (hf : Assigned x f) (hFactors : Canonical.FactorBounds f)
    {d : History} (hd : closing c d) {L b : ℕ → ℝ} (hs : SmallSignal L b) :
    ∀ m > (0:ℝ), ∃ K ≥ (0:ℝ), ∃ q ≥ (0:ℝ), ∀ᶠ n in atTop,
      x.D.energy.graphBound m (exitRun w d (L n) (b n) x.o) (K * (L n)^q) := by
  intro m hm
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (tendsto_nhds_of_tendsto_nhdsWithin hs.2).abs
  have hb : ∀ᶠ n in atTop, |b n| ≤ 1 := hAbs.eventually (ge_mem_nhds zero_lt_one)
  have hEnergy : GraphControl x.F.energy x.energyMap := by
    rw [hf.1]
    exact graphControl_trans (hFactors f.particle (by simp)).2 (hFactors f.radial (by simp)).1
  obtain ⟨p, C, hp, hC, hMap⟩ := hEnergy m hm.le
  obtain ⟨k, _, q, hq, K, hK, hExit⟩ :=
    closingList_exit_polynomial w A S B hx hF hf hFactors hd hs.1 hb p hp
  refine ⟨C * K, by positivity, q, hq, ?_⟩
  filter_upwards [hExit] with n hExit
  obtain ⟨z, hz, hzN⟩ := hExit x.o x.o (vacuum_power x k)
  obtain ⟨u, hu, huN⟩ := (transportBound (sharpReturn_energy_transport x) m _ _).mpr
    (closing_apply_graphControl hMap hz)
  rw [vacuum_norm x, mul_one] at hzN
  exact ⟨u, hu, (huN.trans (mul_le_mul_of_nonneg_left hzN hC.le)).trans_eq (by ring)⟩

end QG.Scalar.Dynamics.Radiation
