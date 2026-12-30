import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeChain
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeActive
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeIterate
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseOutside

/-! The filling band carries order-d energy. Each active leg costs
O(d^(-β)) with β positive, so order-d Taylor chains also retain the
lower edge of that energy window. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants}

open private shell_event_fixed_iff from QG.Scalar.Dynamics.Einstein.MarkedWords.CutStoneLocal
open private probeIterate_rapid from QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeIterate
open private mass_mul_length from QG.Scalar.BlackHoles.Records.Outgoing.HousingSoftSector

private theorem probe_window_iff (c : Constants) (lo hi : ℝ) (v : completedHilbert.E) :
    let O := sharpAdditiveObservable (fun k => -(c.hbar * ‖k‖))
      (measurable_const.mul measurable_norm).neg
    (base c).F.energy.P (Icc lo hi) v = v ↔
      ShiftCap c hi v ∧ (O.spectral completedSectors).P (Iic (-lo)) v = v := by
  intro O
  let P := sharpAdditiveObservable (fun k => c.hbar * ‖k‖)
    (measurable_const.mul measurable_norm)
  have hEq (n : ℕ) (k : Shell n) : O.value n k = -P.value n k := by
    change (∑ i, -(c.hbar*‖k i‖)) = -(∑ i, c.hbar*‖k i‖)
    rw [Finset.sum_neg_distrib]
  change (base c).F.energy.P (Icc lo hi) v = v ↔
    (base c).F.energy.P (Iic hi) v = v ∧ (O.spectral completedSectors).P (Iic (-lo)) v = v
  rw [← probeEnergy_additive c measurableSet_Icc,← probeEnergy_additive c measurableSet_Iic]
  change (P.spectral completedSectors).P (Icc lo hi) v = v ↔
    (P.spectral completedSectors).P (Iic hi) v = v ∧ (O.spectral completedSectors).P (Iic (-lo)) v = v
  rw [shell_event_fixed_iff P measurableSet_Icc,shell_event_fixed_iff P measurableSet_Iic,
    shell_event_fixed_iff O measurableSet_Iic]
  constructor
  · intro h
    refine ⟨fun n => (h n).mono fun k hk hn => (hk hn).2,fun n => ?_⟩
    exact (h n).mono fun k hk hn => (hEq n k).trans_le (neg_le_neg (hk hn).1)
  · rintro ⟨h₁,h₂⟩ n
    filter_upwards [h₁ n,h₂ n] with k hk₁ hk₂ hn
    exact ⟨neg_le_neg_iff.mp ((hEq n k).symm.trans_le (hk₂ hn)),hk₁ hn⟩

private theorem window_budget {T C β : ℝ} (hT : 1 ≤ T) (hC : 1 ≤ C) (hβ : 0 < β)
    (c : Constants) (N : ℝ) :
    ∀ᶠ d : ℝ in atTop, ∃ n : ℕ, 0 < n ∧
      8*|(1:ℝ)| * (T*(1+c.mass*(4*C*d))) ≤ (n:ℝ) ∧
      2*Real.exp (-(n:ℝ)) ≤ d^(-N) ∧
      let w := (n:ℝ)*(3*(c.mass*(C*d^(-β))))
      c.mass*(2*C*d)+w ≤ c.mass*(4*C*d) ∧
      -(c.mass*(d/(2*C)))+w ≤ -(c.mass*(d/(4*C))) := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hT₀ := zero_lt_one.trans_le hT
  have hC₀ := zero_lt_one.trans_le hC
  let B := 1+8*T*(1+c.mass*(4*C))
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB₀ := zero_lt_one.trans_le hB
  filter_upwards [eventually_ge_atTop (1:ℝ), probeIterate_rapid 2 N,
    shell_impulse_eventual_rpow_le (p := -β) (q := 0)
      (A := (B+1)*(3*(c.mass*C))) (B := c.mass/(4*C)) (neg_lt_zero.mpr hβ) (by positivity)]
    with d hd hRapid hSmall
  rw [Real.rpow_zero,mul_one] at hSmall
  have hd₀ := zero_lt_one.trans_le hd
  let n := ⌈B*d⌉₊
  have hn : B*d ≤ (n:ℝ) := Nat.le_ceil _
  have hdN : d ≤ (n:ℝ) := (le_mul_of_one_le_left hd₀.le hB).trans hn
  have hn' : (n:ℝ) ≤ (B+1)*d :=
    (Nat.ceil_lt_add_one (mul_nonneg hB₀.le hd₀.le)).le.trans (by linarith only [hd])
  have hSpend : (n:ℝ)*(3*(c.mass*(C*d^(-β)))) ≤ c.mass*(d/(4*C)) := calc
    _ ≤ (B+1)*d*(3*(c.mass*(C*d^(-β)))) := mul_le_mul_of_nonneg_right hn' (by positivity)
    _ = ((B+1)*(3*(c.mass*C))*d^(-β))*d := by ring
    _ ≤ c.mass/(4*C)*d := mul_le_mul_of_nonneg_right hSmall hd₀.le
    _ = _ := by ring
  refine ⟨n,Nat.cast_pos.mp (hd₀.trans_le hdN),?_,?_,?_⟩
  · rw [abs_one,mul_one]
    refine le_trans ?_ hn
    dsimp only [B]
    nlinarith only [hd₀, mul_nonneg hT₀.le (sub_nonneg.mpr hd)]
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      ((Real.rpow_le_self_of_one_le hd (by norm_num : (1/2:ℝ) ≤ 1)).trans hdN)))
      (by norm_num : (0:ℝ) ≤ 2)).trans hRapid
  · intro w
    have hLo : c.mass*(d/(2*C)) = 2*(c.mass*(d/(4*C))) := by ring
    have hHi : d/(4*C) ≤ C*d :=
      (div_le_self hd₀.le (by linarith only [hC])).trans (le_mul_of_one_le_left hd₀.le hC)
    constructor
    · dsimp only [w]
      linarith only [hSpend,mul_le_mul_of_nonneg_left hHi hm.le,show 0 ≤ c.mass*(C*d) by positivity]
    · dsimp only [w]
      linarith only [hSpend,hLo]

theorem probePiece_window {c : Constants} (z : Label) {C β : ℝ}
    (hC : 1 ≤ C) (hβ : 0 < β) (N : ℝ) :
    ∀ᶠ d : ℝ in atTop, ∀ (a : ProbePoint) {H : Set Space3}, MeasurableSet H → ∀ α : ℝ,
      let f := H.indicator (probeLeg c z a)
      let E := (completedSectors.fock c.hbar).energy
      ProbeLocal c f (probeBand c C d α β) →
      ∀ v, E.P (Icc (c.mass*(d/(2*C))) (c.mass*(2*C*d))) v = v →
        ∃ y, E.P (Icc (c.mass*(d/(4*C))) (c.mass*(4*C*d))) y = y ∧
          ‖(lateShear c).W completedSectors whiteBasis f v-y‖ ≤ d^(-N)*‖v‖ := by
  obtain ⟨T,hT,chain⟩ := probePiece_chain c z
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hC₀ := zero_lt_one.trans_le hC
  filter_upwards [eventually_gt_atTop (0:ℝ),window_budget hT hC hβ c N] with d hd budget
  obtain ⟨n,hn,hSize,hError,hWidth⟩ := budget
  intro a H hH α f E hLoc v hv
  let V := probeBand c C d α β
  let b := c.mass*(C*d^(-β))
  have hb : 0 < b := by dsimp only [b]; positivity
  have hV := probeBand_measurable c C d α β
  have edge (k : Space3) (hk : k ∈ V) : c.hbar*‖k‖ ≤ b := by
    rw [← mass_mul_length c,mul_assoc]
    exact mul_le_mul_of_nonneg_left hk.2 hm.le
  have hg : Measurable (fun k : Space3 => -(c.hbar*‖k‖)) := (measurable_const.mul measurable_norm).neg
  have hEdge (k : Space3) (hk : k ∈ V) : |-(c.hbar*‖k‖)| ≤ b := by
    rw [abs_neg,abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg _))]
    exact edge k hk
  obtain ⟨h₁,h₂⟩ := (probe_window_iff c _ _ v).mp hv
  obtain ⟨y,hyD,hyN,_,err⟩ := chain a hH hV hLoc hg hb hb edge hEdge hn
    (X := c.mass*(2*C*d)) (Y := -(c.mass*(d/(2*C)))) (A := c.mass*(4*C*d)) (t := 1)
    (by positivity) (by positivity)
    (fun _ hx _ => probeActive_energy hV (hx.mono hWidth.1)) hSize v h₁ h₂
  rw [one_smul] at err
  exact ⟨y,(probe_window_iff c _ _ y).mpr
    ⟨hyD.mono hWidth.1,probeCap_mono hWidth.2 hyN⟩,err.trans (mul_le_mul_of_nonneg_right
      hError (norm_nonneg v))⟩

end QG.Scalar.Dynamics.Radiation
