import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbeActive
import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedCaps
import QG.Scalar.Dynamics.Einstein.MarkedWords.StoneChain
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickTransfer
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseOutside

/-! Ordinary high-momentum probe displacement at the joint caps. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private leakage_project from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakage
open private halfOrder from QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
open private fixedSubspace mem_fixedSubspace from QG.Scalar.Scattering.Delay.DelayOrthogonalPieces

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A probe displacement supported above the clipped-square threshold
has a rapidly accurate approximation at twice the incident energy cap,
with the original square cap and norm retained. -/
theorem probeLinear_caps {c : Constants} (z : Label) {K N : ℝ} (hK : 1 ≤ K) (_hN : 0 ≤ N) :
    ∀ᶠ d : ℝ in atTop, ∀ a : ProbePoint,
      let f := {k : Space3 | 2 < ‖k‖ ∧ ‖k‖ ≤ d^(2/25:ℝ)}.indicator (probeLeg c z a)
      ∀ (S : ℝ) v, ShiftCap c (K*d) v → SquareCap c S v →
        ∃ y, ShiftCap c (2*K*d) y ∧ SquareCap c S y ∧ ‖y‖ ≤ ‖v‖ ∧
          ‖completedSectors.displacement f v-y‖ ≤ d^(-N)*‖v‖ := by
  let F := completedSectors
  let E := (F.fock c.hbar).energy
  let M := normAmp (weightAmp (labelWeight 0) (amplitude c.hbar z))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hK₀ := zero_lt_one.trans_le hK
  obtain ⟨C, hC, hLift⟩ := response_ordinary_half_energy_lift (c := c) F 0
  let B₀ := C*M*(1+2*K)^(1/2:ℝ)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  let p : ℝ := 3/4
  have hp : 0 < p := by norm_num [p]
  have hDecay := (tendsto_rpow_atTop hp).eventually
    (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-(N+1)/p)).eventuallyLE
  filter_upwards [eventually_ge_atTop (2 : ℝ), hDecay,
    shell_impulse_eventual_rpow_le (A := 8*B₀) (B := 1) (p := 1/2) (q := p)
      (by norm_num [p]) zero_lt_one,
    shell_impulse_eventual_rpow_le (A := 2*c.hbar) (B := K) (p := p+2/25) (q := 1)
      (by norm_num [p]) hK₀] with d hd hDecay hSize hWidth
  intro a f S v hv hvSq
  have hd₁ : 1 ≤ d := (show (1:ℝ) ≤ 2 by norm_num).trans hd
  have hd₀ := zero_lt_one.trans_le hd₁
  let H : Set Space3 := {k | 2 < ‖k‖ ∧ ‖k‖ ≤ d^(2/25:ℝ)}
  have hH : MeasurableSet H :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hf : Amplitude f := amplitude_indicator (probeLeg_valid (c := c) z a) hH
  obtain ⟨hf₀, hfNorm⟩ := probePiece_weight (c := c) z 0 a hH
  obtain ⟨hf₁, _⟩ := probePiece_weight (c := c) z 1 a hH
  obtain ⟨Y,hY⟩ := ordinaryStone_exists F hf
  let b := c.hbar*d^(2/25:ℝ)
  have hb : 0 ≤ b := by dsimp only [b]; positivity [c.quantum]
  have hBand : ∀ᵐ k ∂volume, f k ≠ 0 → c.hbar*‖k‖ ≤ b := by
    apply Filter.Eventually.of_forall
    intro k hk
    have hkH : k ∈ H := by
      by_contra ho
      exact hk (indicator_of_notMem ho (probeLeg c z a))
    exact mul_le_mul_of_nonneg_left hkH.2 c.quantum.le
  let n : ℕ := ⌈d^p⌉₊
  have hn₀ : d^p ≤ (n:ℝ) := Nat.le_ceil _
  have hn : 0 < n := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hd₀ p).trans_le hn₀)
  have hn₂ : (n:ℝ) ≤ 2*d^p := by
    have hc := (Nat.ceil_lt_add_one (Real.rpow_nonneg hd₀.le p)).le
    have hOne := Real.one_le_rpow hd₁ hp.le
    dsimp only [n]
    linarith only [hc,hOne]
  have hTotal : K*d+(n:ℝ)*b ≤ 2*K*d := by
    rw [Real.rpow_one] at hWidth
    have hSpend := mul_le_mul_of_nonneg_right hn₂ hb
    have hEq : (2*d^p)*b = (2*c.hbar)*d^(p+2/25) := by
      rw [Real.rpow_add hd₀]
      dsimp only [b]
      ring
    rw [hEq] at hSpend
    linarith only [hSpend,hWidth]
  let D (k : ℕ) := K*d+(k:ℝ)*b
  let P (k : ℕ) := fixedSubspace (E.P (Iic (D k)))
  have hDP : Monotone D := fun i j hij =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hb)
  have hP : Monotone P := by
    intro i j hij u hu
    rw [mem_fixedSubspace] at hu ⊢
    exact (congrArg (E.P (Iic (D j))) hu.symm).trans
      ((leakage_project E measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr (hDP hij)) u).trans hu)
  let B := B₀*d^(1/2:ℝ)
  have hB : 0 ≤ B := mul_nonneg hB₀ (Real.rpow_nonneg hd₀.le _)
  have hBn : 8 * |(1:ℝ)| * B ≤ (n:ℝ) := by
    rw [one_mul] at hSize
    rw [abs_one,mul_one,show 8*B = (8*B₀)*d^(1/2:ℝ) by dsimp only [B]; ring]
    exact hSize.trans hn₀
  have hStep : ∀ k < n, ∀ u ∈ P k, ∃ y,
      Graph Y.operator u y ∧ y ∈ P (k+1) ∧ ‖y‖ ≤ B*‖u‖ := by
    intro k hk u hu
    have hCap := (mem_fixedSubspace _ _).mp hu
    have hWide : D k ≤ 2*K*d := (hDP hk.le).trans hTotal
    have hD : 0 ≤ D k := by dsimp only [D]; positivity
    obtain ⟨y, hy, hyCap, _⟩ :=
      ordinaryStone_energy_transfer_of_weight F c.quantum hf hf₁ hY hBand hCap
    have hNext : D k+b = D (k+1) := by
      simp only [D,Nat.cast_add,Nat.cast_one]
      ring
    have hHalfCap := reached_wait_capped_power E (F.energyScale c.quantum).nonnegative hD
      (show (0:ℝ) ≤ halfOrder by norm_num [halfOrder]) hCap
    obtain ⟨w, hw, hwNorm⟩ := hHalfCap
    obtain ⟨y', hy', t, ht, htNorm⟩ :=
      hLift 0 le_rfl (by norm_num) hf hf₀ hY (by simpa only [zero_add] using hw)
    rw [← (powerZero E y' t).mp ht, graphUnique hy' hy] at htNorm
    refine ⟨y,hy,(mem_fixedSubspace _ _).mpr (hNext ▸ hyCap),?_⟩
    have hHalf : (1+D k)^halfOrder ≤ (1+2*K)^(1/2:ℝ)*d^(1/2:ℝ) := by
      rw [← Real.mul_rpow (by positivity : 0 ≤ 1+2*K) hd₀.le]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith only [hWide,hd₁])
        (by norm_num [halfOrder])
    have hWeighted : C*normAmp (weightAmp (labelWeight 0) f) ≤ C*M :=
      mul_le_mul_of_nonneg_left hfNorm hC.le
    calc
      _ ≤ (C*M)*‖w‖ := htNorm.trans (mul_le_mul_of_nonneg_right hWeighted (norm_nonneg _))
      _ ≤ (C*M)*((1+D k)^halfOrder*‖u‖) :=
        mul_le_mul_of_nonneg_left hwNorm (mul_nonneg hC.le hM)
      _ ≤ (C*M)*(((1+2*K)^(1/2:ℝ)*d^(1/2:ℝ))*‖u‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHalf (norm_nonneg _))
          (mul_nonneg hC.le hM)
      _ = B*‖u‖ := by dsimp only [B,B₀]; ring
  have hv₀ : v ∈ P 0 := by
    apply (mem_fixedSubspace _ _).mpr
    change E.P (Iic (K*d)) v = v at hv
    simpa only [D,Nat.cast_zero,zero_mul,add_zero] using hv
  obtain ⟨u, hu, huNorm, huErr⟩ := stone_chain_cap hY P hP hn hB hBn hStep hv₀
  rw [one_smul] at huErr
  let Q := clippedSquareSpectrum F c.hbar
  let T := Q.P (Iic S)
  have hOff : ∀ᵐ k ∂volume, clippedSquareLeg c.hbar k ≠ 0 → f k = 0 := by
    apply Filter.Eventually.of_forall
    intro k hk
    have hLo : ‖k‖ ≤ 2 := by
      by_contra h
      exact hk (ite_eq_right h)
    exact indicator_of_notMem (fun hh : k ∈ H => (not_lt_of_ge hLo) hh.1) (probeLeg c z a)
  have hFix : T (F.displacement f v) = F.displacement f v := by
    have h := impulse_bounded_of_law Q (F.displacement f)
      (sharpAdditiveObservable_displacement_law F (clippedSquareLeg_measurable c.hbar) hf hOff)
      (indBB (measurableSet_Iic (a := S))) v
    rw [boundedInd Q measurableSet_Iic] at h
    exact h.trans (congrArg (F.displacement f) hvSq)
  have hComm : Commute T (E.P (Iic (D n))) :=
    shell_commute completedSectors (clippedSquare c.hbar) (ShellObservable.charge c.hbar)
      measurableSet_Iic (measurableSet_Iic.preimage measurable_fst)
  have huCap : E.P (Iic (D n)) u = u := (mem_fixedSubspace _ _).mp hu
  have hYCap : ShiftCap c (D n) (T u) :=
    (DFunLike.congr_fun hComm.eq u).symm.trans (congrArg T huCap)
  have hYSq : SquareCap c S (T u) :=
    leakage_project Q measurableSet_Iic measurableSet_Iic Subset.rfl u
  have hTNorm (x : completedHilbert.E) : ‖T x‖ ≤ ‖x‖ :=
    (fromSpectral Q).contract measurableSet_Iic x
  have hRapid : Real.exp (-(n:ℝ)) ≤ d^(-(N+1)) := by
    have h : ‖Real.exp (-1*d^p)‖ ≤ ‖(d^p)^(-(N+1)/p)‖ := hDecay
    rw [neg_one_mul,Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hd₀.le p) _),
      ← Real.rpow_mul hd₀.le,show p*(-(N+1)/p) = -(N+1) by field_simp] at h
    exact (Real.exp_le_exp.mpr (neg_le_neg hn₀)).trans h
  refine ⟨T u,hYCap.mono hTotal,hYSq,(hTNorm _).trans huNorm,?_⟩
  rw [← hFix,← map_sub]
  exact (hTNorm _).trans (huErr.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hRapid (by norm_num)).trans (shift_absorb_dyad hd₁ hd))
    (norm_nonneg v)))

end QG.Scalar.Dynamics.Radiation
