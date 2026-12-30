import QG.Scalar.Fields.Newton.Activation.HighJet
import QG.Scalar.Fields.Newton.Spin.HighRawApprox
import QG.Scalar.Fields.Newton.Spin.HighRawRegular

/-! Both precisions on the physical Taylor and Gram rows. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

variable {I : Set ℝ} {L R D : ℕ → ℝ}

variable {a : ℝ} {r : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T : ℕ → Op completedHilbert} {B : ℕ → ℕ → ℝ} {t : ℕ → Amp → ℝ}

private theorem raw_tail_eq {H : Hilbert} {G : Spectrum H}
    (A : ℕ → Module.End ℂ (movingEnergyCore G)) {b : ℝ} (h : A 0 = (b:ℂ) • 1)
    (ε : ℂ) (k : ℕ) (hk : 3 ≤ k) :
    (∑ q ∈ Finset.range k, ε^q • A q) -
      ((b:ℂ) • 1 + ε • A 1 + ε^2 • A 2) = ∑ q ∈ Finset.Ico 3 k, ε^q • A q := by
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    one_smul,h,add_sub_cancel_left]

/-- The actual operator has its ordinary first variation and one regular,
symmetric quadratic term, independently of the retained degree. -/
theorem high_raw_expansion (hL : Tendsto L atTop atTop) (hB : ∀ n p, 1 ≤ B n p)
    (hPay : ∀ p, subpower atTop (Real.log ∘ L) (fun n => highRawPrice c (B n) (hB n) p) 0)
    (hEdge : ∀ᶠ n in atTop, ∀ s ∈ I,
      L n*xNorm 0 (y n s)^2 + L n^(9/10:ℝ) ≤ c.mass*(4*a*r n))
    (hJet : ∀ᶠ n in atTop,
      HighRawJet c a (L n) (r n) (fun s => toAmp c (y n s)) (T n) (t n) (B n)) :
    HighJet c I L y T t := by
  let good := fun n =>
    HighRawJet c a (L n) (r n) (fun s => toAmp c (y n s)) (T n) (t n) (B n)
  choose! N hN Z hZ hT A hA hVar hSecond hZero hValue using fun n (hn : good n) => hn
  have hBand : ∀ᶠ n in atTop, ∀ q,
      HighSpinBand completedSectors c q (B n 0) (B n 0) (A n q) :=
    hJet.mono hA
  have hPayB (p : ℕ) : subpower atTop (Real.log ∘ L) (fun n => B n p) 0 := by
    intro ξ hξ
    filter_upwards [hPay p ξ hξ] with n hn
    rw [abs_of_nonneg (zero_le_one.trans (hB n p))]
    exact (high_raw_price c (B n) (hB n) p).choose_spec.1.trans ((le_abs_self _).trans hn)
  have hOrder (q k : ℕ) := high_raw_order (I := I) hL hB hPay hBand q k
  refine ⟨fun n => A n 1,fun n => A n 2,
    hJet.mono (fun n hn => hVar n hn I),hJet.mono (fun n hn s _ => hSecond n hn s),?_⟩
  constructor
  · intro ξ hξ
    filter_upwards [high_log_price hL (hPayB 0) hξ,hJet] with n hn hj
    rw [zero_add,abs_of_nonneg (norm_nonneg _),hT n hj]
    let P := (E).P (Iic (c.mass*(4*a*r n)))
    have hp (v : completedHilbert.E) : ‖P v‖ ≤ ‖v‖ :=
      (fromSpectral E).toEvents.contract measurableSet_Iic v
    have hZ₀ := hZ n hj
    exact ((P * Z n * P).opNorm_le_bound (zero_le_one.trans (hB n 0)) (fun v =>
      (hp _).trans (((Z n).le_of_opNorm_le hZ₀ _).trans
        (mul_le_mul_of_nonneg_left (hp v) (zero_le_one.trans (hB n 0)))))).trans hn
  · exact ⟨_,hPayB 0,hJet.mono fun n hn s _ => (hValue n hn s).1⟩
  · filter_upwards [hJet] with n hn
    exact (high_raw_continuous (hA n hn 0) (z := fun s => t n (toAmp c (y n s)))
      (fun s => (hValue n hn s).2.1)).continuousOn
  · exact ⟨B,hPayB,hJet.mono fun n hn s _ => (hValue n hn s).2.2.1⟩
  · filter_upwards [hJet] with n hn
    exact high_raw_linear (hB n) (hA n hn 1) (t := t n) (f := fun s => toAmp c (y n s))
      (fun s => (hValue n hn s).2.2.1)
  · exact hJet.mono fun n hn => high_spin_hamiltonian completedSectors c
      (hB n 0) (zero_le_one.trans (hB n 0)) (hA n hn 2)
  · rintro (_|p) hp
    · omega
    refine ⟨_,hPay p,?_⟩
    filter_upwards [hJet] with n hn
    exact fun s _ => (high_raw_price c (B n) (hB n) p).choose_spec.2.2.2 (hA n hn 2) s
  · simpa only [Nat.Ico_succ_singleton 1, Finset.sum_singleton,pow_one] using hOrder 1 (1+1)
  · simpa only [Nat.Ico_succ_singleton 2, Finset.sum_singleton] using hOrder 2 (2+1)
  · intro k hk
    let P := fun n s => ∑ q ∈ Finset.range k, (((L n)⁻¹:ℝ):ℂ)^q • A n q s
    refine ⟨P,?_,?_,?_⟩
    · filter_upwards [hJet] with n hn
      exact ⟨k+2,high_raw_regular (hB n 0) (hA n hn) _ k⟩
    · intro m
      obtain ⟨b,hb⟩ := hOrder 3 k m
      refine ⟨b,fun ξ hξ => ?_⟩
      filter_upwards [hb ξ hξ,hJet] with n hn hj
      intro s hs
      dsimp only [P]
      rw [raw_tail_eq (fun q => A n q s) (hValue n hj s).2.1 _ k hk]
      exact hn s hs
    · exact high_raw_approx hL hB hPay hEdge hBand (N := N) (Z := Z)
        (hJet.mono hN) (hJet.mono fun n hn => ⟨hZ n hn,hT n hn⟩) (hJet.mono hZero)
        (hJet.mono fun n hn s _ => (hValue n hn s).2.2.2) k

end QG.Scalar.Fields
