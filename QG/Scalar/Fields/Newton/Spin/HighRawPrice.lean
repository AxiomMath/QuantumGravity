import QG.Scalar.Fields.Newton.Spin.HighRawJet
import QG.Scalar.Fields.Newton.Spin.HighSpinTransfer

/-! The finite graph orders and quadratic form price at a fixed stage. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable (c : Constants)
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

/-- One price works for all six raw coefficients, independently of
the curve, radius and trial polynomials. The log bound on the last
factor will be used before evolving on a signed segment. -/
theorem high_raw_price (B : ℕ → ℝ) (hB : ∀ p, 1 ≤ B p) (p : ℕ) :
    ∃ C : ℝ, B p ≤ C ∧ B 0 ≤ C ∧
      (∀ q ≤ p, ∀ {T : ℝ → EndJ}, HighSpinBand completedSectors c q (B 0) (B 0) T →
        ∀ s, ∀ G : Spectrum completedHilbert, G = J ∨ G = E →
        ∀ m ≤ p, ∀ {R D : ℝ}, 1 ≤ R → ∀ v : Core, HighBall G (m+q+2) R D v.val →
          HighBall G m R (C * Real.sqrt (R^q) * D) (T s v).val) ∧
      (∀ {T : ℝ → EndJ}, HighSpinBand completedSectors c 2 (B 0) (B 0) T →
        ∀ s, ∀ G : Spectrum completedHilbert, G = J ∨ G = E →
          BroadImaginary J G (p+1) (T s) C) := by
  let S := completedSectors
  have hd := hB 0
  have hd₀ := zero_le_one.trans hd
  choose K hK ball using fun m q => high_spin_transfer S c m q hd
  obtain ⟨F,_,form⟩ := high_spin_quadratic S c (p+1) (by omega) hd
  let I := Finset.range (p+1)
  let Y := ∑ m ∈ I, ∑ q ∈ I, K m q * B 0
  have hn (m q : ℕ) : 0 ≤ K m q * B 0 := mul_nonneg (hK m q) hd₀
  let C := max (max (B p) (B 0)) (max Y (F * B 0))
  have hY : Y ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hPrice {m q : ℕ} (hm : m ≤ p) (hq : q ≤ p) : K m q * B 0 ≤ C := by
    have hm' : m ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    have hq' : q ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hq)
    exact (Finset.single_le_sum (f := fun u => K m u * B 0) (fun u _ => hn m u) hq').trans
      ((Finset.single_le_sum (f := fun i => ∑ u ∈ I, K i u * B 0)
        (fun i _ => Finset.sum_nonneg (fun u _ => hn i u)) hm').trans hY)
  refine ⟨C,(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),?_,?_⟩
  · intro q hq T hT s G hG m hm R D hR v hv
    have hD := (norm_nonneg _).trans hv.norm
    exact (ball m q hd₀ hT s G hG hR v hv).mono (zero_le_one.trans hR)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPrice hm hq)
        (Real.sqrt_nonneg _)) hD)
  · intro T hT s G hG
    exact (form hd₀ hT s G hG).mono ((le_max_right _ _).trans (le_max_right _ _))

/-- The fixed-order cost to use for the physical lower edges. -/
def highRawPrice (B : ℕ → ℝ) (hB : ∀ p, 1 ≤ B p) (p : ℕ) : ℝ :=
  (high_raw_price c B hB p).choose

end QG.Scalar.Fields
