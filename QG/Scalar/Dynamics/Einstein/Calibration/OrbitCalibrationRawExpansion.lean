import QG.Scalar.Fields.Newton.Spin.HighRawExpansion

/-! Estimates for the specified seven-degree calibration polynomial. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral QG.Scalar.Dynamics.Radiation
open private raw_tail_eq from QG.Scalar.Fields.Newton.Spin.HighRawExpansion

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

/-- A raw jet with its degree and its entire coefficient family specified. -/
structure OrbitRawJet (c : Constants) (a L r : ℝ) (f : ℝ → Amp)
    (T : Op completedHilbert) (t : Amp → ℝ) (B : ℕ → ℝ)
    (A : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))) : Prop where
  degree : 7 ≤ B 0
  band : ∀ q, HighSpinBand completedSectors c q (B 0) (B 0) (A q)
  zero : ∀ q > 7, ∀ s, A q s = 0
  scalar : ∀ s, |t (f s)| ≤ B 0
  constant : ∀ s, A 0 s = (t (f s):ℂ) • 1
  line : ∀ s, ∃ g : Amp,
    NewtonJetLine completedSectors (f s) t g (A 1 s) (B 321) ∧
    ∀ p, normAmp (weightAmp (labelWeight p) g) ≤ B p
  compressed :
    let cap := (completedSectors.fock c.hbar).energy.P (Iic (c.mass*(4*a*r)))
    ∃ Z : Op completedHilbert, ‖Z‖ ≤ B 0 ∧ T = cap * Z * cap ∧
      ∀ s, let V := (completedSectors.displacement (L • f s)).trans (completedSectors.scaling L)
      ∀ v : movingEnergyCore (completedSectors.jointEnergy c.hbar 1), cap (Z (V v.val)) = cap (V
        ((∑ q ∈ Finset.range 8, ((L⁻¹:ℝ):ℂ)^q • A q s) v).val)

variable {I : Set ℝ} {L r : ℕ → ℝ} {a : ℝ} {y : ℕ → ℝ → Amp}
    {T : ℕ → Op completedHilbert} {B : ℕ → ℕ → ℝ} {t : ℕ → Amp → ℝ}

/-- Keep the specified first and second coefficients and control the full
degree-seven polynomial and its tail on the same joint core. -/
theorem orbit_calibration_raw_expansion (hL : Tendsto L atTop atTop) (hB : ∀ n p, 1 ≤ B n p)
    (hPay : ∀ p, subpower atTop (Real.log ∘ L) (fun n => highRawPrice c (B n) (hB n) p) 0)
    (hEdge : ∀ᶠ n in atTop, ∀ s ∈ I,
      L n*xNorm 0 (y n s)^2 + L n^(9/10:ℝ) ≤ c.mass*(4*a*r n))
    (A : ℕ → ℕ → ℝ → EndJ)
    (hJet : ∀ᶠ n in atTop,
      OrbitRawJet c a (L n) (r n) (fun s => toAmp c (y n s)) (T n) (t n) (B n) (A n)) :
    let P := fun n s => ∑ q ∈ Finset.range 8, (((L n)⁻¹:ℝ):ℂ)^q • A n q s
    HighExpansion c I L y T t (fun n => A n 1) (fun n => A n 2) ∧
      (∀ᶠ n in atTop, BroadRegular J I 10 (P n)) ∧
      HighOrder c I L 3 (fun n s =>
        let e : ℂ := ((L n)⁻¹:ℝ)
        P n s - ((t n (toAmp c (y n s)):ℂ) • 1 + e • A n 1 s + e^2 • A n 2 s)) ∧
      HighOrder c I L 0 P := by
  let good := fun n =>
    OrbitRawJet c a (L n) (r n) (fun s => toAmp c (y n s)) (T n) (t n) (B n) (A n)
  choose! Z hZ using fun n (hn : good n) => hn.compressed
  have hBand : ∀ᶠ n in atTop, ∀ q,
      HighSpinBand completedSectors c q (B n 0) (B n 0) (A n q) :=
    hJet.mono fun _ hn => hn.band
  have hPayB (p : ℕ) : subpower atTop (Real.log ∘ L) (fun n => B n p) 0 := by
    intro ξ hξ
    filter_upwards [hPay p ξ hξ] with n hn
    rw [abs_of_nonneg (zero_le_one.trans (hB n p))]
    exact (high_raw_price c (B n) (hB n) p).choose_spec.1.trans ((le_abs_self _).trans hn)
  have hOrder (q k : ℕ) := high_raw_order (I := I) hL hB hPay hBand q k
  let polynomial := fun k n s => ∑ q ∈ Finset.range k, (((L n)⁻¹:ℝ):ℂ)^q • A n q s
  have hRegular (k : ℕ) : ∀ᶠ n in atTop, BroadRegular J I (k+2) (polynomial k n) :=
    hJet.mono fun n hn => high_raw_regular (hB n 0) hn.band _ k
  have hTail (k : ℕ) (hk : 3 ≤ k) : HighOrder c I L 3 (fun n s =>
      let e : ℂ := ((L n)⁻¹:ℝ)
      polynomial k n s - ((t n (toAmp c (y n s)):ℂ) • 1 + e • A n 1 s + e^2 • A n 2 s)) := by
    intro m
    obtain ⟨b, hb⟩ := hOrder 3 k m
    refine ⟨b, fun ξ hξ => ?_⟩
    filter_upwards [hb ξ hξ, hJet] with n hn hj
    intro s hs
    dsimp only [polynomial]
    rw [raw_tail_eq (fun q => A n q s) (hj.constant s) _ k hk]
    exact hn s hs
  refine ⟨?_, hRegular 8, hTail 8 (by decide), ?_⟩
  · constructor
    · intro ξ hξ
      filter_upwards [high_log_price hL (hPayB 0) hξ, hJet] with n hn hj
      obtain ⟨hNorm, hT, _⟩ := hZ n hj
      rw [zero_add, abs_of_nonneg (norm_nonneg _), hT]
      let cap := (E).P (Iic (c.mass*(4*a*r n)))
      have hCap (v : completedHilbert.E) : ‖cap v‖ ≤ ‖v‖ :=
        (fromSpectral E).toEvents.contract measurableSet_Iic v
      have hB0 := zero_le_one.trans (hB n 0)
      exact ((cap * Z n * cap).opNorm_le_bound hB0 (fun v =>
        (hCap _).trans (((Z n).le_of_opNorm_le hNorm _).trans
          (mul_le_mul_of_nonneg_left (hCap v) hB0)))).trans hn
    · exact ⟨_, hPayB 0, hJet.mono fun _ hn s _ => hn.scalar s⟩
    · exact hJet.mono fun n hn =>
        (high_raw_continuous (hn.band 0) (z := fun s => t n (toAmp c (y n s)))
          hn.constant).continuousOn
    · exact ⟨B, hPayB, hJet.mono fun _ hn s _ => hn.line s⟩
    · exact hJet.mono fun n hn => high_raw_linear (hB n) (hn.band 1) hn.line
    · exact hJet.mono fun n hn => high_spin_hamiltonian completedSectors c
        (hB n 0) (zero_le_one.trans (hB n 0)) (hn.band 2)
    · rintro (_|p) hp
      · omega
      refine ⟨_, hPay p, ?_⟩
      filter_upwards [hJet] with n hn
      exact fun s _ => (high_raw_price c (B n) (hB n) p).choose_spec.2.2.2 (hn.band 2) s
    · simpa only [Nat.Ico_succ_singleton 1, Finset.sum_singleton, pow_one] using hOrder 1 (1+1)
    · simpa only [Nat.Ico_succ_singleton 2, Finset.sum_singleton] using hOrder 2 (2+1)
    · intro k hk
      refine ⟨polynomial k, (hRegular k).mono (fun _ hn => ⟨k+2, hn⟩), hTail k hk, ?_⟩
      exact high_raw_approx hL hB hPay hEdge hBand (N := fun _ => 7) (Z := Z)
        (hJet.mono fun _ hn => hn.degree)
        (hJet.mono fun n hn => ⟨(hZ n hn).1, (hZ n hn).2.1⟩)
        (hJet.mono fun _ hn => hn.zero) (hJet.mono fun n hn s _ => (hZ n hn).2.2 s) k
  · simpa only [Nat.Ico_zero_eq_range] using hOrder 0 8

end QG.Scalar.Dynamics.Einstein
