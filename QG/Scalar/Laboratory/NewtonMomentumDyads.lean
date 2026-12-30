import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyRange
import QG.Scalar.Fields.Newton.Profiles.NewtonNearShell
import QG.Scalar.Laboratory.NewtonBareEntry
import QG.Scalar.Laboratory.NewtonFirstDyads
import QG.Scalar.Laboratory.NewtonMomentumTrial
import QG.Scalar.Laboratory.NewtonPulseFirst

/-! The charged Theorem 7 opening from bounded trial rows on the actual regular column and
a first free graph in its approximate displaced frame. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering QG.Spectral Fields
open private momentum_shift_zero from QG.Scalar.Laboratory.NewtonEscapeSensor
open private free_center_energy from QG.Scalar.Fields.Newton.Profiles.NewtonNearShell

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {F : Factors x}
    {pack : Packets x} {collision : CollisionData}

/-- Fix the scalar and compact set before the incident family. The estimate
tests the full sum of the near dyads. The approximation in the regular
frame is only in norm, before applying any unbounded generator. -/
def NewtonMomentumDyads {H : Hilbert} (c : Constants) (energy : Label → ℝ)
    (U : Unitary H H) (S : Sectors H) (a : ℝ) (C : ℕ → Op H) : Prop :=
  ∀ p : Test, HasCompactSupport p → p ≠ 0 → ∀ᶠ α : ℝ in 𝓝[>] 0,
    let z := α • momentumPulse p
    ∃ d : ℝ → ℝ, Tendsto d atTop (𝓝 (energy z)) ∧
      ∃ P : Set Amp, (∀ q ∈ P, Amplitude q ∧ 0 < normAmp q) ∧ IsCompact (ampLp '' P) ∧
        ∀ ρ > (0 : ℝ), ∀ v : ℝ → H.E, (∀ L, v L ∈ S.annularSpan c.hbar) →
          (∀ j : ℕ, ∀ᶠ L : ℝ in atTop, (S.jointEnergy c.hbar 1).graphBound j (v L) 1) →
          ∃ M ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
            let u := U (S.scaling L (S.displacement (L • amplitude c.hbar z) (v L)))
            ∃ (f : Amp) (g : H.E), Amplitude f ∧
              (∀ j, Amplitude (weightAmp (labelWeight j) f)) ∧ Amplitude (toEnergy c f) ∧
              (∃ q ∈ P, normAmp (toEnergy c f - q) ≤ ρ) ∧
              normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/32 : ℝ) ∧
              (S.fock c.hbar).energy.graphBound 1 g (L^(1/32 : ℝ)) ∧
              ‖u - S.scaling L (S.displacement (L • f) g)‖ ≤ M * L^(-(7/8) : ℝ) ∧
              let t := L * normAmp (toEnergy c f)^2
              ∀ I : Finset ℕ, I.card ≤ 5 →
                (∀ i, i ∈ I ↔ t/4 ≤ a*(2:ℝ)^i ∧ a*(2:ℝ)^i ≤ 4*t) →
                ‖(∑ i ∈ I, C i u) - (L*d L - t) • u‖ ≤ M * L^(1/8 : ℝ)

private theorem dyad_free_price {L C M h k : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hM : 1+C ≤ M)
    (hn : 0 ≤ k) (hh : h ≤ L^(1/32 : ℝ)) (hk : k ≤ L^(1/32 : ℝ)) :
    (1 + C*h)*k ≤ M*L^(1/8 : ℝ) := by
  calc
    _ ≤ ((1+C)*L^(1/32 : ℝ))*L^(1/32 : ℝ) := by
      apply mul_le_mul _ hk hn (by positivity)
      rw [add_mul, one_mul]
      exact add_le_add (Real.one_le_rpow hL (by norm_num)) (mul_le_mul_of_nonneg_left hh hC)
    _ = (1+C) * L^(1/16 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hL)]
      norm_num
    _ ≤ _ := mul_le_mul hM (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
      (by positivity) ((by positivity : 0 ≤ 1+C).trans hM)

/-- Recover the temporal estimate for the original, pulsed load. The
spectral approximation uses the closed positive band of the comparison
vector while all row tests stay on the actual column. -/
theorem NewtonMomentumDyads.trial
    (R : Canonical.RadialProduct.Data pack collision F) (A : Shear c) (B : WhiteBasis)
    {S : Sectors x.H} (hFree : x.F = S.fock c.hbar) {a ζ : ℝ} {C : ℕ → Op x.H}
    (D : TrialShellBounds x.F.energy C a ζ) (hζ : ζ ≤ 1/200)
    {K : ℝ} (hK : 0 ≤ K)
    (cost : ∀ {q : ℝ}, 0 < q → ∀ (d : ℝ) (v : x.H.E),
      x.F.energy.P (Iic (2*q)) v = v →
      ∃ y, Graph (R.upper.fit.flat.mult fun p => ((p.1 - d : ℝ) : ℂ)) v y ∧
        ‖y‖ ≤ K * ‖v‖ + ‖(coarseFreeEnergy x q + D.compression (32*q)) v - d • v‖)
    (h : NewtonMomentumDyads c x.Q.cutoff.chart.energy F.regular S a C) :
    NewtonMomentumTrial R A S B := by
  obtain ⟨N, hN, free⟩ := newton_free_deviation (c := c) S
  intro p hc hn
  filter_upwards [h p hc hn] with α hα
  intro z
  have hComm : commutingShift z = 0 := by
    have hz : z = momentumPulse (α • p) := by simp [z, momentumPulse]
    rw [hz, momentum_shift_zero]
  obtain ⟨d, hd, P, hP, compact, rows⟩ := hα
  obtain ⟨b, hb, B₀, hB₀, s, hs, margin⟩ := newton_energy_range hP compact
  obtain ⟨r, hr, pulse⟩ := newton_pulse_first R S hFree hP compact
  let D₀ := max B₀ (|x.Q.cutoff.chart.energy z| + 1)
  have hD₀ : 0 ≤ D₀ := hB₀.le.trans (le_max_left _ _)
  have hBound : |x.Q.cutoff.chart.energy z| < D₀ :=
    (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨d,hd,?_⟩
  intro v hv hOrders
  obtain ⟨M, hM, check⟩ := rows (min r s) (lt_min hr hs) v hv hOrders
  let m := M + 1 + N
  have hm : 0 ≤ m := by unfold m; positivity
  have hm' : M + 1 ≤ m := le_add_of_nonneg_right hN
  have hm₀ : M ≤ m := (le_add_of_nonneg_right zero_le_one).trans hm'
  obtain ⟨J, hJ, fit⟩ := newton_first_dyads (x := x) D hζ R.upper.fit.flat hK cost hb hD₀ hm
  refine ⟨J,hJ,?_⟩
  filter_upwards [check, pulse, hOrders 0, (hd.abs).eventually_le_const hBound,
    eventually_ge_atTop (1:ℝ)] with L hRows hPulse h₀ hD hL
  intro entry
  let u := F.regular (S.scaling L (S.displacement (L • amplitude c.hbar z) (v L)))
  have hL₀ := zero_lt_one.trans_le hL
  have hEntry : entry = u := newton_bare_entry F A S B hComm hL₀ _
  obtain ⟨f,g,hf,hW,hE,⟨p',hp',hClose⟩,h₂,hg,hDist,hDyads⟩ := hRows
  let w := S.scaling L (S.displacement (L • f) g)
  let t := L * normAmp (toEnergy c f)^2
  have hEnergy := margin p' hp' hE (hClose.trans (min_le_right _ _))
  have hLower : b*L ≤ t := by
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left hEnergy.1 hL₀.le
  have hUpper : t ≤ D₀*L := by
    rw [mul_comm D₀]
    exact mul_le_mul_of_nonneg_left (hEnergy.2.trans (le_max_left _ _)) hL₀.le
  have hdL : |L*d L| ≤ D₀*L := by
    rw [abs_mul, abs_of_pos hL₀, mul_comm D₀]
    exact mul_le_mul_of_nonneg_left hD hL₀.le
  have hu : ‖u‖ ≤ 1 := by
    obtain ⟨y,hy,hyN⟩ := h₀
    simp only [u, LinearIsometryEquiv.norm_map]
    exact (powerExpansive (S.joint_nonnegative c.quantum zero_le_one) (by norm_num) hy).trans hyN
  have hz : ‖R.pulse.apply u - w‖ ≤ m * L^(-(7/8) : ℝ) := by
    have hPulse' := hPulse p' hp' hE (hClose.trans (min_le_left _ _)) hf hW h₂ hg
    apply (norm_sub_le_norm_sub_add_norm_sub _ (R.pulse.apply w) _).trans
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    apply (add_le_add hDist hPulse').trans
    simpa only [add_mul, one_mul] using
      (mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ L^(-(7/8) : ℝ)))
  obtain ⟨k,hk,hkN⟩ := hg
  obtain ⟨y,hy,hyN⟩ := free hL hf hW hk
  rw [free_center_energy c f hE] at hyN
  have hFree' : Graph x.F.energy.operator w y := by rw [hFree]; exact hy
  rw [hEntry]
  exact fit hL hLower hUpper hdL hu
    (hDist.trans (mul_le_mul_of_nonneg_right hm₀ (by positivity))) hz hFree'
    (hyN.trans (dyad_free_price hL hN (add_le_add_left (le_add_of_nonneg_left hM) N)
      (norm_nonneg _) h₂ hkN))
    fun I hI hi => (hDyads I hI hi).trans (mul_le_mul_of_nonneg_right hm₀ (by positivity))

end QG.Scalar.Laboratory
