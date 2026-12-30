import QG.Scalar.Fields.Newton.Profiles.NewtonColourBound
import QG.Scalar.Fields.Newton.Profiles.NewtonColourPrefix
import QG.Scalar.Fields.Newton.Profiles.NewtonColourWeights
import QG.Scalar.Scattering.DatedPackets.DatedColourPrefix

/-! Passing the uniform finite-subset commutator to the physical colour rows. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

/-- The uniform late finite-subset estimate passes to every physical row
whose count-cut sum agrees with its two-sided energy compression. -/
theorem newton_colour_sum_clip {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1 / 4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W : Windows} {j₀ : ℕ}
    (hW : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    (U : ℝ → ℕ → Op completedHilbert)
    (hU : ∀ D ≥ (0 : ℝ), ∀ i x y, ⟪x, U D i y⟫_ℂ = wickVertexDyadic_windowForm C c R ρ
      ((2 : ℝ) ^ (w.d + i)) (wickVertexDyadicStageLength (w.J i)) (w.I i)
      completedSectors (w.cap i) (w.F i) D x y)
    (B : ℕ → ℕ → Op completedHilbert) (hB : ∀ j i, NewtonColourMask c (B j i))
    (K : ℕ → ℕ → Op completedHilbert)
    (keep : ℕ → ℕ → Prop) [∀ j, DecidablePred (keep j)]
    (hLate : ∀ k : ℕ, ∀ᶠ j : ℕ in atTop, ∀ i, keep j i → k ≤ i) :
    let N (n : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    let P (D : ℝ) : Op completedHilbert := (base c).F.energy.P (Iic D)
    (∀ᶠ j : ℕ in atTop, ∀ D ≥ (0 : ℝ), ∀ n,
      HasSum (fun i => if keep j i then (B j i * w.datedShell completedSectors (U D) i * B j i) * N n
        else 0)
        (P D * K n j * P D)) →
    NewtonColourClips c K := by
  intro N P hSum ε hε
  obtain ⟨k, hk⟩ := newton_colour_prefix C c R hρ hρ₀ hρ₁ w hW hε
  filter_upwards [hLate k, hSum] with j hj hSumj
  intro D hD n x y _hx hy hxE hyE
  let E : Spectrum completedHilbert := (base c).F.energy
  let G : Op completedHilbert := E.bounded (closingColourExpSymbol D 1)
  let T := P D * K n j * P D
  let A (i : ℕ) := B j i * w.datedShell completedSectors (U D) i * B j i
  let L (i : ℕ) := if keep j i then A i * N n else 0
  let s (m : ℕ) := (Finset.range m).filter (keep j)
  have hg := closingColourExpSymbol_borel D zero_le_one
  have hP (v : completedHilbert.E) (hv : P D v = v) : P D (G v) = G v :=
    (wickVertexDyadic_event_multiplier E measurableSet_Iic hg v).trans (congrArg G hv)
  have hyGN : N n (G y) = G y := by
    change finiteCount (base c) n (G y)
    refine (finiteCount_iff (x := base c) n _).mpr fun m hm => ?_
    filter_upwards [fock_energy_bounded_wave (base c).F hg m y,
      (finiteCount_iff (x := base c) n y).mp hy m hm] with p hp hz
    change completedSectors.wave m (G y) p =
      closingColourExpSymbol D 1 (freeTotal c.hbar p).1 • completedSectors.wave m y p at hp
    change completedSectors.wave m y p = (0 : Spins m → ℂ) at hz
    change completedSectors.wave m (G y) p = (0 : Spins m → ℂ)
    rw [hp, hz, smul_zero]
  have hyN : N n y = y := hy
  have hAdjP : (P D).adjoint = P D := (E.symm _ measurableSet_Iic).adjoint_eq
  have hAdjG : G.adjoint = G := (newton_colour_exp_selfAdjoint c D).adjoint_eq
  have hPair (u v : completedHilbert.E) (hu : P D u = u) (hv : P D v = v) :
      ⟪u, T v⟫_ℂ = ⟪u, K n j v⟫_ℂ := by
    change ⟪u, P D (K n j (P D v))⟫_ℂ = _
    rw [hv, ← ContinuousLinearMap.adjoint_inner_left, hAdjP, hu]
  have hMove (v : completedHilbert.E) : ⟪x, G v⟫_ℂ = ⟪G x, v⟫_ℂ := by
    simpa only [hAdjG] using (G.adjoint_inner_left v x).symm
  have hComm :
      ⟪x, G (T y) - T (G y)⟫_ℂ = ⟪x, G (K n j y) - K n j (G y)⟫_ℂ := by
    rw [inner_sub_right, inner_sub_right, hMove (T y), hMove (K n j y),
      hPair (G x) y (hP x hxE) hyE, hPair x (G y) hxE (hP y hyE)]
  have hRows : HasSum L T := hSumj D hD n
  have hTendsto (v : completedHilbert.E) :
      Tendsto (fun m : ℕ => (∑ i ∈ Finset.range m, L i) v) atTop (𝓝 (T v)) :=
    ((ContinuousLinearMap.apply ℂ completedHilbert.E v).continuous.tendsto T).comp
      hRows.tendsto_sum_nat
  have hPartial (m : ℕ) : (∑ i ∈ Finset.range m, L i) = (∑ i ∈ s m, A i) * N n := by
    change (∑ i ∈ Finset.range m, if keep j i then A i * N n else 0) = _
    rw [← Finset.sum_filter, ← Finset.sum_mul]
  change ‖⟪x, G (K n j y) - K n j (G y)⟫_ℂ‖ ≤ ε * D * ‖x‖ * ‖G y‖
  rw [← hComm]
  have hConv := ((G.continuous.tendsto (T y)).comp (hTendsto y)).sub (hTendsto (G y))
  have hLimit := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hConv
  refine le_of_tendsto' hLimit.norm fun m => ?_
  change ‖⟪x, G ((∑ i ∈ Finset.range m, L i) y) - (∑ i ∈ Finset.range m, L i) (G y)⟫_ℂ‖ ≤ _
  rw [hPartial, mul_apply_eq_comp, mul_apply_eq_comp, hyN, hyGN]
  have hFin := hk (s m) (fun i hi => hj i (Finset.mem_filter.mp hi).2) D hD (U D) (hU D hD)
    (B j) (hB j) x y
  change ‖⟪x, G ((∑ i ∈ s m, A i) y) - (∑ i ∈ s m, A i) (G y)⟫_ℂ‖ ≤
    ε * D * (‖x‖ * ‖G y‖) at hFin
  simpa only [← mul_assoc] using hFin

end QG.Scalar.Fields
