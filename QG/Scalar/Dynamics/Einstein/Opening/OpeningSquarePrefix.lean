import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareBessel
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquarePrice
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareShell

/-! `sp:II:qu:band-propagation`, band propagation. The square exponential is capped at a
variable scale, independently of the energy compression used to read the physical series.
-/

noncomputable section

open Filter Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

set_option quotPrecheck false in
local notation "Sq" => (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors

/-- A common bound for all finite sums of sufficiently late unmasked shells.
The price is proportional to the square cap, including at very large
energy cutoffs. -/
theorem opening_square_prefix {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ {θ R : ℝ}, 0 ≤ θ → 0 ≤ R →
      ∀ s : Finset ℕ, (∀ n ∈ s, k ≤ n ∧ θ ≤ r (Z.window.d+n) ∧ (r (Z.window.d+n))⁻¹ ≤ R) →
      ∀ D ≥ (0:ℝ), ∀ x y : completedHilbert.E,
        let G := (Sq).bounded (closingColourExpSymbol R θ)
        let T := ∑ n ∈ s, Z.window.datedShell completedSectors (Y.U D) n
        ‖⟪x, G (T y) - T (G y)⟫_ℂ‖ ≤ ε * (θ * R) * ‖x‖ * ‖G y‖ := by
  let w := Z.window
  let t n := r (w.d+n)
  let ℓ n := wickVertexDyadicStageLength (w.J n)
  let e n := c.hbar/(24*t n*ℓ n)
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  have ht (n : ℕ) : 0 < t n := pow_pos (by norm_num) _
  have hℓ (n : ℕ) : 1 ≤ ℓ n :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage n).1 (w.stage n).2).1
  have hl (n : ℕ) : 0 < ℓ n := zero_lt_one.trans_le (hℓ n)
  obtain ⟨K,hK,hBound⟩ := wickVertexDyadic_projectedWindow_annularBound cube c (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
  obtain ⟨k,hk⟩ := eventually_atTop.mp (opening_square_price Z.scheduled hK
    (show 0 < ε/576 by positivity))
  refine ⟨k,?_⟩
  intro θ R hθ hR s hs D hD x y G T
  let P := (Sq).P (Iic (2*R))
  let X n := wickVertexDyadic_clippedCountWeight completedSectors c.hbar (t n) (ℓ n) D
  let A := w.datedShell completedSectors (Y.U D)
  let J : Op completedHilbert := (Real.sqrt (2*R) : ℂ) • (1 : Op completedHilbert)
  have hJ (v : completedHilbert.E) : ‖J v‖ = Real.sqrt (2*R) * ‖v‖ := by
    change ‖(Real.sqrt (2*R) : ℂ) • v‖ = _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hBessel (v : completedHilbert.E) :
      ∑ n ∈ s, (e n^2 / ℓ n) * ‖(X n * P) v‖^2 ≤ 288 * ‖J v‖^2 := by
    rw [hJ,mul_pow,Real.sq_sqrt (by positivity),← mul_assoc]
    exact opening_square_bessel completedSectors w.d ℓ hℓ c.quantum hD hR s
      (fun n hn => (hk n (hs n hn).1).2.1) v
  refine (clipped_square_sum s G J A (fun n => X n * P) (fun n => e n^2 / ℓ n)
    (fun n => div_nonneg (sq_nonneg _) (hl n).le) x y
    (by positivity : 0 ≤ ε/576 * θ) ?_ hBessel).trans_eq ?_
  · intro n hn
    obtain ⟨hLate,hTime,hCap⟩ := hs n hn
    obtain ⟨_,_,hWidth,price⟩ := hk n hLate
    let L := K * (ℓ n)^120 * (t n)⁻¹ * Real.sqrt ((w.cap n : ℝ)+1)
    have hL : 0 ≤ L := by dsimp only [L]; positivity [ht n,hl n]
    have hForm (u v : completedHilbert.E) :
        ‖⟪u, A n v⟫_ℂ‖ ≤ L * (‖X n u‖ * ‖X n v‖) := by
      dsimp only [X]
      rw [wickVertexDyadic_clippedCountWeight_norm completedSectors c.quantum (ht n) (hl n),
        wickVertexDyadic_clippedCountWeight_norm completedSectors c.quantum (ht n) (hl n)]
      exact hBound (ht n) (hℓ n) (w.I n) (w.meets n) completedSectors hD (w.cap n)
        (w.F n) (w.bounded n) (Y.U D n) (Y.windows D hD n) _ _ u v
    have hSq := div_pos hC₂ (sq_pos_of_pos (ht n))
    exact (opening_square_shell (c := c) (r := t n) (ℓ := ℓ n) (D := D)
      completedSectors hSq (hWidth.trans hCap) hL hθ (A n)
      (wickVertexShellOrdered_transfer completedSectors c.hbar (div_pos hC₁ (ht n)) hSq
        (wickVertexDyadic_physicalSymmetry completedSectors (Y.U D n + (Y.U D n).adjoint))).2
      hForm x y).trans (mul_le_mul_of_nonneg_right (price θ ⟨hθ,hTime⟩) (by positivity))
  · rw [hJ,hJ,mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _) _,
      Real.mul_self_sqrt (by positivity)]
    ring

end QG.Scalar.Dynamics.Einstein
