import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalTail

/-! Number cutoffs on the two partial orbits of the local splitting. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The entrance cut and the dyadic orbit cuts are uniform over both
colours, all admissible incident vectors, and all signed unit times. -/
theorem newton_local_number_pair {c : Constants} (D : Bool → NewtonLocalGroup c)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b * L ≤ d → ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {v : completedHilbert.E},
      (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
        let N : Spectrum completedHilbert := (base c).F.number
        let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
        ∀ i : Bool,
          let x := if i then (D false).flow (-1/c.hbar) u else u
          ‖x - N.P (Iic (⌈d^4⌉₊ : ℝ)) x‖ ≤ (L^8)⁻¹ ∧
            ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
              let y := (D i).flow t x
              ∀ k : ℕ, ‖y - N.P (Iic ((2^k * ⌈L^4⌉₊ : ℕ) : ℝ)) y‖ ≤
                (L^8)⁻¹ * (1/4 : ℝ)^k := by
  let N : Spectrum completedHilbert := (base c).F.number
  let V (i : Bool) : Unitary completedHilbert completedHilbert :=
    if i then (D false).flow (-1/c.hbar) else LinearIsometryEquiv.refl ℂ completedHilbert.E
  let K (i : Bool) := if i then (D false).K else 1
  have hK (i : Bool) : 0 < K i := by
    cases i <;> simp [K, (D false).positive]
  have hTime : |-1 / c.hbar| ≤ c.hbar⁻¹ := by
    simpa only [abs_div, abs_neg, abs_one, abs_of_pos c.quantum, one_div] using
      (le_rfl : c.hbar⁻¹ ≤ c.hbar⁻¹)
  have hV (i : Bool) {u z : completedHilbert.E} (h : Graph (N.power 8) u z) :
      N.graphBound 8 (V i u) (K i * ‖z‖) := by
    cases i
    · exact ⟨z, h, by simp [K]⟩
    · exact (D false).number hTime h
  have hPair (i : Bool) {t : ℝ} (ht : |t| ≤ c.hbar⁻¹)
      {u z : completedHilbert.E} (h : Graph (N.power 8) u z) :
      N.graphBound 8 ((V i).trans ((D i).flow t) u) (((D i).K * K i) * ‖z‖) := by
    obtain ⟨a, ha, haNorm⟩ := hV i h
    obtain ⟨y, hy, hyNorm⟩ := (D i).number ht ha
    refine ⟨y, hy, hyNorm.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left haNorm (D i).positive.le
  filter_upwards [eventually_all.mpr (fun i => newton_local_tail c (hK i) hb),
    eventually_all.mpr (fun i => newton_local_tail c (mul_pos (D i).positive (hK i)) zero_lt_one)]
    with L hEntrance hOrbit
  intro d hd f hf hfWeights hfNorm v hv N' u i x
  have hx : V i u = x := by
    cases i <;> rfl
  constructor
  · rw [← hx]
    simpa only [pow_zero, one_mul, mul_one] using
      hEntrance i hd hf hfWeights hfNorm hv (V i) (fun h => hV i h) 0
  · intro t ht y k
    dsimp only [y]
    rw [← hx]
    simpa only [LinearIsometryEquiv.trans_apply] using
      hOrbit i (d := L) (by rw [one_mul]) hf hfWeights hfNorm hv
        ((V i).trans ((D i).flow t)) (fun h => hPair i ht h) k

end QG.Scalar.Laboratory
