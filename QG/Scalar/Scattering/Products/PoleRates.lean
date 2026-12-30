import QG.Scalar.Scattering.Products.PoleQuadratic
import QG.Scalar.Scattering.Products.PoleSpace

/-! The residue gap and the physical annular pole rates for one mark. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

private theorem transported_column_error {c : Constants} {x : Realized c}
    (v q : x.H.E) :
    ‖(x.J.trans x.energyMap) v - q‖ ≤ ‖v - q‖ + ‖(x.J.trans x.energyMap) q - q‖ := by
  let U := x.J.trans x.energyMap
  change ‖U v - q‖ ≤ ‖v - q‖ + ‖U q - q‖
  calc
    _ ≤ ‖U v - U q‖ + ‖U q - q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = _ := by rw [← U.map_sub, U.norm_map]

private theorem count_one_contract {c : Constants} {x : Realized c} (v : x.H.E) :
    ‖x.F.number.P {1} v‖ ≤ ‖v‖ :=
  (fromSpectral x.F.number).toEvents.contract (measurableSet_singleton _) v

/-- The gap of the projected residue is controlled by the sum of the cut
error and the transported one-particle error. -/
theorem residue_gap_bound {c : Constants} {x : Realized c}
    (p : Packets x) (d : Amp → x.H.E) (z : Amp → Amp)
    (hz : ∀ g, Amplitude g → Amplitude (z g))
    (hp : ∀ g, Amplitude g → x.F.number.P {1} ((x.J.trans x.energyMap) (d g)) = p.single (z g))
    (hd : ∀ g, Amplitude g → ‖d g - p.single g‖ ≤ (1/16 : ℝ) * normAmp g)
    (hs : ∀ g, Amplitude g →
      ‖(x.J.trans x.energyMap) (p.single g) - p.single g‖ ≤ (1/4 : ℝ) * normAmp g) :
    ∀ g, Amplitude g → normAmp (z g - g) ≤ (5/16 : ℝ) * normAmp g := by
  intro g hg
  have hFix : x.F.number.P {1} (p.single g) = p.single g :=
    (single_range p _).mpr ⟨g, hg, rfl⟩
  rw [← single_norm p (amplitude_sub (hz g hg) hg), single_sub p (hz g hg) hg,
    ← hp g hg, ← hFix, ← map_sub]
  exact (count_one_contract _).trans ((transported_column_error (d g) (p.single g)).trans
    ((add_le_add (hd g hg) (hs g hg)).trans_eq (by ring)))

/-- First-order cut and transport errors on every dilated annulus give the
quadratic residue rate and the first-order physical off-pole rate. -/
theorem residue_annular_bounds {c : Constants} {x : Realized c}
    (p : Packets x) (d : Amp → x.H.E) (z : Amp → Amp)
    (hz : ∀ g, Amplitude g → Amplitude (z g))
    (hl : ∀ g h, Amplitude g → Amplitude h → ∀ a : ℂ,
      z (a • g + h) =ᵐ[volume] a • z g + z h)
    (hm : ∀ g, Amplitude g → ∀ χ : Space3 → ℂ, IsBoundedBorel χ →
      z (fun k => χ k • g k) =ᵐ[volume] fun k => χ k • z g k)
    (hc : ∀ g h, Amplitude g → Amplitude h → g =ᵐ[volume] h → z g =ᵐ[volume] z h)
    (hr : ∀ g, Amplitude g → (pairAmp g (z g)).im = 0)
    (h0 : ∀ g, Amplitude g → x.F.number.P {1} (d g) = p.single g)
    (hp : ∀ g, Amplitude g →
      x.F.number.P {1} ((x.J.trans x.energyMap) (d g)) = p.single (z g))
    (a b : ℝ)
    (hd : ∀ ε > (0 : ℝ), ∀ᶠ L in atTop,
      ∀ g, Amplitude g → inBand (a/L) (b/L) g →
        ‖d g - p.single g‖ ≤ L^(-1+ε) * normAmp g)
    (hs : ∀ ε > (0 : ℝ), ∀ᶠ L in atTop,
      ∀ g, Amplitude g → inBand (a/L) (b/L) g →
        ‖(x.J.trans x.energyMap) (p.single g) - p.single g‖ ≤ L^(-1+ε) * normAmp g) :
    ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ g, Amplitude g → inBand (a/L) (b/L) g →
      normAmp (z g - g) ≤ L^(-2+ε) * normAmp g ∧
        ‖x.J (d g) - pole x (x.J (d g))‖ ≤ L^(-1+ε) * normAmp g := by
  intro ε hε
  let U := x.J.trans x.energyMap
  let P := x.F.number.P {1}
  have hε' : 0 < ε/4 := by positivity
  have hscale := (tendsto_rpow_atTop hε').eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hscale, hd (ε/4) hε', hs (ε/4) hε']
    with L hL₁ hlarge hdL hsL
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  let δ := L^(-1 + ε/2)
  have hδ : 2 * L^(-1 + ε/4) ≤ δ := calc
    _ ≤ L^(ε/4) * L^(-1 + ε/4) := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hL.le _)
    _ = _ := by dsimp only [δ]; rw [← Real.rpow_add hL]; congr 1; ring
  have hδsq : δ^2 = L^(-2 + ε) := by
    dsimp only [δ]
    rw [pow_two, ← Real.rpow_add hL]
    congr 1
    ring
  have hδoff : 2 * δ ≤ L^(-1 + ε) := by
    calc
      _ ≤ L^(ε/4) * δ := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hL.le _)
      _ = L^(-1 + 3*ε/4) := by dsimp only [δ]; rw [← Real.rpow_add hL]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith)
  have hB (g : Amp) (hg : Amplitude g) (hgBand : inBand (a/L) (b/L) g) :
      ‖d g - p.single g‖ ≤ δ * normAmp g ∧ ‖U (d g) - p.single g‖ ≤ δ * normAmp g := by
    have hdn := hdL g hg hgBand
    have hsn := hsL g hg hgBand
    have hn := mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg (pairAmp g g).re)
    have hn₀ : 0 ≤ L^(-1 + ε/4) * normAmp g :=
      mul_nonneg (Real.rpow_nonneg hL.le _) (Real.sqrt_nonneg _)
    rw [two_mul, add_mul] at hn
    exact ⟨hdn.trans ((le_add_of_nonneg_right hn₀).trans hn),
      (transported_column_error (d g) (p.single g)).trans ((add_le_add hdn hsn).trans hn)⟩
  intro g hg hgBand
  constructor
  · have hquad := residue_quadratic p U d z hz hl hm hc hr h0 hp hB g hg hgBand
    rwa [hδsq] at hquad
  · have hFix : P (p.single g) = p.single g := (single_range p _).mpr ⟨g, hg, rfl⟩
    let r := U (d g) - p.single g
    have hphys : ‖x.J (d g) - pole x (x.J (d g))‖ = ‖r - P r‖ := by
      rw [← x.energyMap.norm_map (x.J (d g) - pole x (x.J (d g))),
        x.energyMap.map_sub, pole_energyMap]
      change ‖U (d g) - P (U (d g))‖ = _
      dsimp only [r]
      rw [map_sub, hFix]
      congr 1
      abel
    have hrnorm : ‖r‖ ≤ δ * normAmp g := (hB g hg hgBand).2
    rw [hphys]
    calc
      _ ≤ ‖r‖ + ‖P r‖ := norm_sub_le _ _
      _ ≤ (δ * normAmp g) + (δ * normAmp g) :=
        add_le_add hrnorm ((count_one_contract r).trans hrnorm)
      _ = (2 * δ) * normAmp g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδoff (Real.sqrt_nonneg _)

end QG.Scalar.Scattering
