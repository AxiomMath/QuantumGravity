import QG.Scalar.Dynamics.Einstein.Opening.OpeningDensity
import QG.Scalar.Dynamics.Einstein.Opening.OpeningEdge
import QG.Scalar.Dynamics.Einstein.Opening.OpeningMass

/-! `sp:II:dy:fit`, normalized energy at the origin. At a prescribed accuracy the lower
mass edge forces the dilation past one fixed scale. The same scale works at every spatial
center, on both lower edges, and with the actual finite Taylor degree and positive bias. -/

noncomputable section
open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory Canonical.CellRegion
open Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_norm_le_xNorm)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private edge_parameters from QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem opening_mass_ratio {H s t d : ℝ} (hH : 0 < H) (ht : 0 < t) (hd : 0 ≤ d)
    (hSize : d ≤ Real.sqrt H / (2*t)) (hFloor : 5/8 * H < s*d^2) :
    t^2 ≤ s := by
  have h : t*d ≤ Real.sqrt H / 2 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*t)).mp hSize]
  have h' := pow_le_pow_left₀ (mul_nonneg ht.le hd) h 2
  rw [mul_pow,div_pow,Real.sq_sqrt hH.le] at h'
  by_contra! hlt
  linarith only [hH,hFloor,h',mul_le_mul_of_nonneg_right hlt.le (sq_nonneg d)]

/-- The raw Taylor mass tends to zero on its active support as the
incident order-two norm shrinks and the stage increases. All constants
are chosen before the shell radius, reference length and direction. -/
theorem opening_wick_small (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {a : ℝ}, 0 < a → a ≤ a₀ →
      ∀ (b ℓ : ℕ → ℝ), Tendsto ℓ atTop atTop →
      ∀ ε > (0:ℝ), ∃ ρ > (0:ℝ), ∀ᶠ j : ℕ in atTop,
        3 ≤ j → 0 < b j → b j ≤ (j:ℝ)^18 →
        ∀ {L r : ℝ}, 0 < L → 0 < r → ∀ {f : Amp}, Amplitude f →
          X 2 (toEnergy c f) → xNorm 2 (toEnergy c f) ≤ ρ →
          movingOrderedWaitTaylorMassProfile c a (L/r * normAmp (toEnergy c f)^2) ≠ 0 →
          ∀ {q : ℝ}, 1 ≤ q →
            |(newtonWickValues c a b ℓ j (newtonShellLabel f L r) q).1| ≤ ε := by
  obtain ⟨r₀,hr₀,density⟩ := opening_density_small c
  obtain ⟨a₀,ha₀,mass⟩ := opening_mass_cap c hr₀
  obtain ⟨M,hM,edge⟩ := opening_edge_dilation c
  refine ⟨a₀,ha₀,?_⟩
  intro a ha hcap b ℓ hℓ ε hε
  have hm : 0 < c.mass*a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) ha
  obtain ⟨t,ht,N,δ,hδ,localPrice⟩ := density (mul_pos hM (Real.sqrt_pos.mpr hm)) hε
  have ht₀ := zero_lt_one.trans_le ht
  obtain ⟨hDegree,hBias⟩ := edge_parameters a (j := fun n => n) tendsto_id
  refine ⟨min (Real.sqrt (c.mass*a)/4) (Real.sqrt (c.mass*a)/(2*t)),
    lt_min (by positivity) (by positivity),?_⟩
  filter_upwards [hDegree.eventually_ge_atTop N,hBias.eventually_le_const hδ,hℓ.eventually_ge_atTop t]
    with j hN hβ hWidth hj hb hbj L r hL hr f hf hy hSize hMass q hq
  have hWidth₁ := ht.trans hWidth
  have hScale := div_pos hL hr
  have hY := hSize.trans (min_le_left _ _)
  have hSupport := movingOrderedWaitTaylorMassProfile_support c ha hMass
  have hLow := opening_mass_ratio (d := normAmp (toEnergy c f)) hm ht₀ (Real.sqrt_nonneg _)
    ((amplitude_norm_of_X hy).2.trans (hSize.trans (min_le_right _ _))) hSupport.1
  have hOne := (one_le_pow₀ ht).trans hLow
  have hHigh : L/r * normAmp (toEnergy c f)^2 ≤ 2*(c.mass*a) := by
    linarith only [hm,hSupport.2]
  let x := newtonPhaseDilation hScale (trialStrongPoint hy)
  have hx : ‖x‖ ≤ 3 * Real.sqrt (c.mass*a) := by
    unfold x
    rw [newtonPhaseDilation_apply]
    exact (coordinates_norm_le_xNorm (dilatedEnergy_X_of_pos hScale hy).1).trans
      (newton_scale_ball ha hy hY hOne hHigh _ ⟨hOne,le_rfl⟩)
  rw [newton_physical_shell c a hj b ℓ hb hbj hWidth₁ hL hr hf hy,
    newtonPhysicalEdge,dite_eq_left hq]
  obtain ⟨hLoc,hInt⟩ := mass ha hcap trialProfiles j hj hq _ (zero_lt_one.trans_le hWidth₁)
    hWidth₁ x hx
  apply hInt hε
  intro p
  exact localPrice hN (by unfold trialOrderedStageBeta; positivity) hβ (hLoc p)
    (edge trialProfiles j hj hq _ (zero_lt_one.trans_le hWidth₁) ha ht hScale
      hWidth hLow hy hY hHigh p)

end QG.Scalar.Dynamics.Einstein
