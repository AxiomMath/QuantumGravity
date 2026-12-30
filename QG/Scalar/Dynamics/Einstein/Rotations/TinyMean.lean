import QG.Scalar.Dynamics.Einstein.Rotations.TinyFree
import QG.Scalar.Dynamics.Einstein.Rotations.TinyRadial
import QG.Scalar.Fields.Energy.Contact.RelativeEntrySmallCoherent

/-! Uniform free-energy mean comparison with the ordinary tiny entrance. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral
open QG.Geometry (freeEnergy)
open private tiny_band_power from QG.Scalar.Dynamics.Einstein.Rotations.TinyRadial

set_option autoImplicit false

/-- A shifted free-energy graph difference from the ordinary coherent column
gives a uniformly small relative mean error on a narrower strength range.
The bound applies down to arbitrarily small positive strength. -/
theorem tiny_mean_of_power_difference {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {n : ℕ} (z : Fin n → Label)
    (v : ℝ → Label → ℝ → x.H.E) {η₀ : ℝ} (hη : 0 < η₀)
    (hDiff : ∃ q : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ a ∈ Submodule.span ℝ (range z), freeEnergy a = 1 →
      ∀ b : ℝ, 0 < b → b ≤ L^(η₀-1) →
      x.F.energy.graphBound 1 (v L a b - S.displacement ((L*b) • amplitude c.hbar a) S.vac)
        (C*(L*b)*(1+L*b)^q*L^(-1/2 : ℝ))) :
    ∃ η ∈ Ioo (0 : ℝ) 1, η ≤ η₀ ∧ ∀ τ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ a ∈ Submodule.span ℝ (range z), freeEnergy a = 1 →
      ∀ b : ℝ, 0 < b → b ≤ L^(η-1) → |rawMean x.F.energy (v L a b) - (L*b)^2| ≤ τ*(L*b)^2 := by
  obtain ⟨q, C, hC, hBound⟩ := hDiff
  let η := min η₀ (1 / (8*((q : ℝ)+1)))
  have hηPos : 0 < η := lt_min hη (by positivity)
  have hηProd : η * ((q : ℝ)+1) ≤ 1/8 := by
    calc
      _ ≤ (1 / (8*((q : ℝ)+1))) * ((q : ℝ)+1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  have hηCap : η ≤ 1/8 :=
    (le_mul_of_one_le_right hηPos.le (le_add_of_nonneg_left (Nat.cast_nonneg q))).trans hηProd
  have hηq : η * q ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hηPos.le).trans hηProd
  have hη₀ : η ≤ η₀ := min_le_left _ _
  refine ⟨η, ⟨hηPos, hηCap.trans_lt (by norm_num)⟩, hη₀, ?_⟩
  intro τ hτ
  let ε := min 1 (τ/3)
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hετ : ε ≤ τ/3 := min_le_right _ _
  let A := C * 2^q
  have hDecay : Tendsto (fun L : ℝ => A * L^(-(3/8 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/8)).const_mul A
  filter_upwards [eventually_ge_atTop (1 : ℝ), hBound, hDecay.eventually_le_const hε]
    with L hL hAt hSmall a ha haEnergy b hb hbη
  have hL₀ := zero_lt_one.trans_le hL
  let s := L*b
  let u := S.displacement (s • amplitude c.hbar a) S.vac
  have hs : 0 < s := mul_pos hL₀ hb
  obtain ⟨y, hy, hyN⟩ := hAt a ha haEnergy b hb
    (hbη.trans (Real.rpow_le_rpow_of_exponent_le hL (sub_le_sub_right hη₀ _)))
  change Graph (x.F.energy.power 1) (v L a b - u) y at hy
  rw [hF] at hy
  obtain ⟨d, hd, hdN⟩ := free_root_of_power_one S c.quantum hy
  have hdSmall : ‖d‖ ≤ ε*s := by
    refine hdN.trans (hyN.trans ?_)
    change C*s*(1+s)^q*L^(-1/2 : ℝ) ≤ ε*s
    calc
      _ ≤ C*s*(2^q*L^(1/8 : ℝ))*L^(-1/2 : ℝ) := by
        have hBand : (1+s)^q ≤ 2^q*L^(1/8 : ℝ) := tiny_band_power hηPos.le hL hb hbη q hηq
        gcongr
      _ = A * L^(-(3/8 : ℝ)) * s := by
        calc
          _ = A * (L^(1/8 : ℝ) * L^(-1/2 : ℝ)) * s := by dsimp only [A]; ring
          _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hSmall hs.le
  obtain ⟨q₀, hq₀, hq₀N⟩ := relativeEntry_ordinary_root c S a s
  rw [← hF] at hd hq₀
  have hNorm : ‖q₀‖ = s := (sq_eq_sq₀ (norm_nonneg _) hs.le).mp
    (by simpa only [haEnergy, mul_one] using hq₀N)
  have hRoot : Graph x.F.energy.root (v L a b) (d+q₀) := by
    change Graph x.F.energy.root u q₀ at hq₀
    have hAdd := graphMem.mpr (x.F.energy.root.graph.add_mem (graphMem.mp hd) (graphMem.mp hq₀))
    simpa only [sub_add_cancel] using hAdd
  have hMean : rawMean x.F.energy (v L a b) = ‖d+q₀‖^2 :=
    (rootMoment (freeOrbit x.F c.quantum).positive hRoot).symm
  have hNormDiff : |‖d+q₀‖ - s| ≤ ε*s := by
    rw [← hNorm]
    refine (abs_norm_sub_norm_le (d+q₀) q₀).trans ?_
    rw [add_sub_cancel_right, hNorm]
    exact hdSmall
  have hNormSum : ‖d+q₀‖ + s ≤ 3*s := by
    have hTriangle := norm_add_le d q₀
    rw [hNorm] at hTriangle
    linarith [hdSmall.trans (mul_le_of_le_one_left hs.le hε₁)]
  change |rawMean x.F.energy (v L a b) - s^2| ≤ τ*s^2
  rw [hMean, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) hs.le)]
  calc
    _ ≤ (3*s) * (ε*s) := mul_le_mul hNormSum hNormDiff (abs_nonneg _) (by positivity)
    _ = (3*ε) * s^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end QG.Scalar.Dynamics.Einstein
