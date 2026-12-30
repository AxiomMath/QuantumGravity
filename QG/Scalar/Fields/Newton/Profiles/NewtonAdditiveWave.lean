import QG.Scalar.Fields.Newton.Profiles.NewtonCoordinateGraph
import QG.Scalar.Fields.Newton.Profiles.NewtonBandScaling
import QG.Spectral.Transport

/-! The first centered additive moment on the displaced and dilated wave. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Recognition Boson QG.Spectral
open private movingEnergyCore_isGraphCore from QG.Scalar.Fields.Newton.Profiles.NewtonCoordinateGraph

set_option autoImplicit false

/-- A linearly dominated additive weight has a centered wave error on the
displaced and dilated input bounded by the first incident energy graph. -/
theorem newton_additive_wave {c : Constants} {H : Hilbert} (S : Sectors H) :
    ∃ C ≥ (0 : ℝ), ∀ {κ : ℝ}, 0 < κ →
      ∀ {w : Space3 → ℝ}, Measurable w → (∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 1) v z →
      let a := (pairAmp f (weightAmp w f)).re
      let u := S.scaling L (S.displacement (L • f) v)
      ∃ y : H.E, ‖y‖ ≤ κ * (1 + C * normAmp (weightAmp (labelWeight 2) f)) / L * ‖z‖ ∧
        ∀ n, ∀ᵐ k ∂volume, S.wave n y k =
          (((∑ j, w (L • k j)) / L^2 - a : ℝ) : ℂ) • S.wave n u k := by
  obtain ⟨C, hC, hAdd⟩ := QG.Scalar.Integration.RegisteredQuiet.additive_power (c := c) S (κ := 1) zero_le_one 1
  refine ⟨C, hC, ?_⟩
  intro κ hκ w hw hW L hL f hf hfW v z hz a u
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let w₀ (k : Space3) := w k / κ
  have hw₀ : Measurable w₀ := hw.div_const κ
  have hW₀ (k : Space3) : |w₀ k| ≤ 1 * (c.hbar * ‖k‖) := by
    rw [show w₀ k = w k / κ from rfl, abs_div, abs_of_pos hκ, one_mul, div_le_iff₀ hκ, mul_comm]
    exact hW k
  let a₀ := (pairAmp f (weightAmp w₀ f)).re
  have hWA : weightAmp w₀ f = ((κ⁻¹ : ℝ) : ℂ) • weightAmp w f := by
    funext k i
    simp only [w₀, weightAmp, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, Complex.ofReal_mul]
    ring
  have ha₀ : a₀ = a / κ := by
    change (pairAmp f (weightAmp w₀ f)).re = _
    rw [hWA, pair_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, div_eq_inv_mul]
  let A := (sharpAdditiveObservable w₀ hw₀).spectral S
  let d (t : ℝ) : ℂ := ((t / L - L * a₀ : ℝ) : ℂ)
  have hd : Measurable d := ((measurable_id.div_const L).sub_const _).complex_ofReal
  have hCost : 0 ≤ 1 + C * normAmp (weightAmp (labelWeight 2) f) :=
    add_nonneg zero_le_one (mul_nonneg hC (Real.sqrt_nonneg _))
  let v' := S.displacement (L • f) v
  obtain ⟨q, hq, hqNorm⟩ := extendGraphBound
    (movingEnergyCore_isGraphCore (S.fock c.hbar).energy 1)
    (multClosed A hd) (unitaryOp (S.displacement (L • f))) hCost
    (fun x hx t ht => by
      have ht' : Graph ((S.fock c.hbar).energy.power ((1 : ℕ) : ℝ)) x t := by
        simpa only [Nat.cast_one] using ht
      obtain ⟨r, hr, hrNorm⟩ := hAdd hw₀ hW₀ hL hf hfW hx ht'
      change Graph (A.mult (fun s => d s ^ (1 : ℕ))) (S.displacement (L • f) x) r at hr
      change ‖r‖ ≤ (1 + C * normAmp (weightAmp (labelWeight 2) f)) ^ (1 : ℕ) * ‖t‖ at hrNorm
      rw [pow_one] at hrNorm
      refine ⟨r, ?_, hrNorm⟩
      change Graph (A.mult d) (S.displacement (L • f) x) r
      simpa only [pow_one] using hr) hz
  let B := sharpAdditiveObservable (fun k => w₀ (L • k)) (hw₀.comp (measurable_const_smul L))
  have hTransport : Transported A (B.spectral S) (S.scaling L) :=
    fun _ hs x => (newton_band_scaling S hw₀ hLpos hs x).symm
  let α : ℂ := ((κ / L : ℝ) : ℂ)
  have hscaled := (transportGraph hTransport (hd.const_smul α) v' (α • q)).mp (graphSmul hd hq α)
  refine ⟨S.scaling L (α • q), ?_, ?_⟩
  · rw [(S.scaling L).norm_map, norm_smul]
    have hα : ‖α‖ = κ / L := by
      rw [show α = ((κ / L : ℝ) : ℂ) from rfl, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hκ.le hLpos.le)]
    rw [hα]
    calc
      _ ≤ (κ / L) * ((1 + C * normAmp (weightAmp (labelWeight 2) f)) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hqNorm (div_nonneg hκ.le hLpos.le)
      _ = _ := by ring
  · intro n
    filter_upwards [(B.spectral_graph S (hd.const_smul α) u (S.scaling L (α • q))).mp hscaled n]
      with k hk
    change S.wave n (S.scaling L (α • q)) k =
      (α * d (∑ j, w₀ (L • k j))) • S.wave n u k at hk
    have hSum : (∑ j, w₀ (L • k j)) = (∑ j, w (L • k j)) / κ :=
      (Finset.sum_div Finset.univ (fun j : Fin n => w (L • k j)) κ).symm
    have hSymbol : α * d (∑ j, w₀ (L • k j)) =
        (((∑ j, w (L • k j)) / L^2 - a : ℝ) : ℂ) := by
      rw [hSum]
      dsimp only [α, d]
      rw [ha₀, ← Complex.ofReal_mul]
      congr 1
      field_simp [hκ.ne', hLpos.ne']
    rwa [hSymbol] at hk

end QG.Scalar.Fields
