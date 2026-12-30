import QG.ScalarModel.LabGeometry

/-! Volume III · Use the Lebesgue densities of the periodic Fourier representation,
including on the zero mode. Long-range solved potentials need only their transform to be
integrable. -/

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Canonical
open QG.ScalarModel

def auxModeWeight (s : ℕ) (l : ℤ) (k : Space3) : ℝ :=
  (Real.sqrt (1 + (l : ℝ) ^ 2) * bracket k) ^ s

def auxModeMultiplier (Q : ℝ) (i : Axis) (l : ℤ) (k : Space3) : ℂ :=
  Complex.I * (k i + Q * (l : ℝ) * kr i 2 : ℝ)

def auxModeCost (s : ℕ) (Q : ℝ) (b : ℤ → Space3 → ℂ) : ℝ≥0∞ :=
  ∑' l : ℤ,
    let value := fun k => (auxModeWeight s l k : ℂ) * b l k
    eLpNorm value 1 volume + ∑ i : Axis,
      let derivative := fun k => auxModeMultiplier Q i l k * value k
      eLpNorm derivative 1 volume + eLpNorm derivative 2 volume

def auxFourierNormalization : ℝ := (2 * Real.pi) ^ (-3 / 2 : ℝ)

def auxFourierMode (Q : ℝ) (b : ℤ → Space3 → ℂ) (t : ℝ) (x : Space3) (l : ℤ) : ℂ :=
  ∫ k : Space3, cis ((l : ℝ) * (t + Q * x 2) + ⟪k, x⟫_ℝ) * b l k

/-- The Fourier densities reconstruct the real auxiliary field at every phase
and position. The unweighted integral of the norm is summable over the modes. -/
structure AuxModeRepresents (Q : ℝ) (b : ℤ → Space3 → ℂ) (f : ℝ → Function3) : Prop where
  measurable (l : ℤ) : AEStronglyMeasurable (b l) volume
  conjugateSymmetry (l : ℤ) : ∀ᵐ k ∂volume, b (-l) (-k) = star (b l k)
  finiteIntegral (l : ℤ) : HasFiniteIntegral (b l) volume
  summable : Summable (fun l : ℤ => ∫ k : Space3, ‖b l k‖)
  reconstruction (t : ℝ) (x : Space3) :
    (f t x : ℂ) = (auxFourierNormalization : ℂ) * ∑' l : ℤ, auxFourierMode Q b t x l

def auxPrice (Q : ℝ) (s : ℕ) (A : ℝ → Aux) (δ : ℝ) : Prop :=
  ∀ j < 8, ∃ f : ℝ → Function3, (∀ t, (auxFields (A t))[j]? = some (f t)) ∧
    ∃ b : ℤ → Space3 → ℂ, AuxModeRepresents Q b f ∧ auxModeCost s Q b ≤ ENNReal.ofReal δ

private theorem one_le_auxModeWeight (s : ℕ) (l : ℤ) (k : Space3) :
    1 ≤ auxModeWeight s l k := by
  have hsqrt (r : ℝ) : 1 ≤ Real.sqrt (1 + r ^ 2) := by
    have hr : (1 : ℝ) ≤ 1 + r ^ 2 := le_add_of_nonneg_right (sq_nonneg r)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hr
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (hsqrt (l : ℝ)) (hsqrt ‖k‖))

theorem AuxModeRepresents.pointwise_bound {Q δ : ℝ} {s : ℕ} {b : ℤ → Space3 → ℂ}
    {f : ℝ → Function3} (h : AuxModeRepresents Q b f) (hcost : auxModeCost s Q b ≤ ENNReal.ofReal δ)
    (t : ℝ) (x : Space3) : |f t x| ≤ auxFourierNormalization * max δ 0 := by
  have hMass (l : ℤ) :
      ENNReal.ofReal (∫ k : Space3, ‖b l k‖) = eLpNorm (b l) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_enorm (h.measurable l),
      ofReal_integral_norm_eq_lintegral_enorm ⟨h.measurable l, h.finiteIntegral l⟩]
  have hMassCost : (∑' l : ℤ, eLpNorm (b l) 1 volume) ≤ auxModeCost s Q b := by
    apply ENNReal.tsum_le_tsum
    intro l
    have hle : eLpNorm (b l) 1 volume ≤
        eLpNorm (fun k => (auxModeWeight s l k : ℂ) * b l k) 1 volume := by
      apply eLpNorm_mono (h.measurable l)
      intro k
      have hw := one_le_auxModeWeight s l k
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hw)]
      exact le_mul_of_one_le_left (norm_nonneg _) hw
    exact hle.trans (le_add_of_nonneg_right bot_le)
  have hMassSum : (∑' l : ℤ, ∫ k : Space3, ‖b l k‖) ≤ max δ 0 := by
    have hbound : ENNReal.ofReal (∑' l : ℤ, ∫ k : Space3, ‖b l k‖) ≤ ENNReal.ofReal δ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) h.summable]
      simpa only [hMass] using hMassCost.trans hcost
    have hnonneg : 0 ≤ ∑' l : ℤ, ∫ k : Space3, ‖b l k‖ :=
      tsum_nonneg fun _ => integral_nonneg fun _ => norm_nonneg _
    simpa only [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_ofReal'] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  have hMode (l : ℤ) : ‖auxFourierMode Q b t x l‖ ≤ ∫ k : Space3, ‖b l k‖ := by
    unfold auxFourierMode
    apply (norm_integral_le_integral_norm _).trans
    simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, le_refl]
  have hModeSum : Summable (fun l => ‖auxFourierMode Q b t x l‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hMode h.summable
  have hFourierBound : ‖∑' l, auxFourierMode Q b t x l‖ ≤ max δ 0 :=
    (norm_tsum_le_tsum_norm hModeSum).trans ((hModeSum.tsum_le_tsum hMode h.summable).trans hMassSum)
  have hNormalization : 0 ≤ auxFourierNormalization := by
    unfold auxFourierNormalization
    positivity
  calc
    |f t x| = ‖(f t x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = auxFourierNormalization * ‖∑' l, auxFourierMode Q b t x l‖ := by
      rw [h.reconstruction t x, norm_mul, Complex.norm_real, Real.norm_of_nonneg hNormalization]
    _ ≤ auxFourierNormalization * max δ 0 := mul_le_mul_of_nonneg_left hFourierBound hNormalization

/-- Every actual entry of the auxiliary tuple obeys the same pointwise price
bound. -/
theorem auxPrice_component_bound {Q δ : ℝ} {s : ℕ} {A : ℝ → Aux}
    (h : auxPrice Q s A δ) {j : ℕ} {t : ℝ} {g : Function3}
    (hg : (auxFields (A t))[j]? = some g) (x : Space3) :
    |g x| ≤ auxFourierNormalization * max δ 0 := by
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hg
  have hj' : j < 8 := by simpa [auxFields] using hj
  obtain ⟨f, hf, b, hRep, hCost⟩ := h j hj'
  have hfg : f t = g := Option.some.inj ((hf t).symm.trans hg)
  rw [← hfg]
  exact hRep.pointwise_bound hCost t x

end QG.Canonical
