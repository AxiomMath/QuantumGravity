import QG.Canonical.UpperClock
import QG.Spectral.Powers

/-! Spatial graph transfer and a centered clipped-entry bound on the fitted clock. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral Canonical Canonical.RadialDelay

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
  {d : Design c M} {V : CellReserve.Data x M ϑ}

/-- The fitted and free resolutions agree on every spatial multiplier,
including its full operator graph. -/
theorem newton_fitted_spatial_graph (C : Canonical.UpperClock.Fit d V)
    {f : Space3 → ℂ} (hf : Measurable f) (v y : x.H.E) :
    Graph (C.flat.mult fun p => f p.2) v y ↔
      Graph (x.F.charge.mult fun p => f p.2) v y := by
  let q : Four → Space3 := Prod.snd
  have hq : Measurable q := measurable_snd
  have hTransport : Transported (marginal C.flat hq).spectral
      (marginal x.F.charge hq).spectral (LinearIsometryEquiv.refl ℂ x.H.E) :=
    fun s hs u => congrArg (fun T : Op x.H => T u) (C.spatial s hs)
  exact (marginalGraph C.flat hq hf v y).symm.trans
    ((transportGraph hTransport hf v y).trans (marginalGraph x.F.charge hq hf v y))

/-- Centering the clipped fitted energy costs at most the sum of the
fitted energy error and the free spatial momentum error. -/
theorem newton_clipped_entry (C : Canonical.UpperClock.Fit d V) (a : ℝ) (P : Space3)
    (v y k : x.H.E)
    (hy : Graph (C.flat.mult fun p => ((p.1 - a : ℝ) : ℂ)) v y)
    (hk : Graph (x.F.charge.mult fun p => ((‖p.2 - P‖ : ℝ) : ℂ)) v k) :
    ∃ z, Graph (C.flat.mult fun p => ((max p.1 ‖p.2‖ - max a ‖P‖ : ℝ) : ℂ)) v z ∧
      ‖z‖ ≤ ‖y‖ + ‖k‖ := by
  let energy (p : Four) : ℂ := (p.1 - a : ℝ)
  let absEnergy (p : Four) : ℂ := (|p.1 - a| : ℝ)
  let momentum (p : Four) : ℂ := (‖p.2 - P‖ : ℝ)
  let clipped (p : Four) : ℂ := (max p.1 ‖p.2‖ - max a ‖P‖ : ℝ)
  have hEnergy : Measurable energy := by dsimp only [energy]; fun_prop
  have hAbs : Measurable absEnergy := by dsimp only [absEnergy]; fun_prop
  have hClip : Measurable clipped := by dsimp only [clipped]; fun_prop
  have hP : Measurable (fun p : Space3 => ((‖p - P‖ : ℝ) : ℂ)) := by fun_prop
  have hMomentum : Measurable momentum := hP.comp measurable_snd
  have hk' : Graph (C.flat.mult momentum) v k :=
    (newton_fitted_spatial_graph C hP v k).mpr hk
  obtain ⟨u, hu, huN⟩ := graphOfDomination hAbs hEnergy hy zero_le_one
    (Eventually.of_forall fun p => by
      simp only [absEnergy, energy, Complex.norm_real, Real.norm_eq_abs, abs_abs, one_mul, le_rfl])
  have hSum := graphAdd hAbs hMomentum hu hk'
  obtain ⟨z, hz, hzN⟩ := graphOfDomination hClip (hAbs.add hMomentum) hSum zero_le_one
    (Eventually.of_forall fun p => by
      simp only [clipped, absEnergy, momentum, Pi.add_apply, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _))]
      exact (abs_max_sub_max_le_max p.1 ‖p.2‖ a ‖P‖).trans
        (max_le (le_add_of_nonneg_right (norm_nonneg _))
          ((abs_norm_sub_norm_le _ _).trans (le_add_of_nonneg_left (abs_nonneg _)))))
  simp only [one_mul] at huN hzN
  exact ⟨z, hz, hzN.trans ((norm_add_le _ _).trans (add_le_add huN le_rfl))⟩

end QG.Scalar.Fields
