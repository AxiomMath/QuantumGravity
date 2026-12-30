import QG.Scalar.Measurements.Area.Modular.AreaCommutantIntegral

/-! Replace the actual dual orbit on its two required columns using the common CCR phase. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Recognition QG.Boson
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c}

private theorem areaOrdinaryWeyl_mul {H : Hilbert} {ℏ : ℝ} (F : Fock H ℏ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (u : H.E) :
    F.D f (F.D g u) = ordinaryPhase f g • F.D (f + g) u := by
  have h : unitaryOp (F.D f) * unitaryOp (F.D g) =
      ordinaryPhase f g • unitaryOp (F.D (f + g)) := by
    apply ContinuousLinearMap.ext_on F.total
    rintro _ ⟨b, hb, rfl⟩
    change F.D f (F.D g (F.expVec b)) =
      ordinaryPhase f g • F.D (f + g) (F.expVec b)
    rw [F.ordinary _ _ hg hb, map_smul, F.ordinary _ _ hf (amplitude_add hg hb),
      F.ordinary _ _ (amplitude_add hf hg) hb, smul_smul, smul_smul]
    change (shiftCoeff g b * shiftCoeff f (g + b)) • F.expVec (f + (g + b)) =
      (ordinaryPhase f g * shiftCoeff (f + g) b) • F.expVec (f + g + b)
    rw [shift_coeff_product hf hg hb, add_assoc]
  exact DFunLike.congr_fun h u

/-- The ordinary Fock displacement expressed through the field
identification. In the cut coordinates take the identity isometry. -/
def areaOrdinaryWeyl (U : Unitary x.H x.H) (f : Amp) : Unitary x.H x.H :=
  conjugate U (x.F.D f)

private theorem areaOrdinaryWeyl_carried_mul (U : Unitary x.H x.H)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (u : x.H.E) :
    areaOrdinaryWeyl (x := x) U f (areaOrdinaryWeyl (x := x) U g u) =
      ordinaryPhase f g • areaOrdinaryWeyl (x := x) U (f+g) u := by
  obtain ⟨v, rfl⟩ := U.surjective u
  simp only [areaOrdinaryWeyl, conjugate_apply, areaOrdinaryWeyl_mul x.F hf hg, map_smul]

private theorem areaWeyl_zero (W : Amp → Unitary x.H x.H)
    (hW : ∀ {f g}, Amplitude f → Amplitude g → ∀ u : x.H.E,
      W f (W g u) = ordinaryPhase f g • W (f + g) u) (u : x.H.E) :
    W 0 u = u := by
  apply (W 0).injective
  simpa [ordinaryPhase, pairAmp] using hW zero_amplitude zero_amplitude u

private theorem areaWeyl_inverse (W : Amp → Unitary x.H x.H)
    (hW : ∀ {f g}, Amplitude f → Amplitude g → ∀ u : x.H.E,
      W f (W g u) = ordinaryPhase f g • W (f + g) u) {f : Amp} (hf : Amplitude f) :
    (W f).symm = W (-f) := by
  ext u
  apply (W f).injective
  rw [LinearIsometryEquiv.apply_symm_apply, hW hf (amplitude_neg hf), add_neg_cancel,
    areaWeyl_zero W hW, real_phase, one_smul]
  simp [pairAmp]

/-- No new two-Weyl approximation is needed on the actual translated
ground. Both orders have precisely the same unimodular phase. -/
theorem areaWeyl_two_column_error (w : Field x) (U : Unitary x.H x.H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    ‖w.W f (w.W g x.o) - areaOrdinaryWeyl (x := x) U f (areaOrdinaryWeyl (x := x) U g x.o)‖ =
      ‖w.W (f + g) x.o - areaOrdinaryWeyl (x := x) U (f + g) x.o‖ := by
  rw [fixed_mark_weyl w hf hg, areaOrdinaryWeyl_carried_mul (x := x) U hf hg, ← smul_sub, norm_smul,
    ordinaryPhase, neg_mul, ← mul_neg, ← Complex.ofReal_neg,
    Complex.norm_exp_I_mul_ofReal, one_mul]

/-- The adjoint orbit applied to the displaced vector uses the difference
label, with the exact physical and ordinary displaced columns. -/
theorem areaWeyl_adjoint_column_error (w : Field x) (U : Unitary x.H x.H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    ‖(w.W f).symm (w.W g x.o) - (areaOrdinaryWeyl (x := x) U f).symm (areaOrdinaryWeyl (x := x) U g x.o)‖ =
      ‖w.W (-f + g) x.o - areaOrdinaryWeyl (x := x) U (-f + g) x.o‖ := by
  rw [areaWeyl_inverse w.W (fun hf hg => fixed_mark_weyl w hf hg) hf,
    areaWeyl_inverse (areaOrdinaryWeyl (x := x) U) (fun hf hg => areaOrdinaryWeyl_carried_mul (x := x) U hf hg) hf]
  exact areaWeyl_two_column_error w U (amplitude_neg hf) hg

open private areaWeightedOrbit_integrable from QG.Scalar.Measurements.Area.Modular.AreaCommutantIntegral

private theorem areaOrbit_integral_sub_le {H : Hilbert} (U V : ℝ → Unitary H H)
    (k : ℝ → ℂ) (hk : Integrable k volume) (u v : H.E)
    (hU : AEStronglyMeasurable (fun t => U t u) volume)
    (hV : AEStronglyMeasurable (fun t => V t v) volume) :
    ‖(∫ t, k t • U t u) - ∫ t, k t • V t v‖ ≤ ∫ t, ‖k t‖ * ‖U t u - V t v‖ := by
  rw [← integral_sub (areaWeightedOrbit_integrable U hk u hU)
    (areaWeightedOrbit_integrable V hk v hV)]
  simpa only [← smul_sub, norm_smul] using
    (norm_integral_le_integral_norm (fun t => k t • (U t u - V t v)))

/-- The dual trial error on the vacuum is controlled by its weighted
single-Weyl vacuum errors for the genuine physical and Fock actions. -/
theorem areaWeylTrial_column_error (w : Field x) (U : Unitary x.H x.H) (f : ℝ → Amp) (k : ℝ → ℂ)
    (hk : Integrable k volume)
    (hW : ∀ u : x.H.E, AEStronglyMeasurable (fun t => w.W (f t) u) volume)
    (hD : ∀ u : x.H.E, AEStronglyMeasurable (fun t => areaOrdinaryWeyl (x := x) U (f t) u) volume) :
    ‖areaWeightedOrbit (fun t => w.W (f t)) hW k hk x.o -
      areaWeightedOrbit (fun t => areaOrdinaryWeyl (x := x) U (f t)) hD k hk x.o‖ ≤
      ∫ t, ‖k t‖ * ‖w.W (f t) x.o - areaOrdinaryWeyl (x := x) U (f t) x.o‖ :=
  areaOrbit_integral_sub_le _ _ k hk x.o x.o (hW _) (hD _)

/-- The same bound for the adjoint trial evaluated on the two displaced
vacuum columns. It keeps the exact combination `-f(t)+g` on both sides. -/
theorem areaWeylTrial_adjoint_column_error (w : Field x) (U : Unitary x.H x.H) (f : ℝ → Amp) (k : ℝ → ℂ)
    (hk : Integrable k volume) (hf : ∀ t, Amplitude (f t)) {g : Amp} (hg : Amplitude g)
    (hW : ∀ u : x.H.E, AEStronglyMeasurable (fun t => w.W (f t) u) volume)
    (hD : ∀ u : x.H.E, AEStronglyMeasurable (fun t => areaOrdinaryWeyl (x := x) U (f t) u) volume)
    (hWa : AEStronglyMeasurable (fun t => (w.W (f t)).symm (w.W g x.o)) volume)
    (hDa : AEStronglyMeasurable (fun t => (areaOrdinaryWeyl (x := x) U (f t)).symm (areaOrdinaryWeyl (x := x) U g x.o)) volume) :
    ‖(areaWeightedOrbit (fun t => w.W (f t)) hW k hk).adjoint (w.W g x.o) -
      (areaWeightedOrbit (fun t => areaOrdinaryWeyl (x := x) U (f t)) hD k hk).adjoint (areaOrdinaryWeyl (x := x) U g x.o)‖ ≤
      ∫ t, ‖k t‖ * ‖w.W (-f t + g) x.o - areaOrdinaryWeyl (x := x) U (-f t + g) x.o‖ := by
  have hc : Integrable (fun t => conj (k t)) volume :=
    hk.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hk.aestronglyMeasurable)
      (ae_of_all _ fun t => by simp)
  rw [areaWeightedOrbit_adjoint_apply _ _ k hk _ hWa,
    areaWeightedOrbit_adjoint_apply _ _ k hk _ hDa]
  simpa only [Complex.norm_conj, areaWeyl_adjoint_column_error w U (hf _) hg] using
    areaOrbit_integral_sub_le (fun t => (w.W (f t)).symm) (fun t => (areaOrdinaryWeyl (x := x) U (f t)).symm)
      (fun t => conj (k t)) hc (w.W g x.o) (areaOrdinaryWeyl (x := x) U g x.o) hWa hDa

end QG.Scalar.Laboratory
