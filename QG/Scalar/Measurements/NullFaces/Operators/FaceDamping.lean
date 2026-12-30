import QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence
import QG.Witness.SpectralStock

/-! Finite-register tail estimates on the original incident marginal. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Integration QG.Scalar.Records

variable {H : Hilbert}

private def faceDampSymbol (s : ℝ) (e : ℝ) : ℂ := ↑(Real.exp (-s * max e 0))

/-- The free energy damping on the actual spectral resolution. -/
def faceDamping (A : Spectrum H) (s : ℝ) : Op H := A.bounded (faceDampSymbol s)

private theorem faceDampSymbol_bb {s : ℝ} (hs : 0 ≤ s) :
    IsBoundedBorel (faceDampSymbol s) := by
  refine ⟨by unfold faceDampSymbol; fun_prop, 1, fun e => ?_⟩
  rw [faceDampSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (le_max_right _ _)

private theorem bounded_diff_one (A : Spectrum H) {f : ℝ → ℂ}
    (hf : IsBoundedBorel f) : A.bounded (1 - f) = 1 - A.bounded f := by
  have hdiff : IsBoundedBorel (1 - f) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ f]
    exact bbAdd bbOne (bbSmul (-1) hf)
  apply operatorDiag
  intro v
  let := A.finite v
  rw [boundedDiag A hdiff, sub_apply, inner_sub_right, one_apply_eq_self, boundedDiag A hf]
  change (∫ x, (1 : ℝ → ℂ) x - f x ∂A.law v) = _
  rw [integral_sub (bbInt _ bbOne) (bbInt _ hf), ← boundedDiag A bbOne, boundedOne A v]

/-- Damping changes the total squared column mass by at most its time
times the original free-energy mean, even for a mixed incident stock. -/
theorem faceDamping_complement_mass (A : Spectrum H) (ρ : State H) {s E : ℝ}
    (hs : 0 ≤ s) (hE : MeanBound ρ A E) :
    promisedStockEnergy ρ (1 - faceDamping A s) ≤ s * E := by
  let f := faceDampSymbol s
  let g : ℝ → ℂ := 1 - f
  let q : ℝ → ℝ := fun e => 1 - Real.exp (-s * max e 0)
  have hf : IsBoundedBorel f := faceDampSymbol_bb hs
  have hg : IsBoundedBorel g := by
    dsimp [g]
    rw [sub_eq_add_neg, ← neg_one_smul ℂ f]
    exact bbAdd bbOne (bbSmul (-1) hf)
  have hq : star g * g = fun e => ((q e ^ 2 : ℝ) : ℂ) := by
    funext e
    change conj (1 - (Real.exp (-s * max e 0) : ℂ)) *
      (1 - (Real.exp (-s * max e 0) : ℂ)) = _
    simp only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.conj_ofReal, q,
      ← Complex.ofReal_mul, _root_.sq]
  have hq₀ (e : ℝ) : 0 ≤ q e := by
    dsimp [q]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hs) (le_max_right _ _)))
  have hq₁ (e : ℝ) : q e ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have hqBound (e : ℝ) : q e ^ 2 ≤ s * max e 0 := by
    calc
      _ ≤ q e := by rw [_root_.sq]; exact mul_le_of_le_one_right (hq₀ e) (hq₁ e)
      _ ≤ _ := by dsimp [q]; linarith [Real.add_one_le_exp (-s * max e 0)]
  have hInt : Integrable (fun e => q e ^ 2) (stateLaw ρ A) := by
    have h := bbInt (stateLaw ρ A) (bbMul (bbStar hg) hg)
    rw [hq] at h
    exact h.re
  have hRead : ENNReal.ofReal (promisedStockEnergy ρ (1 - faceDamping A s)) =
      ∫⁻ e, ENNReal.ofReal (q e ^ 2) ∂stateLaw ρ A := by
    change ENNReal.ofReal (promisedStockEnergy ρ (1 - A.bounded f)) = _
    rw [← bounded_diff_one A hf, promisedStockEnergy_eq_read, boundedAdj A hg]
    change ENNReal.ofReal (ρ.read ((A.bounded (star g)).comp (A.bounded g))).re = _
    have hMul : (A.bounded (star g)).comp (A.bounded g) = A.bounded (star g * g) :=
      ContinuousLinearMap.ext (boundedMul A (bbStar hg) hg)
    rw [hMul, readSpectral ρ A (bbMul (bbStar hg) hg), hq, integral_complex_ofReal,
      Complex.ofReal_re, ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _)]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hs hE.2)).mp
  rw [hRead, ENNReal.ofReal_mul hs]
  calc
    _ ≤ ∫⁻ e, ENNReal.ofReal s * ENNReal.ofReal e ∂stateLaw ρ A := by
      apply lintegral_mono
      intro e
      have he : ENNReal.ofReal (max e 0) = ENNReal.ofReal e := by simp
      simpa only [ENNReal.ofReal_mul hs, he] using ENNReal.ofReal_le_ofReal (hqBound e)
    _ ≤ _ := by
      rw [lintegral_const_mul _ ENNReal.measurable_ofReal, ← trueMean]
      exact mul_le_mul_of_nonneg_left hE.1 zero_le

/-- The spectral projection onto energies at most `R` discards at most
`E / R` of the original field stock. -/
theorem faceEnergyCut_complement_mass (A : Spectrum H) (ρ : State H) {R E : ℝ}
    (hR : 0 < R) (hE : MeanBound ρ A E) :
    promisedStockEnergy ρ (1 - A.P (Set.Iic R)) ≤ E / R := by
  let U := Set.Ioi R
  have hU : MeasurableSet U := measurableSet_Ioi
  have hP : IsStarProjection (A.P U) := by
    refine ⟨?_, A.symm _ hU⟩
    change A.P U * A.P U = A.P U
    simpa only [Set.inter_self] using (A.inter U U hU hU).symm
  have hInd : (1 : ℝ → ℂ) - ind U = ind (Set.Iic R) := by
    funext x
    by_cases hx : R < x
    · simp [ind, U, hx, not_le.mpr hx]
    · simp [ind, U, hx, le_of_not_gt hx]
  have hCut : 1 - A.P U = A.P (Set.Iic R) := by
    rw [← boundedInd A hU, ← bounded_diff_one A (indBB hU), hInd,
      boundedInd A measurableSet_Iic]
  have hMass : promisedStockEnergy ρ (1 - A.P (Set.Iic R)) = (stateLaw ρ A).real U := by
    rw [← hCut, sub_sub_cancel, promisedStockEnergy_eq_read, hP.isSelfAdjoint.adjoint_eq]
    change (ρ.read (A.P U * A.P U)).re = _
    rw [hP.isIdempotentElem.eq, readProjection ρ A hU, Complex.ofReal_re]
  let μ := stateLaw ρ A
  have hMarkov : ENNReal.ofReal R * μ U ≤ ENNReal.ofReal E := calc
    _ ≤ ENNReal.ofReal R * μ {x : ℝ | ENNReal.ofReal R ≤ ENNReal.ofReal x} :=
      mul_le_mul_of_nonneg_left (measure_mono (fun x hx => ENNReal.ofReal_le_ofReal hx.le)) zero_le
    _ ≤ ∫⁻ x, ENNReal.ofReal x ∂μ := mul_meas_ge_le_lintegral ENNReal.measurable_ofReal _
    _ ≤ _ := by rw [← trueMean]; exact hE.1
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal hE.2] at hReal
  rw [hMass, measureReal_def, le_div_iff₀ hR, mul_comm]
  exact hReal

set_option maxHeartbeats 600000 in
theorem faceTail_split {n : ℕ} (I : Iso (Dits n) H) (ρ : State H) (D : Op H) :
    promisedStockEnergy ρ (1 - projector I) ≤
      2 * (promisedStockEnergy ρ ((1 - projector I) * D) + promisedStockEnergy ρ (1 - D)) := by
  let Q := 1 - projector I
  let p : Idle H ℕ := ⟨ρ.vec, memℓp_gen (by simpa using ρ.trace_one.summable)⟩
  have hSq (T : Op H) : promisedStockEnergy ρ T = ‖amplify ℕ T p‖ ^ 2 :=
    (idleSquare (amplify ℕ T p)).tsum_eq
  have hsplit : amplify ℕ Q p = amplify ℕ (Q * D) p + amplify ℕ Q (amplify ℕ (1 - D) p) := by
    apply lp.ext
    funext j
    change Q (p j) = Q (D (p j)) + Q (p j - D (p j))
    rw [← map_add, add_sub_cancel]
  have hQ : ‖Q‖ ≤ 1 := (projector_star I).one_sub.norm_le _
  have hnorm : ‖amplify ℕ Q p‖ ≤ ‖amplify ℕ (Q * D) p‖ + ‖amplify ℕ (1 - D) p‖ := by
    let u := amplify ℕ (Q * D) p
    let v := amplify ℕ (1 - D) p
    have hQ' : ‖amplify ℕ Q‖ ≤ 1 := (amplifyBound ℕ Q).trans hQ
    have hContract : ‖amplify ℕ Q v‖ ≤ ‖v‖ := by
      simpa only [one_mul] using (amplify ℕ Q).le_of_opNorm_le hQ' v
    rw [hsplit]
    change ‖u + amplify ℕ Q v‖ ≤ ‖u‖ + ‖v‖
    exact (norm_add_le u (amplify ℕ Q v)).trans (add_le_add le_rfl hContract)
  change promisedStockEnergy ρ Q ≤ _
  simp only [hSq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by
    let a := ‖amplify ℕ (Q * D) p‖
    let b := ‖amplify ℕ (1 - D) p‖
    change (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)
    nlinarith only [sq_nonneg (a - b)])

/-- A nonzero finite-dimensional subspace is a register with its own
orthogonal projection as the cutoff. -/
theorem faceRegister_of_finite_subspace (K : Submodule ℂ H.E)
    [FiniteDimensional ℂ K] [Nontrivial K] :
    ∃ (_ : Nonempty (Fin (Module.finrank ℂ K))) (I : Iso (Dits (Module.finrank ℂ K)) H),
      projector I = K.starProjection := by
  let coordinates := (stdOrthonormalBasis ℂ K).repr.symm
  let I : Iso (Dits (Module.finrank ℂ K)) H := K.subtypeₗᵢ.comp coordinates.toLinearIsometry
  refine ⟨⟨⟨0, Module.finrank_pos⟩⟩, I, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change I (I.toContinuousLinearMap.adjoint v) = K.starProjection v
  symm
  apply K.eq_starProjection_of_mem_of_inner_eq_zero (coordinates _).property
  intro u hu
  obtain ⟨a, ha⟩ := coordinates.surjective (⟨u, hu⟩ : K)
  have hIa : I a = u := congrArg Subtype.val ha
  change ⟪v - I (I.toContinuousLinearMap.adjoint v), u⟫_ℂ = 0
  have hAdj : ⟪I.toContinuousLinearMap.adjoint v, a⟫_ℂ = ⟪v, I a⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_left I.toContinuousLinearMap a v
  rw [← hIa, inner_sub_left, ← hAdj, I.inner_map_map, sub_self]

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}
  {H₀ : QG.ScalarModel.Null.Harmonics} {positive : Bool}

open QG.Canonical.Null

/-- A finite-register localization estimate on energy-damped states with
the exact exterior vacuum supplies uniform tightness on the promise.
The cutoff is chosen before the scale and before the incident state. -/
theorem faceInputTightness_of_damped_localization (w : Field x) (J : Inverse H₀ D positive C)
    (W : ℝ)
    (hLoc : ∀ η > (0 : ℝ), ∃ s > (0 : ℝ), s * (c.hbar * W / b) ≤ η ∧
      ∃ (n : ℕ) (_ : Nonempty (Fin n)) (I : Iso (Dits n) x.H), ∀ᶠ L in atTop,
        ∀ ρ ∈ Promise w J L W,
          promisedStockEnergy ρ ((1 - projector I) * faceDamping x.F.energy s) ≤ η) :
    FaceInputTightness w J W := by
  intro τ hτ
  obtain ⟨s, hs, hsmall, n, hn, I, hI⟩ := hLoc (τ / 4) (by positivity)
  refine ⟨n, hn, I, ?_⟩
  filter_upwards [hI] with L hL ρ hρ
  exact (faceTail_split I ρ (faceDamping x.F.energy s)).trans (by
    linarith [hL ρ hρ, (faceDamping_complement_mass x.F.energy ρ hs.le hρ.1).trans hsmall])

/-- The analogous criterion for the hard free-energy compression used in
Volume III. It uses the actual canonical incident spectral law. -/
theorem faceInputTightness_of_energy_cut_localization (w : Field x) (J : Inverse H₀ D positive C)
    (W : ℝ)
    (hLoc : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), (c.hbar * W / b) / R ≤ η ∧
      ∃ (n : ℕ) (_ : Nonempty (Fin n)) (I : Iso (Dits n) x.H), ∀ᶠ L in atTop,
        ∀ ρ ∈ Promise w J L W,
          promisedStockEnergy ρ ((1 - projector I) * x.F.energy.P (Set.Iic R)) ≤ η) :
    FaceInputTightness w J W := by
  intro τ hτ
  obtain ⟨R, hR, hsmall, n, hn, I, hI⟩ := hLoc (τ / 4) (by positivity)
  refine ⟨n, hn, I, ?_⟩
  filter_upwards [hI] with L hL ρ hρ
  exact (faceTail_split I ρ (x.F.energy.P (Set.Iic R))).trans (by
    linarith [hL ρ hρ, (faceEnergyCut_complement_mass x.F.energy ρ hR hρ.1).trans hsmall])

end QG.Scalar.Laboratory
