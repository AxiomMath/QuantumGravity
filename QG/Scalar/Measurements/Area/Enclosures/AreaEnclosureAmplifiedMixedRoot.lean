import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedMixedLog

/-! Removal of the amplifier shift in the polarized Fock root form. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private amplifiedWeight_log from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedLogLaw
open private boundedLaw_graph from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureBoundedSpectralDerivative

variable {H : Hilbert} {hbar : ℝ}

private theorem affine_real_graph (S : Spectrum H) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) {a b : H.E} (hb : Graph (S.mult fun k => (f k : ℂ)) a b)
    (A B : ℝ) (he : ∀ᵐ k ∂S.law a, g k = A * f k + B) :
    Graph (S.mult fun k => (g k : ℂ)) a ((A : ℂ) • b + (B : ℂ) • a) := by
  have hfc := Complex.continuous_ofReal.measurable.comp hf
  let w : ℝ → ℂ := (A : ℂ) • (fun k => (f k : ℂ)) + fun _ => (B : ℂ)
  have hw : Measurable w := (hfc.const_smul _).add measurable_const
  apply (graphCongr S (Complex.continuous_ofReal.measurable.comp hg) hw ?_).mpr
    (graphAdd (hfc.const_smul _) measurable_const (graphSmul hfc hb (A : ℂ)) (graphConst S a (B : ℂ)))
  filter_upwards [he] with k hk
  simp only [w, Function.comp_apply, hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul]

private theorem root_square_graph (S : Spectrum H) {f : ℝ → ℝ} (hf : Measurable f)
    (hn : ∀ k, 0 ≤ f k) {a b z : H.E}
    (hb : Graph (S.mult fun k => (Real.sqrt (f k) : ℂ)) a b)
    (hz : Graph (S.mult fun k => (f k : ℂ)) a z) :
    Graph (S.mult fun k => (Real.sqrt (f k) : ℂ)) b z := by
  have hr : Measurable (fun k => (Real.sqrt (f k) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hf)
  apply (graphProduct hr hr hb).mpr
  have he : (fun k => (Real.sqrt (f k) : ℂ)) * (fun k => (Real.sqrt (f k) : ℂ)) =
      fun k => (f k : ℂ) := by
    funext k
    simp only [Pi.mul_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (hn k)]
  rwa [he]

private theorem positiveMomentRoot_amplifiedLog (KR : Spectrum areaEnclosureScreenHilbert)
    {a p : dialScreen} (hp : Graph (amplifiedLogSpectrum KR).operator a p) :
    Graph (KR.mult fun k => ((max 0 k : ℝ) : ℂ)) a
      ((4 : ℂ) • p + (((-(2 * Real.log 3)) : ℝ) : ℂ) • a) := by
  have hp' : Graph (KR.mult (fun k => (Real.log (amplifiedWeight k) : ℂ))) a p :=
    (marginalGraph KR (Real.measurable_log.comp amplifiedWeight_measurable) freqMeas _ _).mp hp
  simpa only [Complex.ofReal_ofNat] using
    affine_real_graph KR (f := fun k => Real.log (amplifiedWeight k)) (g := fun k => max 0 k)
      (Real.measurable_log.comp amplifiedWeight_measurable) (by fun_prop) hp'
      4 (-(2 * Real.log 3)) (ae_of_all _ fun k => by rw [amplifiedWeight_log]; ring)

/-- Bounded logarithmic support places a coherent occupation in the
maximal shifted additive root graph on its exact amplified Fock carrier. -/
theorem amplifiedOccupation_boundedAdditiveRoot (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert) (W : Spectrum H) (hW : W.nonnegative)
    (hGraph : coherentWeightGraph F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ⊆
      (W.operator.graph : Set (H.E × H.E)))
    (n m : ℕ) (a : dialScreen)
    (ha : ∀ᵐ k ∂(amplifiedLogSpectrum KR).law a, k ∈ band freq m) :
    ∃ r : H.E, Graph (amplifiedAdditiveRoot W n) (screenExpOccupation F n a) r := by
  have hlog := amplifiedOccupation_logSupport F KR W hW hGraph n m a ha
  apply boundedLaw_graph W (B := Real.sqrt (4 * (n : ℝ) * m))
    (Real.continuous_sqrt.measurable.comp (amplifiedAdditiveFrequency_measurable n))
  filter_upwards [hlog] with w hw
  simp only [Function.comp_apply, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  apply max_le (by positivity)
  have hwMax := (le_abs_self _).trans hw.2.1
  have hshift : 0 ≤ 2 * (n : ℝ) * Real.log 3 := by positivity
  linarith

set_option maxHeartbeats 1700000 in
/-- The entire mixed matrix entry equals the sum of the one-leg insertions
with the original occupation normalization. The right label has bounded
logarithmic support, and the left label uses the given maximal root graphs. -/
theorem amplifiedOccupation_boundedAdditive_pair (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert) (W : Spectrum H) (hW : W.nonnegative)
    (hGraph : coherentWeightGraph F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ⊆
      (W.operator.graph : Set (H.E × H.E)))
    (n m : ℕ) {a b ap bp : dialScreen} {ra rb : H.E}
    (ha : ∀ᵐ k ∂(amplifiedLogSpectrum KR).law a, k ∈ band freq m)
    (hap : Graph (positiveMomentRoot KR) a ap) (hbp : Graph (positiveMomentRoot KR) b bp)
    (hra : Graph (amplifiedAdditiveRoot W n) (screenExpOccupation F n a) ra)
    (hrb : Graph (amplifiedAdditiveRoot W n) (screenExpOccupation F n b) rb) :
    ⟪rb,ra⟫_ℂ = ((n : ℂ) / n.factorial) * (⟪bp,ap⟫_ℂ * ⟪b,a⟫_ℂ ^ (n-1)) := by
  obtain ⟨p,z,hp,hz,hpair⟩ := amplifiedOccupation_boundedLog_pair F KR W hW hGraph n m a ha
  have hlog := amplifiedOccupation_logSupport F KR W hW hGraph n m a ha
  have hz' := affine_real_graph W Real.measurable_log (amplifiedAdditiveFrequency_measurable n)
    hz 4 (-(2 * (n : ℝ) * Real.log 3)) (hlog.mono fun k hk => by
      rw [amplifiedAdditiveFrequency, max_eq_right (by linarith [hk.2.2])]
      ring)
  have hWalk := root_square_graph W (amplifiedAdditiveFrequency_measurable n)
    (fun _ => le_max_left _ _) hra hz'
  have hfK : Measurable (fun k : ℝ => max 0 k) := measurable_const.max measurable_id
  have hKwalk := root_square_graph KR hfK
    (fun _ => le_max_left _ _) hap (positiveMomentRoot_amplifiedLog KR hp)
  have hSymW := symmetricOfSelfAdjoint (W.real _
    (Real.continuous_sqrt.measurable.comp (amplifiedAdditiveFrequency_measurable n)))
  have hSymK := symmetricOfSelfAdjoint (KR.real _
    (Real.continuous_sqrt.measurable.comp hfK))
  have hK₁ := inner_smul_right (𝕜 := ℂ) b p (4 : ℂ)
  have hK₂ := inner_smul_right (𝕜 := ℂ) b a (((-(2 * Real.log 3)) : ℝ) : ℂ)
  rw [symmetricPair hSymW hrb hWalk, symmetricPair hSymK hbp hKwalk]
  simp only [inner_add_right, inner_smul_right, Complex.ofReal_ofNat, hK₁, hK₂,
    screenExpOccupation_inner, hpair b]
  push_cast
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ']
    push_cast
    ring

end QG.Scalar.Laboratory.Enlargement
