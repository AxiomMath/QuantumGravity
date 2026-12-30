import QG.Scalar.Geometry.Normalization.PriorGaussianShearRay
import QG.Scalar.Geometry.Normalization.CalibrationStoneMoments
import QG.Scalar.Geometry.Normalization.CalibrationWeylLaws

/-! The full physical generator has an integrable spectrum on the
centered finite prior, with the Wick contraction as its exact mean. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration Recognition PriorGaussian

variable {c : Constants} {x : Realized c} {p : Prior} {n : ℕ} {S : Tangent}

set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000

theorem calibration_centeredPhysicalMean (w : Field x) (E : Shear c) (F : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = E.boundary F b) (D : Difference p n S)
    (ρ : State x.H) {L : ℝ} (hL : 0 < L)
    (hρ : ∀ f, Amplitude f → ρ.read (unitaryOp (x.F.D (dilate L f))) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    {f : Amp} (hf : Amplitude f) :
    let μ := QG.Witness.stateLaw (calibrationTransport x.J ρ) (w.Φ (dilate L f))
    let d := shift (dilate L f)
    MemLp id 2 μ ∧
      (∫ z, z ∂μ) =
        -(∑ l, D.weight l * (E.form d).B (shift (dilate L (D.dir l)))
          (shift (dilate L (D.dir l)))) / c.hbar := by
  intro μ d
  let g := dilate L f
  let A := w.freeΦ g
  let C := w.Φ g
  let σ := calibrationTransport x.J ρ
  let U (t : ℝ) := F.displacement (t • g)
  let V (t : ℝ) := (E.form (t • d)).action F b (-1 / c.hbar)
  let W (t : ℝ) := w.W (t • g)
  let m := ∑ l, D.weight l * (E.form d).B (shift (dilate L (D.dir l))) (shift (dilate L (D.dir l)))
  let r := -1 / c.hbar
  let K := wickSecondBudget (E.form d) b (whiteCovarianceBound D L)
  have hg : Amplitude g := dilate_valid hL hf
  have hd : x.F.D = F.displacement := by unfold Realized.F; rw [hx]; rfl
  have hρ' (u : Amp) (hu : Amplitude u) :
      ρ.read (unitaryOp (F.displacement (dilate L u))) =
        Complex.exp (-(gaussian p n S u / 2 : ℝ) : ℂ) := by
    rw [← hd]
    exact hρ u hu
  have hUstone : Stone A U := by simpa only [U, ← hd] using w.ordinary g hg
  have hWstone : Stone C W := w.physical g hg
  have hW (t : ℝ) (v : x.H.E) : W t (x.J v) = x.J (U t (V t v)) := by
    have ht : Amplitude (t • g) := amplitude_smul (t : ℂ) hg
    dsimp only [W, U, V]
    have hshift : shift (t • g) = t • d := shift_smul t hg
    rw [Fields.field_action x E F b hx w ht, Shear.W_apply, hshift]
    rfl
  have hRead (t : ℝ) : σ.read (unitaryOp (W t)) = ρ.read (unitaryOp ((V t).trans (U t))) := by
    apply tsum_congr
    intro j
    change ⟪x.J (ρ.vec j), W t (x.J (ρ.vec j))⟫_ℂ = ⟪ρ.vec j, U t (V t (ρ.vec j))⟫_ℂ
    rw [hW, x.J.inner_map_map]
  let ν := QG.Witness.stateLaw ρ A
  have hn : ν = gaussianReal 0 (gaussian p n S f).toNNReal :=
    ordinary_law_of_prior_characteristic w D ρ hL hρ hf
  have hOrdLp : MemLp id 2 ν := by rw [hn]; exact memLp_id_gaussianReal 2
  have hOrdMean : ∫ z, z ∂ν = 0 := by rw [hn, integral_id_gaussianReal]
  let e := ∫ z, z ^ 2 ∂ν
  have hUinc (t : ℝ) : (∑' j, ‖U t (ρ.vec j) - ρ.vec j‖ ^ 2) ≤ e * t ^ 2 := by
    simp_rw [hUstone.1 t]
    rw [mul_comm e]
    exact state_wave_increment ρ A measurable_id hOrdLp t
  have hVinc {t : ℝ} (ht : |t| ≤ 1) :
      (∑' j, ‖V t (ρ.vec j) - ρ.vec j‖ ^ 2) ≤ r ^ 2 * K * t ^ 2 :=
    (white_prior_shearRay E F D ρ hL b hρ' d r ht).1
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 := by
    filter_upwards [continuous_abs.continuousAt (x := (0 : ℝ)).tendsto.eventually
      (gt_mem_nhds (show |(0 : ℝ)| < 1 from by norm_num))] with t ht
    exact ht.le
  have hμLp : MemLp id 2 μ := by
    apply memLp_id_of_freq
    apply state_stone_memLp C σ W hWstone (C := 2 * (e + r ^ 2 * K))
    filter_upwards [hsmall] with t ht
    change (∑' j, ‖W t (x.J (ρ.vec j)) - x.J (ρ.vec j)‖ ^ 2) ≤ _
    simp_rw [hW, ← map_sub, x.J.norm_map]
    refine (unitary_product_increment ρ (U t) (V t)).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add (hUinc t) (hVinc ht)) (by norm_num)).trans_eq
      (by ring)
  have hUderiv : HasDerivAt (fun t => ρ.read (unitaryOp (U t))) 0 0 := by
    have h := state_stone_readDerivative A ρ U hUstone hOrdLp
    change HasDerivAt _ (Complex.I * ((∫ z, z ∂ν : ℝ) : ℂ)) 0 at h
    simpa only [hOrdMean, Complex.ofReal_zero, mul_zero] using h
  have hVderiv : HasDerivAt (fun t => ρ.read (unitaryOp (V t))) (Complex.I * (r * m : ℝ)) 0 := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
    have hs := (ht.const_mul (Complex.I * (r * m : ℝ))).const_add (1 : ℂ)
    rw [mul_one] at hs
    refine weak_taylor (C := 2 * r ^ 2 * K + |r * (E.form d).r|) hs ?_
    filter_upwards [hsmall] with t ht
    rw [sub_add_eq_sub_sub]
    exact (white_prior_shearRay E F D ρ hL b hρ' d r ht).2
  have hSum := (hUderiv.add hVderiv).sub_const (1 : ℂ)
  rw [zero_add] at hSum
  have hWderiv : HasDerivAt (fun t => σ.read (unitaryOp (W t))) (Complex.I * (r * m : ℝ)) 0 := by
    refine weak_taylor (C := (e + r ^ 2 * K) / 2) hSum ?_
    filter_upwards [hsmall] with t ht
    rw [hRead]
    have h := unitary_product_read_error ρ (U t) (V t)
    have he : ρ.read (unitaryOp ((V t).trans (U t))) -
        (ρ.read (unitaryOp (U t)) + ρ.read (unitaryOp (V t)) - 1) =
        ρ.read (unitaryOp ((V t).trans (U t))) - ρ.read (unitaryOp (U t)) -
          ρ.read (unitaryOp (V t)) + 1 := by ring
    simp only [Pi.add_apply, he]
    exact h.trans ((div_le_div_of_nonneg_right (add_le_add (hUinc t) (hVinc ht)) (by norm_num)).trans_eq
      (by ring))
  have hMean := (state_stone_readDerivative C σ W hWstone hμLp).unique hWderiv
  have he := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hMean)
  exact ⟨hμLp, he.trans (by dsimp only [r, m]; ring)⟩

end QG.Scalar.Geometry
