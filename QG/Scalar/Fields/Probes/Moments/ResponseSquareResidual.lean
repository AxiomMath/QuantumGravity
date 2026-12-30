import QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement
import QG.Boson.Free
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy

/-! The diagonal squared-momentum term on a cut residual of arbitrary occupation. -/

noncomputable section
open MeasureTheory Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_square_le_energy from QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement
open private sharpMomentumPhase_wave from QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy

private def responseSquareEnergyObservable (h : ℝ) : ShellObservable (ℝ × ℝ) where
  value n k := (responseSquareObservable.value n k, (freeTotal h k).1)
  measurable n := (responseSquareObservable.measurable n).prodMk
    (measurable_fst.comp ((ShellObservable.charge h).measurable n))
  perm n τ k := Prod.ext (responseSquareObservable.perm n τ k)
    (congrArg Prod.fst ((ShellObservable.charge h).perm n τ k))

/-- The bare diagonal term of the centered conjugation costs two free
    energy orders per squared-momentum factor without any occupation
    cutoff or restriction to coherent residuals. -/
theorem response_square_residual_moment {H : Hilbert} (c : Constants) (S : Sectors H)
    (k : ℕ) {v y : H.E}
    (hy : Graph ((S.fock c.hbar).energy.power (2 * (k : ℝ))) v y) :
    ∃ z, Graph (responseSquareMoment S 0 k) v z ∧
      ‖z‖ ≤ (c.hbar ^ (2*k))⁻¹ * ‖y‖ := by
  let A := responseSquareEnergyObservable c.hbar
  let E := A.spectral S
  let f (e : ℝ) : ℂ := ((e^k : ℝ) : ℂ)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg := powerMeas (2 * (k : ℝ))
  have hY : Graph (E.mult (powerSymbol (2 * (k : ℝ)) ∘ Prod.snd)) v y :=
    (A.spectral_graph S (hg.comp measurable_snd) v y).mpr
      ((S.energy_graph hg v y).mp hy)
  let C : ℝ := (c.hbar ^ (2*k))⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (pow_nonneg c.quantum.le _)
  have hDom : ∀ᵐ p ∂E.law v, ‖f p.1‖ ≤ C * ‖powerSymbol (2 * (k : ℝ)) p.2‖ := by
    have hMeas : MeasurableSet {p : ℝ × ℝ | ‖f p.1‖ ≤ C * ‖powerSymbol (2 * (k : ℝ)) p.2‖} :=
      measurableSet_le (hf.comp measurable_fst).norm
        (measurable_const.mul (hg.comp measurable_snd).norm)
    rw [A.spectral_law, Measure.ae_sum_iff]
    intro i
    rw [ae_map_iff (A.label_measurable i).aemeasurable hMeas]
    apply ae_of_all
    intro q
    let e := (freeTotal c.hbar q).1
    have he : 0 ≤ e := by
      change 0 ≤ (freeTotal c.hbar q).1
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun j _ => mul_nonneg c.quantum.le (norm_nonneg _)
    let s := responseSquareObservable.value i.1 q
    have hs : 0 ≤ s := by
      change 0 ≤ ∑ j : Fin i.1, ‖q j‖ ^ (2 : ℕ)
      exact Finset.sum_nonneg fun j _ => sq_nonneg ‖q j‖
    have hUpper : s ≤ ((1 + e) / c.hbar)^2 :=
      (response_square_le_energy (c := c) q).trans
        (pow_le_pow_left₀ (div_nonneg he c.quantum.le)
          (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) c.quantum.le) 2)
    change ‖f s‖ ≤ C * ‖powerSymbol (2 * (k : ℝ)) e‖
    simp only [f, powerSymbol, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hs _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + e) _)]
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, Real.rpow_natCast]
    calc
      _ ≤ (((1 + e) / c.hbar)^2)^k := pow_le_pow_left₀ hs hUpper k
      _ = _ := by rw [← pow_mul, div_pow, div_eq_mul_inv, mul_comm]
  obtain ⟨z, hz, hzn⟩ := graphOfDomination (hf.comp measurable_fst) (hg.comp measurable_snd) hY hC hDom
  refine ⟨z, ?_, hzn⟩
  have hz' := (A.spectral_graph S (hf.comp measurable_fst) v z).mp hz
  change Graph ((responseSquareObservable.spectral S).mult (fun e : ℝ => (((e - 0)^k : ℝ) : ℂ))) v z
  simp only [sub_zero]
  exact (responseSquareObservable.spectral_graph S hf v z).mpr hz'

private theorem response_square_dilation_phase {H : Hilbert} (S : Sectors H)
    {L : ℝ} (hL : 0 < L) (t : ℝ) (v : H.E) :
    (responseSquareObservable.spectral S).bounded (wave t) (S.scaling L v) =
      S.scaling L ((responseSquareObservable.spectral S).bounded (wave (t/L^2)) v) := by
  let w (k : Space3) := ‖k‖ ^ (2 : ℕ)
  have hw : Measurable w := measurable_norm.pow_const _
  let A := (sharpAdditiveObservable w hw).spectral S
  change A.bounded (wave t) (S.scaling L v) = S.scaling L (A.bounded (wave (t/L^2)) v)
  have hEq : A.bounded (wave t) * unitaryOp (S.scaling L) =
      unitaryOp (S.scaling L) * A.bounded (wave (t/L^2)) := by
    apply onTotal S.total
    rintro ⟨f, hf⟩
    change A.bounded (wave t) (S.scaling L (S.expVec f)) =
      S.scaling L (A.bounded (wave (t/L^2)) (S.expVec f))
    rw [S.scalingLaw L hL f hf, sharpMomentumPhase_wave S hw t (dilate_valid hL hf),
      sharpMomentumPhase_wave S hw (t/L^2) hf,
      S.scalingLaw L hL _ (sharpMomentumPhase_valid hw _ hf)]
    congr 1
    funext k i
    have hFreq : t * w k = (t/L^2) * w (L • k) := by
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg hL.le]
      field_simp
    simp only [sharpMomentumPhase, Pi.smul_apply, smul_eq_mul, dilate, wave, hFreq]
    ring
  exact DFunLike.congr_fun hEq v

/-- Dilation divides the entire squared-momentum law by the square of
    the dilation parameter on every residual vector. -/
theorem response_square_dilation_law {H : Hilbert} (S : Sectors H)
    {L : ℝ} (hL : 0 < L) (v : H.E) :
    (responseSquareObservable.spectral S).law (S.scaling L v) =
      ((responseSquareObservable.spectral S).law v).map (fun e => e / L^2) := by
  let A := responseSquareObservable.spectral S
  let := A.finite (S.scaling L v)
  let := A.finite v
  have hMap : Measurable (fun e : ℝ => e / L^2) := measurable_id.div_const _
  apply Measure.ext_of_charFun
  funext t
  rw [← waveChar, ← waveChar, integral_map hMap.aemeasurable (waveBB t).1.aestronglyMeasurable]
  have hFun : (fun e : ℝ => wave t (e / L^2)) = wave (t / L^2) := by
    funext e
    unfold wave
    rw [show t * (e / L^2) = (t / L^2) * e by ring]
  rw [hFun, ← boundedDiag _ (waveBB t), ← boundedDiag _ (waveBB (t/L^2)),
    response_square_dilation_phase S hL t v, LinearIsometryEquiv.inner_map_map]

/-- For every comoving residual in the indicated graph, its physical
    diagonal square moment has the exact dilation gain `L⁻²ᵏ`. -/
theorem response_dilated_square_residual_moment {H : Hilbert} (c : Constants) (S : Sectors H)
    {L : ℝ} (hL : 0 < L) (k : ℕ) {v y : H.E}
    (hy : Graph ((S.fock c.hbar).energy.power (2 * (k : ℝ))) v y) :
    ∃ z, Graph (responseSquareMoment S 0 k) (S.scaling L v) z ∧
      ‖z‖ ≤ (L ^ (2*k))⁻¹ * ((c.hbar ^ (2*k))⁻¹ * ‖y‖) := by
  let A := responseSquareObservable.spectral S
  let f (e : ℝ) : ℂ := ((e^k : ℝ) : ℂ)
  let K := (L ^ (2*k))⁻¹
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hK : 0 ≤ K := inv_nonneg.mpr (pow_nonneg hL.le _)
  obtain ⟨w, hw, hwn⟩ := response_square_residual_moment c S k hy
  have hw' : Graph (A.mult f) v w := by
    simpa only [responseSquareMoment, sub_zero, f] using hw
  have hi := (A.domain _ hf v).mp hw'.choose
  have hNorm (e : ℝ) : ‖f (e/L^2)‖^2 = K^2 * ‖f e‖^2 := by
    have hSym : f (e/L^2) = (K : ℂ) * f e := by
      dsimp [f,K]
      rw [← Complex.ofReal_mul, div_pow, ← pow_mul, div_eq_mul_inv, mul_comm]
    rw [hSym, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hK]
  have hMap : Measurable (fun e : ℝ => e / L^2) := measurable_id.div_const _
  have hLaw := response_square_dilation_law S hL v
  have hInt : Integrable (fun e => ‖f e‖^2) (A.law (S.scaling L v)) := by
    rw [hLaw]
    apply (integrable_map_measure (hf.norm.pow_const 2).aestronglyMeasurable hMap.aemeasurable).mpr
    change Integrable (fun e => ‖f (e / L^2)‖^2) (A.law v)
    simp_rw [hNorm]
    exact hi.const_mul (K^2)
  obtain ⟨z, hz⟩ := graphExists.mp ((A.domain _ hf _).mpr hInt)
  have hzn : ‖z‖ = K * ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
    rw [graphNorm A hf hz, hLaw,
      integral_map hMap.aemeasurable (hf.norm.pow_const 2).aestronglyMeasurable]
    simp_rw [hNorm]
    rw [integral_const_mul, ← graphNorm A hf hw', mul_pow]
  exact ⟨z, by simpa only [responseSquareMoment, sub_zero, f] using hz,
    hzn.trans_le (mul_le_mul_of_nonneg_left hwn hK)⟩

end QG.Scalar.Fields
