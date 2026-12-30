import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical

/-! Weighted bounds for the angular product spectrum with reflected conjugate input. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Convolution ENNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry
open private cartesianIntegral_bound from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorL2

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096

private theorem frameConvolution_weighted {d u : Space3 → ℂ}
    (hd : Measurable d) (hu : Measurable u) {b : ℝ} (hb : 0 ≤ b) (j : ℕ) :
      let w := fun k : Space3 => (1+b*‖k‖)^j
      let h := fun k => w k * ‖d k‖
      let f := fun k => w k • u k
      let g := radialAngularProductSpectrum d (fun k => conj (u (-k)))
      Integrable h → MemLp f 2 volume →
        (∀ᵐ k ∂volume, Integrable (fun q => w k • (d q * conj (u (-(k-q)))))) ∧
        MemLp (fun k => w k • g k) 2 volume ∧
        lpNorm (fun k => w k • g k) 2 volume ≤
          (‖radialAngularFactor‖ * lpNorm h 1 volume) * lpNorm f 2 volume := by
  intro w h f g hi hf
  let V := f ∘ fun k : Space3 => -k
  let F (q : Space3) := ‖h q‖ₑ
  let G (k : Space3) := ‖V k‖ₑ
  let K (k q : Space3) := w k • (d q * conj (u (-(k-q))))
  have hw : Measurable w := (measurable_const.add (measurable_const.mul measurable_norm)).pow_const _
  have hh : Measurable h := hw.mul hd.norm
  have hVm : Measurable V := (hw.smul hu).comp measurable_neg
  have hw₀ (k : Space3) : 0 ≤ w k := by
    dsimp [w]
    positivity
  have hw_neg (k : Space3) : w (-k) = w k := by simp only [w, norm_neg]
  have hw_mul (k q : Space3) : w k ≤ w q * w (k-q) := by
    change (1+b*‖k‖)^j ≤ (1+b*‖q‖)^j * (1+b*‖k-q‖)^j
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have htriangle : ‖k‖ ≤ ‖q‖ + ‖k-q‖ := by
      calc
        ‖k‖ = ‖(k-q)+q‖ := by rw [sub_add_cancel]
        _ ≤ ‖k-q‖ + ‖q‖ := norm_add_le _ _
        _ = ‖q‖ + ‖k-q‖ := add_comm _ _
    nlinarith [mul_le_mul_of_nonneg_left htriangle hb,
      mul_nonneg (mul_nonneg hb (norm_nonneg q)) (mul_nonneg hb (norm_nonneg (k-q)))]
  have hKm : Measurable (fun p : Space3 × Space3 => K p.1 p.2) :=
    (hw.comp measurable_fst).smul ((hd.comp measurable_snd).mul
      (Complex.continuous_conj.measurable.comp
        (hu.comp (measurable_fst.sub measurable_snd).neg)))
  have hDom (k q : Space3) : ‖K k q‖ₑ ≤ F q * G (k-q) := by
    change ‖K k q‖ₑ ≤ ‖h q‖ₑ * ‖V (k-q)‖ₑ
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hh₀ : 0 ≤ h q := mul_nonneg (hw₀ _) (norm_nonneg _)
    simp only [K, V, Function.comp_apply, f, norm_smul, norm_mul, Complex.norm_conj,
      Real.norm_of_nonneg (hw₀ _), Real.norm_of_nonneg hh₀, h, hw_neg]
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right (hw_mul k q) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hF : eLpNorm F 1 volume = eLpNorm h 1 volume := eLpNorm_enorm _ hh.aestronglyMeasurable
  have hG : eLpNorm G 2 volume = eLpNorm f 2 volume :=
    (eLpNorm_enorm _ hVm.aestronglyMeasurable).trans
      (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (Measure.measurePreserving_neg volume))
  have hh₁ := memLp_one_iff_integrable.mpr hi
  have hYoung := cartesianIntegral_bound hh.enorm hVm.enorm (hF.trans_lt hh₁.eLpNorm_lt_top)
    (hG.trans_lt hf.eLpNorm_lt_top) hKm hDom
  rw [hF, hG] at hYoung
  let J := fun k => ∫ q, K k q
  have he : (fun k => w k • g k) = (radialAngularFactor : ℂ) • J := by
    funext k
    change w k • ((radialAngularFactor : ℂ) • (∫ q, d q * conj (u (-(k-q))))) =
      (radialAngularFactor : ℂ) • (∫ q, K k q)
    rw [smul_comm (w k)]
    simp only [K, integral_smul]
  have hReal : lpNorm J 2 volume ≤ lpNorm h 1 volume * lpNorm f 2 volume := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_lt_top hh₁.eLpNorm_lt_top hf.eLpNorm_lt_top).ne hYoung.2.2
    simpa only [J, ENNReal.toReal_mul, toReal_eLpNorm] using hle
  refine ⟨hYoung.1, ?_⟩
  rw [he]
  refine ⟨hYoung.2.1.const_smul _, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, Complex.norm_real, mul_assoc]
  exact mul_le_mul_of_nonneg_left hReal (norm_nonneg _)

theorem flight_frame_convolution {d : Space3 → ℂ} (hd : Measurable d) (hi : Integrable d) :
    ∃ C : FourierLp →L[ℝ] FourierLp,
      (∀ u : FourierLp, ⇑(C u) =ᵐ[volume] radialAngularProductSpectrum d (fun k => conj (u (-k)))) ∧
      (∀ u : FourierLp, C (Complex.I • u) = -Complex.I • C u) ∧
      ∀ {b : ℝ}, 0 ≤ b → ∀ j : ℕ,
      let w := fun k : Space3 => (1+b*‖k‖)^j
      let h := fun k => w k * ‖d k‖
      Integrable h → ∀ u : FourierLp,
      MemLp (fun k => w k • u k) 2 volume →
      MemLp (fun k => w k • C u k) 2 volume ∧
      lpNorm (fun k => w k • C u k) 2 volume ≤
        (‖radialAngularFactor‖ * lpNorm h 1 volume) * lpNorm (fun k => w k • u k) 2 volume := by
  let r (u : FourierLp) (k : Space3) := conj (u (-k))
  let S (u : FourierLp) := radialAngularProductSpectrum d (r u)
  have hbase (u : FourierLp) :
      (∀ᵐ k ∂volume, Integrable (fun q => d q * r u (k-q))) ∧
      MemLp (S u) 2 volume ∧ lpNorm (S u) 2 volume ≤
        (‖radialAngularFactor‖ * lpNorm (fun q => ‖d q‖) 1 volume) * ‖u‖ := by
    simpa only [r, S, pow_zero, one_mul, one_smul, Lp.norm_def, toReal_eLpNorm] using
      frameConvolution_weighted hd (Lp.stronglyMeasurable u).measurable le_rfl 0
        (by simpa only [pow_zero, one_mul] using hi.norm)
        (by simpa only [pow_zero, one_smul] using Lp.memLp u)
  let lift (u : FourierLp) := (hbase u).2.1.toLp (S u)
  have hlift (u : FourierLp) : ⇑(lift u) =ᵐ[volume] S u := (hbase u).2.1.coeFn_toLp
  have hcongr {f g : Space3 → ℂ} (he : f =ᵐ[volume] g) :
      radialAngularProductSpectrum d f = radialAngularProductSpectrum d g := by
    unfold radialAngularProductSpectrum
    rw [convolution_congr _ EventuallyEq.rfl he]
  let neg : MeasurePreserving (fun k : Space3 => -k) volume volume :=
    Measure.measurePreserving_neg volume
  have hadd (u v : FourierLp) : lift (u + v) = lift u + lift v := by
    have hr : r (u + v) =ᵐ[volume] r u + r v := by
      filter_upwards [neg.quasiMeasurePreserving.ae (Lp.coeFn_add u v)] with k hk
      change (u + v) (-k) = (⇑u + ⇑v) (-k) at hk
      simp only [r, Pi.add_apply, hk, map_add]
    apply Lp.ext
    filter_upwards [hlift (u + v), hlift u, hlift v, Lp.coeFn_add (lift u) (lift v),
      (hbase u).1, (hbase v).1] with k hu₁ hu₂ hu₃ hu₄ hui hvi
    rw [hu₁, hu₄]
    simp only [Pi.add_apply, hu₂, hu₃, S, hcongr hr]
    change (radialAngularFactor : ℂ) * (∫ q, d q * (r u (k-q) + r v (k-q))) =
      (radialAngularFactor : ℂ) * (∫ q, d q * r u (k-q)) +
        (radialAngularFactor : ℂ) * (∫ q, d q * r v (k-q))
    simp only [mul_add, integral_add hui hvi]
  have hsmul (a : ℂ) (u : FourierLp) : lift (a • u) = conj a • lift u := by
    have hr : r (a • u) =ᵐ[volume] conj a • r u := by
      filter_upwards [neg.quasiMeasurePreserving.ae (Lp.coeFn_smul a u)] with k hk
      change (a • u) (-k) = (a • (⇑u : Space3 → ℂ)) (-k) at hk
      simp only [r, Pi.smul_apply, hk, smul_eq_mul, map_mul]
    have hS : S (a • u) = conj a • S u := by
      change radialAngularProductSpectrum d (r (a • u)) = conj a • radialAngularProductSpectrum d (r u)
      rw [hcongr hr]
      unfold radialAngularProductSpectrum
      rw [convolution_smul, smul_comm (radialAngularFactor : ℂ)]
    apply Lp.ext
    filter_upwards [hlift (a • u), hlift u, Lp.coeFn_smul (conj a) (lift u)] with k h₁ h₂ h₃
    rw [h₁, h₃, hS]
    simp only [Pi.smul_apply, h₂]
  let L : FourierLp →ₗ[ℝ] FourierLp :=
    { toFun := lift
      map_add' := hadd
      map_smul' := fun a u => by
        change lift (a • u) = a • lift u
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a u,
          RCLike.real_smul_eq_coe_smul (K := ℂ) a (lift u), RCLike.ofReal_eq_complex_ofReal]
        simpa only [Complex.conj_ofReal] using hsmul (a : ℂ) u }
  let C := L.mkContinuous (‖radialAngularFactor‖ * lpNorm (fun q => ‖d q‖) 1 volume)
    (fun u => by
      change ‖(hbase u).2.1.toLp (S u)‖ ≤ _
      rw [Lp.norm_toLp, toReal_eLpNorm]
      exact (hbase u).2.2)
  have hC (u : FourierLp) : ⇑(C u) =ᵐ[volume] S u := hlift u
  refine ⟨C, hC, fun u => ?_, ?_⟩
  · change lift (Complex.I • u) = -Complex.I • lift u
    simpa only [Complex.conj_I] using hsmul Complex.I u
  · intro b hb j w h hi u hu
    obtain ⟨_, hmem, hbound⟩ :=
      frameConvolution_weighted hd (Lp.stronglyMeasurable u).measurable hb j hi hu
    have he : (fun k => w k • C u k) =ᵐ[volume] fun k => w k • S u k :=
      (hC u).mono fun k hk => congrArg (w k • ·) hk
    refine ⟨hmem.ae_eq he.symm, ?_⟩
    rw [← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm]
    exact hbound

end QG.Scalar.Fields
