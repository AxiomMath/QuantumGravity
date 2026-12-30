import QG.Scalar.Measurements.Area.Modular.AreaWickOutgoingHalfEnergy
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick

/-! The physical affine Wick coefficient is a second contraction of the
same outgoing pair. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private tensor tensor_mem from QG.Boson.PlaneSquare
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition
open private shiftAmp_dilate from QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-- Pulling the literal Weyl shift back by the original dilation preserves
every ordinary incident momentum order. The cost is uniform in length. -/
theorem areaWick_comoving_shift_weight {L : ℝ} (hL : 0 < L) {f : Amp}
    (hf : Amplitude f) (m : ℕ) (hX : X m f) :
    let u := dilate L⁻¹ (frameRep (shift (dilate L f)))
    X m u ∧ normAmp (xWeight m u) ≤ 2 * normAmp (xWeight m f) := by
  dsimp only
  have he := dilate_congr_amp (inv_pos.mpr hL) (shift_rep (dilate_valid hL hf))
  rw [shiftAmp_dilate, show dilate L⁻¹ (dilate L (shiftAmp f)) = shiftAmp f from
    by simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (shiftAmp f)] at he
  have hEq := he.trans (shift_rep hf).symm
  have hW : xWeight m (dilate L⁻¹ (frameRep (shift (dilate L f)))) =ᵐ[volume]
      xWeight m (frameRep (shift f)) := hEq.mono fun k hk => by
    simp only [xWeight, weightedAmp, hk]
  have hWeight : weightAmp (fun k => bracket k ^ m) f = xWeight m f := rfl
  obtain ⟨hh, hNorm⟩ := Removal.weighted_shift_bound (fun k => bracket k ^ m)
    (fun k => by simp [bracket]) hf (hWeight.symm ▸ hX : Amplitude (weightAmp (fun k => bracket k ^ m) f))
  exact ⟨amplitude_congr hW.symm hh, (norm_congr hW).trans_le hNorm⟩

private theorem areaWick_pair_contract {F : Space3 × Space3 → ℂ} {g : Space3 → ℂ}
    (hF : MemLp (fun q : Space3 × Space3 => Real.sqrt (1 + ‖q.1‖) • F q) 2 volume)
    (hg : MemLp g 2 volume) :
    let G := fun k : Space3 => Real.sqrt (1 + ‖k‖) • (∫ l : Space3, F (k,l) * g l)
    MemLp G 2 volume ∧
      (∫ k, ‖G k‖^2) ≤ (∫ l, ‖g l‖^2) *
        ∫ q : Space3 × Space3, ‖Real.sqrt (1 + ‖q.1‖) • F q‖^2 := by
  dsimp only
  let μ : Measure Space3 := volume
  let U (q : Space3 × Space3) := Real.sqrt (1 + ‖q.1‖) • F q
  have hV : (volume : Measure (Space3 × Space3)) = μ.prod μ := Measure.volume_eq_prod _ _
  have hU : MemLp U 2 (μ.prod μ) := hV ▸ hF
  let C := Real.sqrt (∫ l, ‖g l‖^2 ∂μ)
  have hC : C ^ 2 = ∫ l, ‖g l‖^2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hRow : ∀ᵐ k ∂μ, MemLp (fun l : Space3 => g ((k,l).2)) 2 μ ∧
      (∫ l : Space3, ‖g ((k,l).2)‖^2 ∂μ) ≤ C ^ 2 :=
    ae_of_all _ fun _ => ⟨hg, hC.ge⟩
  obtain ⟨hi, hb⟩ := regularPairFibre_contract
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    hU (Real.sqrt_nonneg _) hRow
  have hEq (k : Space3) :
      (∫ l : Space3, g l * U (k,l) ∂μ) = Real.sqrt (1 + ‖k‖) • (∫ l : Space3, F (k,l) * g l) := by
    rw [← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun l => by simp only [U, Complex.real_smul]; ring
  change MemLp (fun k : Space3 => ∫ l : Space3, g l * U (k,l) ∂μ) 2 μ at hi
  change (∫ k : Space3, ‖∫ l : Space3, g l * U (k,l) ∂μ‖^2 ∂μ) ≤
    C^2 * ∫ q, ‖U q‖^2 ∂μ.prod μ at hb
  simp only [hEq, hC, ← hV] at hi hb
  exact ⟨hi, hb⟩

private theorem areaWick_bare_pair {F : Space3 × Space3 → ℂ}
    (hF : MemLp (fun q : Space3 × Space3 => Real.sqrt (1 + ‖q.1‖) • F q) 2 volume) :
    MemLp F 2 volume := by
  let m (q : Space3 × Space3) := Real.sqrt (1 + ‖q.1‖)
  have hm (q : Space3 × Space3) : 1 ≤ m q := by
    dsimp only [m]
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (norm_nonneg _))
  have hM : Measurable (fun q : Space3 × Space3 => (m q)⁻¹) := by unfold m; fun_prop
  have hEq : F = fun q => (m q)⁻¹ • (m q • F q) := by
    funext q
    rw [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le (hm q)).ne', one_smul]
  have hMeas : AEStronglyMeasurable F (volume : Measure (Space3 × Space3)) := by
    rw [hEq]
    exact hM.aestronglyMeasurable.smul hF.aestronglyMeasurable
  refine hF.norm.mono' hMeas ?_
  exact ae_of_all _ fun q => by
    change ‖F q‖ ≤ ‖m q • F q‖
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hm q))]
    exact le_mul_of_one_le_left (norm_nonneg _) (hm q)

private theorem areaWick_pair_eval {F : Space3 × Space3 → ℂ} {g h : Space3 → ℂ}
    (hF : MemLp F 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    (∫ q : Space3 × Space3, F q * g q.1 * h q.2) =
      ∫ k : Space3, (∫ l : Space3, F (k,l) * h l) * g k := by
  have hInt : Integrable (fun q : Space3 × Space3 => F q * g q.1 * h q.2) volume := by
    refine (hF.integrable_mul (tensor_mem hg hh)).congr (ae_of_all _ fun q => ?_)
    change F q * (g q.1 * h q.2) = F q * g q.1 * h q.2
    exact (mul_assoc _ _ _).symm
  have hV : (volume : Measure (Space3 × Space3)) =
      (volume : Measure Space3).prod (volume : Measure Space3) := Measure.volume_eq_prod _ _
  rw [hV, integral_prod _ (hV ▸ hInt)]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    change (∫ l : Space3, F (k,l) * g k * h l) = (∫ l : Space3, F (k,l) * h l) * g k
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun l => by ring

/-- The pulled-back physical Wick form has a linear coefficient with the
same squared inverse-length price as its two-output quadratic, times the
ordinary squared norm of the second incident slot. The last equality
retains the scalar part of the physical form. -/
theorem areaWick_actual_scaled_affine {c : Constants} (A : Shear c) :
    ∃ D > (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (d : realFrameSpace),
      let f := dilate L⁻¹ (frameRep d)
      X 2 f →
      let U := dilationFrame (zero_lt_one.trans_le hL)
      let e := U.symm d
      let P := (A.form d).pullback U
      ∃ G : Spins 3 → Space3 → ℂ,
        (∀ u : realFrameSpace,
          P.L u = 3 * ∑ a : Spins 3, (∫ k, G a k * frameRep u k (a 1)).re) ∧
        P.r = (P.L e) / 3 ∧
        ∀ a : Spins 3,
          let H := fun k : Space3 => Real.sqrt (1 + ‖k‖) • G a k
          MemLp H 2 volume ∧
            (∫ k, ‖H k‖^2) ≤ D * (1 + Real.log L)^5 / L^2 *
              (∫ k : Space3, (1 + ‖k‖)^3 * ‖f k (a 0)‖^2) *
              (∫ l : Space3, ‖frameRep e l (a 2)‖^2) := by
  obtain ⟨D, hD, hKernel⟩ := areaWick_actual_outgoing_halfEnergy A
  refine ⟨D, hD, ?_⟩
  intro L hL d
  dsimp only
  intro h₂
  let U := dilationFrame (zero_lt_one.trans_le hL)
  let e := U.symm d
  let P := (A.form d).pullback U
  obtain ⟨F, hForm, hF⟩ := hKernel hL d h₂
  let G (a : Spins 3) (k : Space3) := ∫ l : Space3, F a (k,l) * frameRep e l (a 2)
  have he : U e = d := U.apply_symm_apply d
  refine ⟨G, ?_, ?_, ?_⟩
  · intro u
    have hB := hForm u e
    change (A.form d).B (U u) (U e) = _ at hB
    rw [he, (A.form d).symm] at hB
    change (A.form d).L (U u) = _
    rw [A.form_L, ← A.form_B, hB]
    congr 1
    exact Finset.sum_congr rfl fun a _ => congrArg Complex.re
      (areaWick_pair_eval (areaWick_bare_pair (hF a false).1)
        ((frameRep_real u).1.1 _) ((frameRep_real e).1.1 _))
  · change (A.form d).r = (A.form d).L (U e) / 3
    rw [he, A.form_r, A.form_L]
    ring
  · intro a
    obtain ⟨hI, hB⟩ := areaWick_pair_contract (hF a false).1 ((frameRep_real e).1.1 (a 2))
    refine ⟨hI, hB.trans ?_⟩
    rw [mul_comm (∫ l : Space3, ‖frameRep e l (a 2)‖^2)]
    exact mul_le_mul_of_nonneg_right (hF a false).2 (integral_nonneg fun _ => sq_nonneg _)

end QG.Scalar.Laboratory
