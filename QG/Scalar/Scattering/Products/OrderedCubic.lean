import QG.Scalar.Scattering.Products.OrderedFrameExtension
import QG.Scalar.Scattering.Products.MarkOccupations
import QG.Scalar.Scattering.Products.PoleAnnularEstimate

/-! The bounded cubic response from the one-particle sector to the pair sector. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension
open private normAmp_smul_complex from QG.Scalar.Scattering.Products.MarkComplex
open private single_coherent_pair from QG.Scalar.Scattering.Products.PoleVacuumSingle
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

variable {c : Constants} {x : Realized c}

private def cubicLabel (u : realFrameSpace) : Amp := Complex.I • configuration u

private theorem cubicLabel_valid (u : realFrameSpace) : Amplitude (cubicLabel u) :=
  amplitude_smul _ (config_valid u)

private theorem cubicLabel_shift (u : realFrameSpace) : shift (cubicLabel u) = (2 : ℝ) • u := by
  apply ext_inner_left ℝ
  intro v
  calc
    _ = 2 * ⟪v, u⟫_ℝ := by
      rw [Boson.shift_inner v (cubicLabel_valid u), cubicLabel, pair_smul_right, config_pair]
      simp [Complex.mul_im]
    _ = _ := (real_inner_smul_right v u 2).symm

private def cubicCorrection (p : Packets x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (u : realFrameSpace) : x.H.E :=
  (-Complex.I / 2 : ℂ) • (cutLine A S B (cubicLabel u) - p.single (cubicLabel u))

set_option maxHeartbeats 600000 in
private theorem cubicCorrection_coherent (p : Packets x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (u v : realFrameSpace) :
    ⟪S.expVec (configuration v), cubicCorrection p A S B u⟫_ℂ =
      (3 / (c.hbar : ℂ)) * A.A u v v := by
  have hCut := (cutLine_spec (g := cubicLabel u) A S B (cubicLabel_valid u)).2 v
  have hSingle := single_coherent_pair (f := cubicLabel u) (g := configuration v)
    p S hF (cubicLabel_valid u) (config_valid v)
  rw [cubicCorrection, inner_smul_right, inner_sub_right, hCut, hSingle, add_sub_cancel_left,
    cubicLabel_shift]
  simp only [map_smul, smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc
    _ = -(Complex.I * Complex.I) * ((3 / (c.hbar : ℂ)) * (A.A u v v : ℂ)) := by ring
    _ = _ := by simp only [Complex.I_mul_I, neg_neg, one_mul]

private theorem cubicCorrection_add (p : Packets x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (u w : realFrameSpace) :
    cubicCorrection p A S B (u + w) = cubicCorrection p A S B u + cubicCorrection p A S B w := by
  apply eqByTotal (config_total S)
  intro v
  simp only [inner_add_right, cubicCorrection_coherent p A S B hF, map_add, add_apply,
    Complex.ofReal_add, mul_add]

private theorem cubicCorrection_smul (p : Packets x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (t : ℝ) (u : realFrameSpace) :
    cubicCorrection p A S B (t • u) = t • cubicCorrection p A S B u := by
  apply eqByTotal (config_total S)
  intro v
  change ⟪S.expVec (configuration v), cubicCorrection p A S B (t • u)⟫_ℂ =
    ⟪S.expVec (configuration v), (t : ℂ) • cubicCorrection p A S B u⟫_ℂ
  simp only [inner_smul_right, cubicCorrection_coherent p A S B hF, map_smul, smul_apply,
    smul_eq_mul, Complex.ofReal_mul]
  ring

private theorem cubicCorrection_bound (p : Packets x) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (u : realFrameSpace) :
    ‖cubicCorrection p (lateShear c) S B u‖ ≤ (1/64 : ℝ) * ‖u‖ := by
  have hAmp : normAmp (cubicLabel u) = ‖u‖ := by
    rw [cubicLabel, normAmp_smul_complex _ (config_valid u), Complex.norm_I, one_mul,
      normAmp, config_pair, Complex.ofReal_re, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hSmall := cut_derivative_small p S B hF (cubicLabel u) (cubicLabel_valid u) _
    (cutLine_spec (lateShear c) S B (cubicLabel_valid u)).1
  rw [hAmp] at hSmall
  rw [cubicCorrection, norm_smul,
    show ‖(-Complex.I / 2 : ℂ)‖ = (1/2 : ℝ) by norm_num [norm_div]]
  exact (mul_le_mul_of_nonneg_left hSmall (by norm_num)).trans_eq (by ring)

private theorem cubicCorrection_count (p : Packets x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (u : realFrameSpace) :
    orderedCount S 2 (cubicCorrection p A S B u) = cubicCorrection p A S B u := by
  obtain ⟨q, -, hZero, hLine⟩ := cutLine_pair_column p A S B hF (cubicLabel_valid u)
  have hq : orderedCount S 2 q = q := by
    apply S.ext
    intro n
    by_cases hn : n = 2
    · subst n
      exact orderedCount_wave_same S 2 q
    · have hz : S.wave n q =ᵐ[volume] 0 := by
        change (S.fock c.hbar).wave n q =ᵐ[volume] 0
        rw [← hF]
        exact hZero n hn
      exact (orderedCount_wave_other S hn q).trans hz.symm
  simp only [cubicCorrection, hLine, add_sub_cancel_left, map_smul, hq]

private theorem cubicCorrection_power (p : Packets x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (u v : realFrameSpace) :
    ⟪orderedPower S 2 v, cubicCorrection p A S B u⟫_ℂ = (3 / (c.hbar : ℂ)) * A.A u v v := by
  calc
    _ = ⟪S.expVec (configuration v), (orderedCount S 2).adjoint (cubicCorrection p A S B u)⟫_ℂ :=
      ((orderedCount S 2).adjoint_inner_right _ _).symm
    _ = _ := by
      simp only [orderedCount_adjoint S 2, cubicCorrection_count p A S B hF u,
        cubicCorrection_coherent p A S B hF u v]

set_option maxHeartbeats 600000 in
/-- The pure pair correction to the cut derivative realizes the cubic
diagonal on real configuration powers. -/
theorem exists_orderedCubic (p : Packets x) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) :
    ∃ T : Op x.H, (∀ v, T (orderedCount S 1 v) = T v) ∧
      ∀ u v : realFrameSpace, ⟪orderedPower S 2 v, T (orderedPower S 1 u)⟫_ℂ =
        (3 / (c.hbar : ℂ)) * (lateShear c).A u v v := by
  let A := lateShear c
  obtain ⟨T, hT, hSupport, -⟩ := orderedFrameExtension (E := x.H.E) S (cubicCorrection p A S B)
    (cubicCorrection_add p A S B hF) (cubicCorrection_smul p A S B hF)
    (B := 1/64) (by norm_num) (cubicCorrection_bound p S B hF)
  refine ⟨T, hSupport, fun u v => ?_⟩
  rw [hT u]
  exact cubicCorrection_power p A S B hF u v

end QG.Scalar.Scattering
