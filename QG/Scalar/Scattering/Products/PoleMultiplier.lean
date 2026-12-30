import QG.Scalar.Scattering.Products.PoleSingleTest
import QG.Scalar.Scattering.Products.ResidueInverse

/-! Bounded spatial multipliers commute with a translation-equivariant pole residue. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition
open private amplitude_bounded_smul from QG.Scalar.Scattering.Products.PoleSingleTest

variable {c : Constants} {x : Realized c}

/-- Two diagonal charge tests recover the difference of the crossed pairings. -/
private theorem spatial_polar_test (B : Op x.H) (v w : x.H.E) :
    (⟪v + Complex.I • w, B (v + Complex.I • w)⟫_ℂ =
      ⟪v - Complex.I • w, B (v - Complex.I • w)⟫_ℂ) ↔
      ⟪v, B w⟫_ℂ = ⟪w, B v⟫_ℂ := by
  have h :
      ⟪v + Complex.I • w, B (v + Complex.I • w)⟫_ℂ -
        ⟪v - Complex.I • w, B (v - Complex.I • w)⟫_ℂ =
        (2 * Complex.I) * (⟪v, B w⟫_ℂ - ⟪w, B v⟫_ℂ) := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring
  rw [← sub_eq_zero, h, mul_eq_zero,
    or_iff_right (mul_ne_zero (by norm_num) Complex.I_ne_zero), sub_eq_zero]

/-- Fourier uniqueness transfers commutation from the spatial characters to all
bounded Borel functions of spatial momentum. -/
private theorem spatial_selfAdjoint_commute (K : Op x.H) (hK : K.adjoint = K)
    (hk : ∀ y, Commute K (freeTranslation x (0, y))) {b : Space3 → ℂ}
    (hb : IsBoundedBorel b) : Commute K (x.F.charge.bounded (b ∘ Prod.snd)) := by
  let q (a : Four) : Four := (0, a.2)
  have hq : Measurable q := measurable_const.prodMk measurable_snd
  let S := (marginal x.F.charge hq).spectral
  have hLaw (v : x.H.E) :
      S.law (v + Complex.I • K v) = S.law (v - Complex.I • K v) := by
    let := S.finite (v + Complex.I • K v)
    let := S.finite (v - Complex.I • K v)
    apply charDetermines c.quantum
    intro a
    have hChar : character c.hbar a ∘ q = character c.hbar (0, a.2) := by
      funext p
      simp [character, q]
    rw [← boundedDiag S (charBB _ _), ← boundedDiag S (charBB _ _),
      marginalBounded x.F.charge hq (charBB _ _), hChar]
    apply (spatial_polar_test (freeTranslation x (0, a.2)) v (K v)).2
    calc
      ⟪v, freeTranslation x (0, a.2) (K v)⟫_ℂ =
          ⟪v, K (freeTranslation x (0, a.2) v)⟫_ℂ :=
        congrArg (fun u : x.H.E => ⟪v, u⟫_ℂ) (DFunLike.congr_fun (hk a.2).eq v).symm
      _ = ⟪K v, freeTranslation x (0, a.2) v⟫_ℂ := by
        rw [← K.adjoint_inner_left, hK]
  let b' : Four → ℂ := b ∘ Prod.snd
  have hb' : IsBoundedBorel b' := Boson.bb_comp hb measurable_snd
  let B := x.F.charge.bounded b'
  have hB : S.bounded b' = B := by
    rw [marginalBounded x.F.charge hq hb']
    rfl
  apply operatorDiag
  intro v
  have hv := hLaw v
  have hPair := congrArg (fun μ : Measure Four => ∫ p, b' p ∂μ) hv
  rw [← boundedDiag S hb', ← boundedDiag S hb', hB] at hPair
  have hCross := (spatial_polar_test B v (K v)).1 hPair
  change ⟪v, K (B v)⟫_ℂ = ⟪v, B (K v)⟫_ℂ
  rw [← K.adjoint_inner_left, hK]
  exact hCross.symm

theorem spatial_op_commute (T : Op x.H)
    (ht : ∀ y v, T (freeTranslation x (0, y) v) = freeTranslation x (0, y) (T v))
    {b : Space3 → ℂ} (hb : IsBoundedBorel b) (v : x.H.E) :
    T (x.F.charge.bounded (b ∘ Prod.snd) v) = x.F.charge.bounded (b ∘ Prod.snd) (T v) := by
  have hT (y : Space3) : Commute T (freeTranslation x (0, y)) :=
    DFunLike.ext _ _ (ht y)
  have hAdj (y : Space3) : star (freeTranslation x (0, y)) = freeTranslation x (0, -y) := by
    rw [ContinuousLinearMap.star_eq_adjoint, freeTranslation, freeTranslation,
      boundedAdj _ (charBB _ _), ← charNeg]
    simp
  have hT' (y : Space3) : Commute (star T) (freeTranslation x (0, y)) := by
    have h := congrArg star (hT (-y)).eq.symm
    exact (by simpa only [star_mul, hAdj, neg_neg] using h :
      star T * freeTranslation x (0, y) = freeTranslation x (0, y) * star T)
  let R := T + star T
  let S := Complex.I • (T - star T)
  have hR : R.adjoint = R := by
    change star R = R
    simp [R, add_comm]
  have hS : S.adjoint = S := by
    change star S = S
    simp only [S, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul]
    rw [← smul_neg, neg_sub]
  have hr := spatial_selfAdjoint_commute R hR (fun y => (hT y).add_left (hT' y)) hb
  have hs := spatial_selfAdjoint_commute S hS
    (fun y => ((hT y).sub_left (hT' y)).smul_left Complex.I) hb
  have hSplit : (2 : ℂ)⁻¹ • (R - Complex.I • S) = T := by
    simp only [R, S, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
    module
  have h := ((hr.sub_left (hs.smul_left Complex.I)).smul_left (2 : ℂ)⁻¹)
  rw [hSplit] at h
  exact DFunLike.congr_fun h.eq v

theorem residue_multiplier (p : Packets x) (T : Op x.H)
    (ht : ∀ y v, T (freeTranslation x (0, y) v) = freeTranslation x (0, y) (T v))
    (z : Amp → Amp) (hz : ∀ g, Amplitude g → Amplitude (z g))
    (hm : ∀ g, Amplitude g → T (p.single g) = p.single (z g)) :
    ∀ g, Amplitude g → ∀ χ : Space3 → ℂ, IsBoundedBorel χ →
      z (fun k => χ k • g k) =ᵐ[volume] fun k => χ k • z g k := by
  intro g hg χ hχ
  let b (k : Space3) := χ (c.hbar⁻¹ • k)
  have hb : IsBoundedBorel b := Boson.bb_comp hχ (measurable_const_smul _)
  have hψ : IsBoundedBorel (b ∘ (Prod.snd : Four → Space3)) :=
    Boson.bb_comp hb measurable_snd
  have hScale (k : Space3) : (b ∘ Prod.snd) (c.hbar • nullVec k) = χ k := by
    simp [b, nullVec, inv_smul_smul₀ c.quantum.ne']
  have hCharge {a : Amp} (ha : Amplitude a) :
      x.F.charge.bounded (b ∘ Prod.snd) (p.single a) =
        p.single (fun k => χ k • a k) := by
    rw [single_bounded_charge p hψ ha]
    simp only [hScale]
  have hχg := amplitude_bounded_smul hχ hg
  have hχzg := amplitude_bounded_smul hχ (hz g hg)
  apply (single_eq_iff p (hz _ hχg) hχzg).1
  have h := spatial_op_commute T ht hb (p.single g)
  rw [hCharge hg, hm _ hχg, hm g hg, hCharge (hz g hg)] at h
  exact h

end QG.Scalar.Scattering
