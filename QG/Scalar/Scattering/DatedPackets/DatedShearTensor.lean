import QG.Scalar.Scattering.DatedPackets.DatedShearPolar
import QG.Scalar.Scattering.DatedPackets.FastTensorKernel
import QG.Scalar.Fields.Returns.Gap.RareReturnBareOpening
import QG.Scalar.Geometry.Normalization.Blocks

/-! The physical tensor join paired against a screened parent coordinate. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields
open private datedShear_plane_neg from QG.Scalar.Scattering.DatedPackets.DatedShearPolar
open private cutoff_weight_neg from QG.Scalar.Fields.Returns.Gap.RareReturnBareOpening
open private screenCoordinate_conj_neg screenCoordinate_tensor from QG.Scalar.Geometry.Normalization.Blocks

private def datedShearTensor_reflected (c : Constants) (cut : ShearCut) (k : Shell 3)
    (s : Spins 3) : ℂ :=
  (fastShear_kernel c cut k s + conj (fastShear_kernel c cut (-k) s)) / 2

private theorem datedShearTensor_integrable {c : Constants} (A : Shear c) {f g u : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hu : Amplitude u) (s : Spins 3) :
    Integrable (spinTriple (s 0) (s 1) (s 2) (fun k => datedShearTensor_reflected c A.cut k s)
      (rotateScalar f) (rotateScalar g) (realMate (rotateScalar u))) := by
  obtain ⟨B, _, hPhysical⟩ := fastShear_physical c
  obtain ⟨hm, hb, _⟩ := hPhysical A
  have hMeas : Measurable (fun k => datedShearTensor_reflected c A.cut k s) :=
    ((hm s).add (Complex.continuous_conj.measurable.comp ((hm s).comp measurable_neg))).div_const 2
  refine spinTriple_integrable _ _ _ hMeas ((shellMajorant_mem A.cut.first).const_mul B)
    (fun k => ?_) (rotate_valid hf) (rotate_valid hg) (mate_valid (rotate_valid hu))
  have hNeg : ‖conj (fastShear_kernel c A.cut (-k) s)‖ ≤
      B * shellMajorant A.cut.first (k 1) := by
    simpa only [Complex.norm_conj, Pi.neg_apply, shellMajorant, norm_neg] using hb (-k) s 1
  rw [datedShearTensor_reflected, norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (norm_add_le _ _).trans (by rw [mul_two]; exact add_le_add (hb k s 1) hNeg)

private def datedShearTensor_spinEquiv : Spins 3 ≃ Component × Component × Component where
  toFun s := (s 0, s 1, s 2)
  invFun s := ![s.1, s.2.1, s.2.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv s := by rfl

private theorem datedShearTensor_sum_component (F : Component → ℂ) (hF : F sc = 0) :
    (∑ s, F s) = ∑ r : Axis × Axis, F (tt r.1 r.2) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique (fun a : Unit => F (Sum.inr a))]
  change _ + F sc = _
  rw [hF, add_zero]
  exact Finset.sum_congr rfl fun ⟨_, _⟩ _ => rfl

private theorem datedShearTensor_sum_spins (F : Spins 3 → ℂ)
    (hF : ∀ s i, s i = sc → F s = 0) :
    (∑ s, F s) = ∑ a : Axis × Axis, ∑ b : Axis × Axis, ∑ r : Axis × Axis,
      F ![tt a.1 a.2, tt b.1 b.2, tt r.1 r.2] := by
  have hSpins : (∑ s, F s) = ∑ a : Component, ∑ b : Component, ∑ r : Component, F ![a, b, r] := by
    rw [← datedShearTensor_spinEquiv.symm.sum_comp F, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => rfl
  rw [hSpins]
  have h₀ : (∑ b : Component, ∑ r : Component, F ![sc, b, r]) = 0 :=
    Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => hF ![sc, b, r] 0 rfl
  rw [datedShearTensor_sum_component (fun a => ∑ b : Component, ∑ r : Component, F ![a, b, r]) h₀]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h₁ : (∑ r : Component, F ![tt a.1 a.2, sc, r]) = 0 :=
    Finset.sum_eq_zero fun r _ => hF ![tt a.1 a.2, sc, r] 1 rfl
  rw [datedShearTensor_sum_component (fun b => ∑ r : Component, F ![tt a.1 a.2, b, r]) h₁]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact datedShearTensor_sum_component _ (hF ![tt a.1 a.2, tt b.1 b.2, sc] 2 rfl)

private theorem datedShearTensor_rotate_tt (f : Amp) (k : Space3) (a : Axis × Axis) :
    rotateScalar f k (tt a.1 a.2) = f k (tt a.1 a.2) := by
  simp [rotateScalar, undoScalar, signAmp, tt, sc]

private theorem datedShearTensor_screen_conj (k : Space3) (d r : Axis × Axis) :
    conj (screenCoordinate (tt d.1 d.2) k (tt r.1 r.2)) =
      screenCoordinate (tt d.1 d.2) k (tt r.1 r.2) := by
  rw [screenCoordinate_tensor]
  split
  · exact map_zero _
  · exact Complex.conj_ofReal _

private theorem datedShearTensor_coefficient (c : Constants) (cut : ShearCut)
    (a b d : Axis × Axis) (z : Space3 × Space3) :
    (∑ r : Axis × Axis, datedShearTensor_reflected c cut (planeTriple z)
      ![tt a.1 a.2, tt b.1 b.2, tt r.1 r.2] *
        screenCoordinate (tt d.1 d.2) (z.1 + z.2) (tt r.1 r.2)) =
      (rareShearFilter cut 1 z : ℂ) * fastTensorShear c a b d z := by
  have hNeg : (-z).1 + (-z).2 = -(z.1 + z.2) := by
    change -z.1 + -z.2 = -(z.1 + z.2)
    abel
  have hWeight : cut.weight (-planeTriple z) = cut.weight (planeTriple z) :=
    cutoff_weight_neg cut (planeTriple z)
  have hCut : rareShearFilter cut 1 z = cut.weight (planeTriple z) := by
    simp only [rareShearFilter, inv_one, one_smul]
  simp only [fastTensorShear, fastShearScreen, map_sum, map_mul, hNeg,
    datedShear_plane_neg, screenCoordinate_conj_neg]
  rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [datedShearTensor_reflected, fastShear_kernel, hWeight, hCut, map_mul, Complex.conj_ofReal]
  ring

variable {c : Constants} {x : Realized c}

/-- The physical shear matrix on two tensor packets and a screened parent test,
with absolute integrability of every two-daughter Lebesgue integral. -/
theorem datedShear_tensor (p : Packets x) {S : Sectors x.H} {A : Shear c} {T : Op x.H}
    (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hfTT : TensorOnly f) (hgTT : TensorOnly g)
    (d : Axis × Axis) (h : Space3 → ℂ)
    (hu : Amplitude (fun k => h k • screenCoordinate (tt d.1 d.2) k)) :
    let u : Amp := fun k => h k • screenCoordinate (tt d.1 d.2) k
    (⟪p.single u, (orderedOpening S T).adjoint (orderedPure (p.single f) (p.single g))⟫_ℂ =
      6/(c.hbar : ℂ) * ∑ a : Axis × Axis, ∑ b : Axis × Axis,
        ∫ z : Space3 × Space3, (rareShearFilter A.cut 1 z : ℂ) * fastTensorShear c a b d z *
          f z.1 (tt a.1 a.2) * g z.2 (tt b.1 b.2) * conj (h (z.1 + z.2))) ∧
    ∀ a b : Axis × Axis, Integrable (fun z : Space3 × Space3 =>
      (rareShearFilter A.cut 1 z : ℂ) * fastTensorShear c a b d z *
        f z.1 (tt a.1 a.2) * g z.2 (tt b.1 b.2) * conj (h (z.1 + z.2))) := by
  intro u
  let F (s : Spins 3) := spinTriple (s 0) (s 1) (s 2)
    (fun k => datedShearTensor_reflected c A.cut k s)
    (rotateScalar f) (rotateScalar g) (realMate (rotateScalar u))
  let G (a b : Axis × Axis) (z : Space3 × Space3) :=
    (rareShearFilter A.cut 1 z : ℂ) * fastTensorShear c a b d z *
      f z.1 (tt a.1 a.2) * g z.2 (tt b.1 b.2) * conj (h (z.1 + z.2))
  have hInt (s : Spins 3) : Integrable (F s) := datedShearTensor_integrable A hf hg hu s
  have hRow (a b : Axis × Axis) (z : Space3 × Space3) :
      (∑ r : Axis × Axis, F ![tt a.1 a.2, tt b.1 b.2, tt r.1 r.2] z) = G a b z := by
    have hParent (r : Axis × Axis) :
        realMate (rotateScalar u) (-z.1 - z.2) (tt r.1 r.2) =
          conj (h (z.1 + z.2)) *
            screenCoordinate (tt d.1 d.2) (z.1 + z.2) (tt r.1 r.2) := by
      have he : -(-z.1 - z.2) = z.1 + z.2 := by abel
      simp only [realMate, he, datedShearTensor_rotate_tt, u, Pi.smul_apply, smul_eq_mul,
        map_mul, datedShearTensor_screen_conj]
    have hTerm (r : Axis × Axis) :
        F ![tt a.1 a.2, tt b.1 b.2, tt r.1 r.2] z =
          datedShearTensor_reflected c A.cut (planeTriple z) ![tt a.1 a.2, tt b.1 b.2, tt r.1 r.2] *
            screenCoordinate (tt d.1 d.2) (z.1 + z.2) (tt r.1 r.2) *
              f z.1 (tt a.1 a.2) * g z.2 (tt b.1 b.2) * conj (h (z.1 + z.2)) := by
      change _ * rotateScalar f z.1 (tt a.1 a.2) * rotateScalar g z.2 (tt b.1 b.2) *
        realMate (rotateScalar u) (-z.1 - z.2) (tt r.1 r.2) = _
      rw [hParent, datedShearTensor_rotate_tt, datedShearTensor_rotate_tt]
      ring
    simp_rw [hTerm]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, datedShearTensor_coefficient]
  have hVan (s : Spins 3) (i : Fin 3) (hi : s i = sc) : (∫ z, F s z) = 0 := by
    suffices hZero : F s =ᵐ[volume] 0 from
      (integral_congr_ae hZero).trans (integral_zero (Space3 × Space3) ℂ)
    fin_cases i
    · change s 0 = sc at hi
      have hZero : (fun k => rotateScalar f k sc) =ᵐ[volume] 0 := hfTT.mono fun k hk => by
        simp [rotateScalar, undoScalar, signAmp, hk]
      filter_upwards [plane_leg_congr hZero 0] with z hz
      change rotateScalar f z.1 sc = 0 at hz
      simp only [F, spinTriple, hi, hz, mul_zero, zero_mul, Pi.zero_apply]
    · change s 1 = sc at hi
      have hZero : (fun k => rotateScalar g k sc) =ᵐ[volume] 0 := hgTT.mono fun k hk => by
        simp [rotateScalar, undoScalar, signAmp, hk]
      filter_upwards [plane_leg_congr hZero 1] with z hz
      change rotateScalar g z.2 sc = 0 at hz
      simp only [F, spinTriple, hi, hz, mul_zero, zero_mul, Pi.zero_apply]
    · change s 2 = sc at hi
      have hZero (k : Space3) : realMate (rotateScalar u) k sc = 0 := by
        simp [realMate, rotateScalar, undoScalar, signAmp, u, screenCoordinate, tt, sc]
      exact ae_of_all _ fun z => by simp only [F, spinTriple, hi, hZero, mul_zero, Pi.zero_apply]
  constructor
  · rw [datedShear_polar p hT hF hf hg hu]
    apply congrArg (fun v : ℂ => 6/(c.hbar : ℂ) * v)
    change (∑ s, ∫ z, F s z) = ∑ a : Axis × Axis, ∑ b : Axis × Axis, ∫ z, G a b z
    rw [datedShearTensor_sum_spins _ hVan]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← integral_finsetSum _ (fun r _ => hInt ![tt a.1 a.2, tt b.1 b.2, tt r.1 r.2])]
    exact integral_congr_ae (ae_of_all _ (hRow a b))
  · intro a b
    exact (integrable_finsetSum _ (fun r _ =>
      hInt ![tt a.1 a.2, tt b.1 b.2, tt r.1 r.2])).congr (ae_of_all _ (hRow a b))

end QG.Scalar.Scattering
