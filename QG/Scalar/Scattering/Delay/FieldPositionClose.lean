import QG.Scalar.Scattering.Delay.FieldPairFourier
import QG.Scalar.Scattering.Delay.FieldPairShift
import QG.Scalar.Scattering.Transport.FieldRadialAction
import QG.Scalar.Scattering.Delay.RadialDelayMotion
import QG.Scalar.Scattering.Delay.DelaySectorFourier

/-! Phase asymptotics for the finite product of relative position masks. -/

noncomputable section

open Filter FourierTransform MeasureTheory Set
open scoped FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay

open private toShell toShell_preserving lpMultiplier from QG.Canonical.RadialDelay
open private lpMultiplier_ae from QG.Scalar.Scattering.Delay.DelayFockTransfer
open private closeMultiplier closeMultiplier_ae from QG.Scalar.Scattering.Delay.RadialDelayMotion
open private delayToShellEquiv delayToShell_inner from QG.Scalar.Scattering.Delay.DelaySectorFourier

variable {n : ℕ}

local notation "P" => Position n
local notation "vol" => (volume : Measure P)
local notation "H" => Lp ℂ 2 vol

private theorem fieldPosition_weight_norm {b : P → ℝ}
    (h₁ : ∀ z, b z ∈ Icc (0 : ℝ) 1) (z : P) : ‖(b z : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (h₁ z).1]
  exact (h₁ z).2

private def fieldPositionMultiplier (b : P → ℝ) (hb : Measurable b)
    (h₁ : ∀ z, b z ∈ Icc (0 : ℝ) 1) : H →L[ℂ] H :=
  lpMultiplier (μ := vol) (fun z => (b z : ℂ))
    ⟨Complex.continuous_ofReal.measurable.comp hb, 1, fieldPosition_weight_norm h₁⟩
    (fieldPosition_weight_norm h₁)

private theorem fieldPositionMultiplier_ae {b : P → ℝ} (hb : Measurable b)
    (h₁ : ∀ z, b z ∈ Icc (0 : ℝ) 1) (u : H) :
    ⇑(fieldPositionMultiplier b hb h₁ u) =ᵐ[vol] fun z => (b z : ℂ) * u z :=
  lpMultiplier_ae (f := fun z => (b z : ℂ))
    ⟨Complex.continuous_ofReal.measurable.comp hb, 1, fieldPosition_weight_norm h₁⟩
    (fieldPosition_weight_norm h₁) u

private def FieldPositionLimit (c : Constants) (π : SignedPhasePartition n) (B : H →L[ℂ] H) :
    Prop :=
  ∀ u : H, ∃ v : H, Tendsto (fun t : ℝ =>
    let U := fieldPacketPhase vol c (toShell_preserving n).measurable π t
    B (𝓕⁻ (U u)) - 𝓕⁻ (U v)) (cocompact ℝ) (𝓝 0)

namespace FieldPositionLimit

variable {c : Constants} {π : SignedPhasePartition n}

private theorem one (c : Constants) (π : SignedPhasePartition n) :
    FieldPositionLimit c π (1 : H →L[ℂ] H) := by
  intro u
  exact ⟨u, by simp only [one_apply_eq_self, sub_self, tendsto_const_nhds]⟩

private theorem complement {A : H →L[ℂ] H} (h : FieldPositionLimit c π A) :
    FieldPositionLimit c π (1 - A) := by
  intro u
  obtain ⟨v, hv⟩ := h u
  refine ⟨u - v, ?_⟩
  have hn := hv.neg
  simp only [neg_zero] at hn
  refine hn.congr fun t => ?_
  let U := fieldPacketPhase vol c (toShell_preserving n).measurable π t
  let F := Lp.fourierTransformₗᵢ P ℂ
  change -(A (F.symm (U u)) - F.symm (U v)) =
    (1 - A) (F.symm (U u)) - F.symm (U (u - v))
  rw [sub_apply, one_apply_eq_self, map_sub U, map_sub F.symm]
  abel

private theorem comp {A C : H →L[ℂ] H} (hC : FieldPositionLimit c π C)
    (hA : FieldPositionLimit c π A) : FieldPositionLimit c π (C.comp A) := by
  intro u
  obtain ⟨v, hv⟩ := hA u
  obtain ⟨w, hw⟩ := hC v
  refine ⟨w, ?_⟩
  have hb := (C.continuous.tendsto 0).comp hv
  rw [map_zero] at hb
  have hsum := hb.add hw
  rw [zero_add] at hsum
  refine hsum.congr fun t => ?_
  dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [map_sub]
  abel

end FieldPositionLimit

private theorem fieldPosition_toShell_sub (z a : P) :
    toShell (z - a) = toShell z - toShell a := by
  funext i
  rfl

private def fieldPositionPairArgument (c : Constants) (D : ℝ) (i j : Fin n)
    (z : P) : Space3 :=
  (2 * Real.pi / (c.length * D)) • (toShell z i - toShell z j)

private theorem fieldPositionPairArgument_measurable (c : Constants) (D : ℝ) (i j : Fin n) :
    Measurable (fieldPositionPairArgument c D i j) := by
  have hm (k : Fin n) : Measurable (fun z : P => toShell z k) :=
    (measurable_pi_apply k).comp (toShell_preserving n).measurable
  exact ((hm i).sub (hm j)).const_smul (2 * Real.pi / (c.length * D))

private theorem fieldPositionPair (c : Constants) (g : Bump) (D : ℝ) {π : SignedPhasePartition n}
    (hp : FieldMany π) (i j : Fin n) :
    FieldPositionLimit c π
      (fieldPositionMultiplier (fun z => g.g (fieldPositionPairArgument c D i j z))
        (g.g.continuous.measurable.comp (fieldPositionPairArgument_measurable c D i j))
        (fun z => g.bounds (fieldPositionPairArgument c D i j z))) := by
  let s := 2 * Real.pi / (c.length * D)
  let q (r : Space3) := (Pi.single i (s • r) : Shell n) - (Pi.single j (s • r) : Shell n)
  let S (r : Space3) : P := (delayToShellEquiv n).symm (q r)
  let L := fieldPositionPairArgument c D i j
  have hq : Measurable q := by
    have hs (k : Fin n) : Measurable (fun r : Space3 => (Pi.single k (s • r) : Shell n)) := by
      apply Measurable.of_eval
      intro k'
      by_cases hk : k' = k
      · subst k'
        simp only [Pi.single_eq_same]
        exact measurable_id.const_smul s
      · simpa only [Pi.single_eq_of_ne hk] using (measurable_const : Measurable fun _ : Space3 => (0 : Space3))
    exact (hs i).sub (hs j)
  have hS : Measurable S := (delayToShellEquiv n).symm.measurable.comp hq
  have hL := fieldPositionPairArgument_measurable c D i j
  have hS' (r : Space3) : toShell (S r) = q r := (delayToShellEquiv n).apply_symm_apply (q r)
  have had (r : Space3) (z : P) : ⟪S r,z⟫_ℝ = ⟪r,L z⟫_ℝ := by
    have hsingle (k : Fin n) : (∑ l, ⟪(Pi.single k (s • r) : Shell n) l,toShell z l⟫_ℝ) =
        s * ⟪r,toShell z k⟫_ℝ := by
      rw [Finset.sum_eq_single k]
      · simp only [Pi.single_eq_same, real_inner_smul_left]
      · intro l _ hl
        simp only [Pi.single_eq_of_ne hl, inner_zero_left]
      · simp
    rw [delayToShell_inner, hS']
    change (∑ k, ⟪q r k,toShell z k⟫_ℝ) = ⟪r,s • (toShell z i - toShell z j)⟫_ℝ
    simp only [q, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib, hsingle,
      real_inner_smul_right, inner_sub_right, mul_sub]
  let E (p : P) := signedPhaseEnergy c π (toShell p)
  have hE : Measurable E :=
    (signedPhaseEnergy_continuous c π).measurable.comp (toShell_preserving n).measurable
  have hshift (p : P) (r : Space3) : E (p - S r) = signedPhaseEnergy c π (toShell p - q r) := by
    simp only [E, fieldPosition_toShell_sub, hS']
  have hd :
      (∀ p r, E (p - S r) = E p) ∨
        ∀ᵐ p ∂vol, (volume : Measure Space3).map (fun r => E (p - S r)) ≪ (volume : Measure ℝ) := by
    rcases fieldPairShift c hp i j s with hi | ha
    · exact Or.inl fun p r => (hshift p r).trans (hi (toShell p) r)
    · right
      filter_upwards [(toShell_preserving n).quasiMeasurePreserving.ae ha] with p hp'
      simpa only [hshift, q] using hp'
  intro u
  exact fieldPairFourier c g S hS L hL had _ (fieldPositionMultiplier_ae _ _) hE hd u

private def fieldPositionPairWeight (c : Constants) (g : Bump) (D : ℝ)
    (p : Fin n × Fin n) (z : P) : ℝ :=
  1 - g.g (fieldPositionPairArgument c D p.1 p.2 z)

private theorem fieldPositionPairWeight_measurable (c : Constants) (g : Bump) (D : ℝ)
    (p : Fin n × Fin n) : Measurable (fieldPositionPairWeight c g D p) :=
  measurable_const.sub (g.g.continuous.measurable.comp
    (fieldPositionPairArgument_measurable c D p.1 p.2))

private theorem fieldPositionPairWeight_bounds (c : Constants) (g : Bump) (D : ℝ)
    (p : Fin n × Fin n) (z : P) : fieldPositionPairWeight c g D p z ∈ Icc (0 : ℝ) 1 := by
  have h := g.bounds (fieldPositionPairArgument c D p.1 p.2 z)
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

private def fieldPositionProduct (c : Constants) (g : Bump) (D : ℝ)
    (I : Finset (Fin n × Fin n)) : H →L[ℂ] H :=
  fieldPositionMultiplier (fun z => ∏ p ∈ I, fieldPositionPairWeight c g D p z)
    (Finset.measurable_prod I fun p _ => fieldPositionPairWeight_measurable c g D p)
    (fun z =>
      ⟨Finset.prod_nonneg fun p _ => (fieldPositionPairWeight_bounds c g D p z).1,
        Finset.prod_le_one₀ (fun p _ => (fieldPositionPairWeight_bounds c g D p z).1)
          (fun p _ => (fieldPositionPairWeight_bounds c g D p z).2)⟩)

private theorem fieldPositionProduct_ae (c : Constants) (g : Bump) (D : ℝ)
    (I : Finset (Fin n × Fin n)) (u : H) :
    ⇑(fieldPositionProduct c g D I u) =ᵐ[vol]
      fun z => (↑(∏ p ∈ I, fieldPositionPairWeight c g D p z) : ℂ) * u z :=
  fieldPositionMultiplier_ae _ _ u

set_option maxHeartbeats 650000 in
private theorem fieldPositionProduct_limit (c : Constants) (g : Bump) (D : ℝ)
    {π : SignedPhasePartition n} (hp : FieldMany π) (I : Finset (Fin n × Fin n)) :
    FieldPositionLimit c π (fieldPositionProduct c g D I) := by
  induction I using Finset.induction_on with
  | empty =>
    have he : fieldPositionProduct c g D (∅ : Finset (Fin n × Fin n)) = 1 := by
      ext u : 1
      apply Lp.ext
      filter_upwards [fieldPositionProduct_ae c g D (∅ : Finset (Fin n × Fin n)) u] with z hz
      simpa only [Finset.prod_empty, Complex.ofReal_one, one_mul, one_apply_eq_self]
        using hz
    rw [he]
    exact FieldPositionLimit.one c π
  | insert p I hpi ih =>
    let b (z : P) := g.g (fieldPositionPairArgument c D p.1 p.2 z)
    let hb : Measurable b := g.g.continuous.measurable.comp
      (fieldPositionPairArgument_measurable c D p.1 p.2)
    let h₁ (z : P) : b z ∈ Icc (0 : ℝ) 1 := g.bounds (fieldPositionPairArgument c D p.1 p.2 z)
    let B := fieldPositionMultiplier b hb h₁
    have he : fieldPositionProduct c g D (insert p I) = (1 - B).comp (fieldPositionProduct c g D I) := by
      ext u : 1
      let v := fieldPositionProduct c g D I u
      change fieldPositionProduct c g D (insert p I) u = v - B v
      apply Lp.ext
      filter_upwards [fieldPositionProduct_ae c g D (insert p I) u,
        fieldPositionProduct_ae c g D I u, fieldPositionMultiplier_ae hb h₁ v, Lp.coeFn_sub v (B v)]
        with z hl hv hb' hs
      rw [hl, hs, Pi.sub_apply, hb', hv, Finset.prod_insert hpi]
      simp only [fieldPositionPairWeight, b, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [he]
    exact FieldPositionLimit.comp (FieldPositionLimit.complement (fieldPositionPair c g D hp p.1 p.2)) ih

set_option maxHeartbeats 650000 in
/-- The scalar close-position operation has an asymptote on each signed
partition, at both time ends. -/
theorem fieldPositionClose (c : Constants) (g : Bump) {n : ℕ} (D : ℝ)
    {π : SignedPhasePartition n} (hp : FieldMany π)
    (u : Lp ℂ 2 (volume : Measure (Position n))) :
    let U (t : ℝ) := fieldPacketPhase volume c (toShell_preserving n).measurable π t
    ∃ v : Lp ℂ 2 (volume : Measure (Position n)),
      Tendsto (fun t => closeMultiplier c g n D (𝓕⁻ (U t u)) - 𝓕⁻ (U t v)) (cocompact ℝ) (𝓝 0) := by
  let I := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  have he : closeMultiplier c g n D = 1 - fieldPositionProduct c g D I := by
    ext v : 1
    apply Lp.ext
    filter_upwards [closeMultiplier_ae c g D v, fieldPositionProduct_ae c g D I v,
      Lp.coeFn_sub v (fieldPositionProduct c g D I v)] with z hc hp' hs
    change closeMultiplier c g n D v z = (v - fieldPositionProduct c g D I v) z
    rw [hc, hs, Pi.sub_apply, hp']
    simp only [closeWeight, I, fieldPositionPairWeight, fieldPositionPairArgument,
      Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  have h := FieldPositionLimit.complement (fieldPositionProduct_limit c g D hp I)
  rw [← he] at h
  exact h u

end QG.Scalar.Scattering
