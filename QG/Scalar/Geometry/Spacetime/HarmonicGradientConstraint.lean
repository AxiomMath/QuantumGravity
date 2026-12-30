import QG.Scalar.Fields.Slices.ADMCompactWaveSolve
import QG.Scalar.Fields.Slices.ADMGradientDefect
import QG.Scalar.Fields.Slices.ADMCompactGradientConstraint

/-! The derivative constraint of the recovered harmonic coordinate obeys
a homogeneous first-order transport equation. -/

noncomputable section

open Filter Set Matrix
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Geometry
open ScalarModel Fields

private theorem normal_dot_axis (V : Axis → ℝ) (k : Axis) :
    (fun i => axis k i) ⬝ᵥ V = V k := by
  simp [dotProduct, axis]

theorem admHarmonic_value_gradient {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {g : Metric4} {U : Four → ADMFirstOrderState} {p : Four} {F : ℝ}
    (hEq : admWaveStateD U 0 p + ∑ k : Axis, admWaveSymbol (h p) (N p) (V p)
      (fun i => axis k i) (admWaveStateD U k.succ p) = admScalarLower g N V p (U p) + admScalarForcing (N p) F) :
    admNormalD V (fun q => (U q).2.2) p = N p * (U p).1 ∧
      ∀ i, admNormalD V (fun q => (U q).2.1 i) p =
        N p * d4 (fun q => (U q).1) i.succ p + d4 N i.succ p * (U p).1 +
          ∑ k, d4 (fun q => V q k) i.succ p * (U p).2.1 k := by
  rw [admScalarLower_apply] at hEq
  constructor
  · have he := congrArg (fun z : ADMFirstOrderState => z.2.2) hEq
    simp only [Prod.snd_add, Prod.snd_sum, admWaveStateD, admWaveSymbol,
      admScalarForcing, add_zero, normal_dot_axis, neg_mul, Finset.sum_neg_distrib] at he
    simpa only [admNormalD, sub_eq_add_neg] using he
  · intro i
    have he := congrArg (fun z : ADMFirstOrderState => z.2.1 i) hEq
    simp only [Prod.snd_add, Prod.snd_sum, Prod.fst_add, Prod.fst_sum, Finset.sum_apply,
      Pi.add_apply, admWaveStateD, admWaveSymbol, admScalarForcing, Pi.zero_apply, add_zero, normal_dot_axis,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] at he
    have hv : (∑ k : Axis, (N p * d4 (fun q => (U q).1) k.succ p) * axis k i) =
      N p * d4 (fun q => (U q).1) i.succ p := by
      simp [axis, mul_ite]
    rw [hv] at he
    unfold admNormalD
    linarith only [he]


set_option maxHeartbeats 1500000 in
/-- Recover the gradient constraint and the normal derivative from the raw
system on both sides of an interior Cauchy date. -/
theorem admHarmonic_recoverState {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {K : Set Four} (A : ADMCompactExtension G N V K) {a t b : ℝ} (hat : a < t) (htb : t < b)
    {U : Four → ADMFirstOrderState} {F : Function4}
    (hU : ContDiffOn ℝ ∞ U (Ioo a b ×ˢ univ))
    (hI : ∀ x j, (U (t,x)).2.1 j = d4 (fun p => (U p).2.2) j.succ (t,x))
    (hEq : ∀ p ∈ Ioo a b ×ˢ (univ : Set Space3),
      admWaveStateD U 0 p + ∑ k : Axis, admWaveSymbol (A.inverseSpatial p)⁻¹
        (A.lapse p) (A.shift p) (fun i => axis k i) (admWaveStateD U k.succ p) =
        admScalarLower A.metric A.lapse A.shift p (U p) + admScalarForcing (A.lapse p) (F p)) :
    ∀ p ∈ Ioo a b ×ˢ (univ : Set Space3),
      U p = admScalarWaveState A.lapse A.shift (fun q => (U q).2.2) p := by
  let S : Set Four := Ioo a b ×ˢ univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  let u : Function4 := fun q => (U q).2.2
  let B : Function4 := fun q => (U q).1
  let w (j : Axis) : Function4 := fun q => (U q).2.1 j
  let D (j : Axis) : Function4 := fun q => w j q - d4 u j.succ q
  have hu : ContDiffOn ℝ ∞ u S := contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hU)
  have hB : ContDiffOn ℝ ∞ B S := contDiff_fst.comp_contDiffOn hU
  have hw (j : Axis) : ContDiffOn ℝ ∞ (w j) S :=
    (contDiff_apply ℝ ℝ j).comp_contDiffOn
      (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hU))
  have hD (j : Axis) : ContDiffOn ℝ 1 (D j) S :=
    ((hw j).sub ((hu.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const)).of_le (by simp)
  have hv (p : Four) (hp : p ∈ S) : admNormalD A.shift u p = A.lapse p * B p :=
    (admHarmonic_value_gradient (h := fun q => (A.inverseSpatial q)⁻¹) (N := A.lapse)
      (V := A.shift) (U := U) (hEq p hp)).1
  have he (p : Four) (hp : p ∈ S) (j : Axis) :
      admNormalD A.shift (D j) p = ∑ k, d4 (fun q => A.shift q k) j.succ p * D k p := by
    have hNear := hS.mem_nhds hp
    exact admGradientDefect_transport
      (fun k => (A.shift_smooth k).differentiable (by simp) p)
      (A.lapse_smooth.differentiable (by simp) p)
      ((hB.contDiffAt hNear).differentiableAt (by simp))
      ((hu.contDiffAt hNear).of_le (by simp))
      (fun k => ((hw k).contDiffAt hNear).differentiableAt (by simp))
      (Filter.mem_of_superset hNear fun q hq => hv q hq)
      (admHarmonic_value_gradient (h := fun q => (A.inverseSpatial q)⁻¹) (N := A.lapse)
      (V := A.shift) (U := U) (hEq p hp)).2 j
  have hzero (x : Space3) (j : Axis) : D j (t,x) = 0 := sub_eq_zero.mpr (hI x j)
  intro p hp
  have hDp (j : Axis) : D j p = 0 := by
    rcases le_total t p.1 with htp | hpt
    · exact A.gradientDefect_zero (D := D) (lo := a) (hi := b) (a := t) (b := p.1) true
        hat hp.1.2 hD hzero
        (fun q hq k => he q ⟨⟨hat.trans_le hq.1,hq.2.trans_lt hp.1.2⟩,mem_univ _⟩ k)
        (p := p) ⟨htp,le_rfl⟩ j
    · exact A.gradientDefect_zero (D := D) (lo := a) (hi := b) (a := p.1) (b := t) false
        hp.1.1 htb hD hzero
        (fun q hq k => he q ⟨⟨hp.1.1.trans_le hq.1,hq.2.trans_lt htb⟩,mem_univ _⟩ k)
        (p := p) ⟨le_rfl,hpt⟩ j
  apply Prod.ext
  · exact (div_eq_iff (A.lapse_pos p).ne').mpr (by rw [hv p hp, mul_comm]) |>.symm
  · exact Prod.ext (funext fun j => sub_eq_zero.mp (hDp j)) rfl

end QG.Scalar.Geometry
