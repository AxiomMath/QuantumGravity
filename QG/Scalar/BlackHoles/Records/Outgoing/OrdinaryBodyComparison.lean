import QG.Scalar.BlackHoles.Records.Outgoing.BodyPulseCancellation
import QG.Scalar.BlackHoles.Records.Outgoing.PrepinWaitOrdinary

/-! Ordinary comparison for the exact installed unitary with a scalar
antiderivative of the residual budget. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven QG.Canonical.BodyLaunch
open QG.Scalar.Binding.ReceiptEvolutionGraph (evolution_mul evolution_initial
  evolution_continuous evolution_source_continuous)
open QG.Scalar.Fields (inverse_unitary_column_deriv)
open private prepinKitGroup prepinMinusI_re prepinScheduleCoefficient prepinSchedule_selfAdjoint
  from QG.Scalar.BlackHoles.Records.Outgoing.PrepinWaitOrdinary

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

theorem prepinOrdinary_compose (Y : Engine E) (a t b : ℝ) (v : E.kit.H.E) :
    prepinOrdinary Y t b (prepinOrdinary Y a t v) = prepinOrdinary Y a b v :=
  evolution_mul _ _ _ _ _ a t b v

private theorem prepinOrdinary_initial (Y : Engine E) (t : ℝ) (v : E.kit.H.E) :
    prepinOrdinary Y t t v = v :=
  evolution_initial _ _ _ _ _ t v

private theorem prepinOrdinary_source_deriv (Y : Engine E) (b t : ℝ)
    {v H : E.kit.H.E}
    (hbare : HasDerivAt (fun s : ℝ => E.kit.free (c.length * s) v) ((-Complex.I) • H) 0) :
    HasDerivAt (fun s => prepinOrdinary Y s b v)
      (prepinOrdinary Y t b (Complex.I • (H + Y.schedule t v))) t := by
  let U := prepinOrdinary Y t
  have hU (v : E.kit.H.E) : Continuous (fun s => U s v) :=
    evolution_continuous _ _ _ _ _ t v
  have hUt : (U t).symm v = v := by
    apply (U t).injective
    rw [LinearIsometryEquiv.apply_symm_apply, prepinOrdinary_initial]
  have hdu : HasDerivAt (fun s => U s v) ((-Complex.I) • (H + Y.schedule t v)) t := by
    have ht' : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hstep : HasDerivAt (fun s => U (t + s) v)
        ((-Complex.I) • (H + Y.schedule t v)) (t - t) := by
      simpa only [sub_self] using prepinOrdinary_hasDerivAt Y t hbare
    have hd := hstep.scomp (h := fun s : ℝ => s - t) t ht'
    simpa only [Function.comp_def, add_sub_cancel, one_smul, U, show ∀ s : ℝ, t + (s - t) = s by
      intro s; ring] using hd
  have hinv := inverse_unitary_column_deriv (U := U) (v := fun _ => v)
    (fun w => (hU w).continuousAt) (by simpa only [hUt] using hdu) (hasDerivAt_const t v)
  have hsign : (U t).symm (0 - (-Complex.I) • (H + Y.schedule t v)) =
      Complex.I • (H + Y.schedule t v) := by
    rw [zero_sub, neg_smul, neg_neg]
    apply (U t).injective
    rw [LinearIsometryEquiv.apply_symm_apply, prepinOrdinary_initial]
  rw [hsign] at hinv
  let L := (prepinOrdinary Y t b).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hd := L.hasFDerivAt.comp_hasDerivAt t hinv
  change HasDerivAt (fun s => L ((U s).symm v))
    (L (Complex.I • (H + Y.schedule t v))) t at hd
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  change prepinOrdinary Y s b v = prepinOrdinary Y t b ((U s).symm v)
  symm
  rw [← prepinOrdinary_compose Y t s b ((U s).symm v), LinearIsometryEquiv.apply_symm_apply]

private theorem ordinaryMovingColumn_deriv {K : Hilbert} {U : ℝ → Unitary K K}
    {ψ : ℝ → K.E} {t : ℝ} {S : Set ℝ} {p q : K.E}
    (hU : ∀ a, ContinuousAt (fun s => U s a) t)
    (hψ : HasDerivWithinAt ψ p S t)
    (hfix : HasDerivAt (fun s => U s (ψ t)) q t) :
    HasDerivWithinAt (fun s => U s (ψ s)) (q + U t p) S t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hψ ⊢
  have hfix' := hasDerivWithinAt_iff_tendsto_slope.mp (hfix.hasDerivWithinAt (s := S))
  have hu (a : K.E) := (hU a).tendsto.mono_left (nhdsWithin_le_nhds (s := S \ {t}))
  refine (hfix'.add (QG.Boson.unitary_tendsto_apply hu hψ)).congr fun s => ?_
  simp only [slope_def_module]
  rw [map_real_smul (U s) (U s).continuous, map_sub, ← smul_add]
  abel_nf

private theorem prepinOrdinary_rotated_deriv (Y : Engine E) (b : ℝ)
    {ψ : ℝ → E.kit.H.E} {t : ℝ} {S : Set ℝ} {H e : E.kit.H.E}
    (hbare : HasDerivAt (fun s : ℝ => E.kit.free (c.length * s) (ψ t)) ((-Complex.I) • H) 0)
    (hψ : HasDerivWithinAt ψ ((-Complex.I) • (H + Y.schedule t (ψ t)) + e) S t) :
    HasDerivWithinAt (fun s => prepinOrdinary Y s b (ψ s)) (prepinOrdinary Y t b e) S t := by
  have hc (v : E.kit.H.E) : Continuous (fun s => prepinOrdinary Y s b v) :=
    evolution_source_continuous _ _ _ _ _ b v
  have hd := ordinaryMovingColumn_deriv (fun a => (hc a).continuousAt) hψ
    (prepinOrdinary_source_deriv Y b t hbare)
  rw [← map_add, ← add_assoc, neg_smul, add_neg_cancel, zero_add] at hd
  exact hd

/-- Integrate a pointwise ordinary Schrödinger defect against a scalar
primitive of its norm majorant. A remaining graph defect or a suppressed
control is included in the same pointwise bound. -/
theorem prepinOrdinary_residual_primitive (Y : Engine E) {a b : ℝ} (hab : a ≤ b)
    (v : E.kit.H.E) {ψ H : ℝ → E.kit.H.E} {price budget : ℝ → ℝ}
    (hprice : ∀ q, HasDerivAt budget (price q) q)
    (hbare : ∀ q ∈ Icc a b,
      HasDerivAt (fun s : ℝ => E.kit.free (c.length * s) (ψ q)) ((-Complex.I) • H q) 0)
    (hres : ∀ q ∈ Icc a b, ∃ e,
      HasDerivWithinAt ψ ((-Complex.I) • (H q + Y.schedule q (ψ q)) + e) (Icc a b) q ∧
      ‖e‖ ≤ price q) :
    ‖prepinOrdinary Y a b v - ψ b‖ ≤ ‖v - ψ a‖ + (budget b - budget a) := by
  classical
  let f := fun q => prepinOrdinary Y a b v - prepinOrdinary Y q b (ψ q)
  let e := fun q => if hq : q ∈ Icc a b then (hres q hq).choose else 0
  let f' := fun q => -(prepinOrdinary Y q b (e q))
  have hderiv (q : ℝ) (hq : q ∈ Icc a b) : HasDerivWithinAt f (f' q) (Icc a b) q := by
    have hx := (hres q hq).choose_spec.1
    have hh := prepinOrdinary_rotated_deriv Y b (hbare q hq) hx
    simpa only [f, f', e, dite_eq_left hq] using hh.const_sub (prepinOrdinary Y a b v)
  let B := fun q => ‖v - ψ a‖ + (budget q - budget a)
  have hB (q : ℝ) : HasDerivAt B (price q) q := ((hprice q).sub_const _).const_add _
  have ha : ‖f a‖ ≤ B a := by
    dsimp only [f, B]
    rw [← map_sub, LinearIsometryEquiv.norm_map, sub_self, add_zero]
  have hr (q : ℝ) (hq : q ∈ Ico a b) : HasDerivWithinAt f (f' q) (Ici q) q := by
    apply (hderiv q (Ico_subset_Icc_self hq)).mono_of_mem_nhdsWithin
    rw [← nhdsWithin_Icc_eq_nhdsGE hq.2]
    exact mem_of_superset self_mem_nhdsWithin (Icc_subset_Icc_left hq.1)
  have hf (q : ℝ) (hq : q ∈ Ico a b) : ‖f' q‖ ≤ price q := by
    have hq' := Ico_subset_Icc_self hq
    simpa only [f', e, norm_neg, LinearIsometryEquiv.norm_map, dite_eq_left hq'] using
      (hres q hq').choose_spec.2
  have hb := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun q hq => (hderiv q hq).continuousWithinAt) hr ha hB hf (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  simpa only [f, B, prepinOrdinary_initial] using hb

end QG.Scalar.Records
