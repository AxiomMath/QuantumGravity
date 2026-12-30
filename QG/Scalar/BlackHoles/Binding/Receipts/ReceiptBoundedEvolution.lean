import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
import QG.Scalar.Integration.Operations.Admission
import QG.Scalar.Scattering.Collision.Generators.BoundedInteraction
import QG.Spectral.Continuous
import QG.Recognition.TimeAverage

/-! The bounded ordered drive on the receipt apparatus, with arbitrary initial time. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Interval NNReal Topology
open QG.ScalarModel

namespace QG.Scalar.Binding.ReceiptBoundedEvolution

open QG.Scalar.Scattering.StrongVolterra (Coefficient)
open QG.Scalar.Scattering

section Propagator

variable {H : Hilbert}

private def shifted (K : Coefficient H) (a : ℝ) : Coefficient H where
  op t := K.op (t + a)
  bound := K.bound
  norm_le t := K.norm_le (t + a)
  continuous v := (K.continuous v).comp (continuous_id.add continuous_const)

private def orbit (K : Coefficient H) (a : ℝ) (v : H.E) (t : ℝ) : H.E :=
  (shifted K a).solve v (t - a)

private theorem orbit_initial (K : Coefficient H) (a : ℝ) (v : H.E) :
    orbit K a v a = v := by
  rw [orbit, sub_self, Coefficient.solve_zero_time]

private theorem orbit_deriv (K : Coefficient H) (a : ℝ) (v : H.E) (t : ℝ) :
    HasDerivAt (orbit K a v) (K.op t (orbit K a v t)) t := by
  change HasDerivAt (fun s => (shifted K a).solve v (s - a)) _ t
  have hd := ((shifted K a).hasDerivAt_solve v (t - a)).comp_sub_const t a
  simpa only [shifted, sub_add_cancel, orbit] using hd

private theorem orbit_compose (K : Coefficient H) (a s t : ℝ) (v : H.E) :
    orbit K s (orbit K a v s) t = orbit K a v t :=
  congrFun (K.solution_unique (t₀ := s) (orbit_deriv K s (orbit K a v s))
    (orbit_deriv K a v) (orbit_initial K s (orbit K a v s))) t

private theorem orbit_norm (K : Coefficient H)
    (hK : ∀ t v, (⟪v, K.op t v⟫_ℂ).re = 0) (a t : ℝ) (v : H.E) :
    ‖orbit K a v t‖ = ‖v‖ := by
  let : InnerProductSpace ℝ H.E := InnerProductSpace.rclikeToReal ℂ H.E
  have h (r : ℝ) : HasDerivAt (fun s => ‖orbit K a v s‖ ^ 2) 0 r := by
    have hd := (orbit_deriv K a v r).norm_sq
    change HasDerivAt _ (2 * inner ℝ (orbit K a v r) (K.op r (orbit K a v r))) r at hd
    rw [real_inner_eq_re_inner ℂ] at hd
    change HasDerivAt _ (2 * (⟪orbit K a v r, K.op r (orbit K a v r)⟫_ℂ).re) r at hd
    simpa only [hK, mul_zero] using hd
  have he := is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt)
    (fun r => (h r).deriv) t a
  rw [orbit_initial] at he
  nlinarith [norm_nonneg (orbit K a v t), norm_nonneg v]

private def orbitIsometry (K : Coefficient H)
    (hK : ∀ t v, (⟪v, K.op t v⟫_ℂ).re = 0) (a t : ℝ) : Iso H H where
  toFun v := orbit K a v t
  map_add' u v := (shifted K a).solve_add u v (t - a)
  map_smul' z v := (shifted K a).solve_smul z v (t - a)
  norm_map' := orbit_norm K hK a t

/-- The two-time unitary propagator of a uniformly bounded, strongly continuous
coefficient with vanishing real quadratic form. -/
def propagator (K : Coefficient H) (hK : ∀ t v, (⟪v, K.op t v⟫_ℂ).re = 0)
    (a t : ℝ) : Unitary H H :=
  LinearIsometryEquiv.ofSurjective (orbitIsometry K hK a t) fun v =>
    ⟨orbit K t v a, (orbit_compose K t a t v).trans (orbit_initial K t v)⟩

theorem propagator_initial (K : Coefficient H)
    (hK : ∀ t v, (⟪v, K.op t v⟫_ℂ).re = 0) (a : ℝ) (v : H.E) :
    propagator K hK a a v = v :=
  orbit_initial K a v

theorem propagator_mul (K : Coefficient H)
    (hK : ∀ t v, (⟪v, K.op t v⟫_ℂ).re = 0) (a s t : ℝ) (v : H.E) :
    propagator K hK s t (propagator K hK a s v) = propagator K hK a t v :=
  orbit_compose K a s t v

theorem propagator_deriv (K : Coefficient H)
    (hK : ∀ t v, (⟪v, K.op t v⟫_ℂ).re = 0) (a t : ℝ) (v : H.E) :
    HasDerivAt (fun s => propagator K hK a s v) (K.op t (propagator K hK a t v)) t :=
  orbit_deriv K a v t

theorem propagator_continuous (K : Coefficient H)
    (hK : ∀ t v, (⟪v, K.op t v⟫_ℂ).re = 0) (a : ℝ) (v : H.E) :
    Continuous (fun t => propagator K hK a t v) :=
  continuous_iff_continuousAt.mpr fun t => (propagator_deriv K hK a t v).continuousAt

/-- The strong integral formula holds from arbitrary initial time, in either orientation. -/
theorem propagator_integral (K : Coefficient H)
    (hK : ∀ t v, (⟪v, K.op t v⟫_ℂ).re = 0) (a t : ℝ) (v : H.E) :
    propagator K hK a t v = v + ∫ s in a..t, K.op s (propagator K hK a s v) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => propagator_deriv K hK a s v)
    ((K.continuous_apply (propagator_continuous K hK a v)).intervalIntegrable a t),
    propagator_initial, add_sub_cancel]

end Propagator

section Interaction

variable {H : Hilbert}

private def interaction (G : BoundedInteraction.Group H) (D : Coefficient H) (z : ℂ) (a : ℝ) : Coefficient H where
  op t := z • (unitaryOp (G.U (a - t))).comp ((D.op t).comp (unitaryOp (G.U (t - a))))
  bound := ‖z‖₊ * D.bound
  norm_le t := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖z • G.U (a - t) (D.op t (G.U (t - a) v))‖ ≤ (‖z‖ * (D.bound : ℝ)) * ‖v‖
    rw [norm_smul, (G.U (a - t)).norm_map, mul_assoc, ← (G.U (t - a)).norm_map v]
    exact mul_le_mul_of_nonneg_left ((D.op t).le_of_opNorm_le (D.norm_le t) _) (norm_nonneg z)
  continuous v := by
    change Continuous (fun t => z • G.U (a - t) (D.op t (G.U (t - a) v)))
    exact continuous_const.smul (G.continuous_joint.comp ((continuous_const.sub continuous_id).prodMk
      (D.continuous_apply ((G.continuous v).comp (continuous_id.sub continuous_const)))))

private theorem interaction_apply (G : BoundedInteraction.Group H) (D : Coefficient H) (z : ℂ) (a t : ℝ) (v : H.E) :
    (interaction G D z a).op t v = z • G.U (a - t) (D.op t (G.U (t - a) v)) := rfl

private theorem interaction_realInner (G : BoundedInteraction.Group H) (D : Coefficient H)
    (hD : ∀ t, IsSelfAdjoint (D.op t)) {z : ℂ} (hz : z.re = 0) (a t : ℝ) (v : H.E) :
    (⟪v, (interaction G D z a).op t v⟫_ℂ).re = 0 := by
  let w := G.U (t - a) v
  have he : ⟪w, D.op t w⟫_ℂ = ⟪D.op t w, w⟫_ℂ := by
    rw [← (D.op t).adjoint_inner_right, (hD t).adjoint_eq]
  have him : (⟪w, D.op t w⟫_ℂ).im = 0 := by
    have h := congrArg Complex.im (he.trans (inner_conj_symm (D.op t w) w).symm)
    rw [Complex.conj_im] at h
    linarith
  have hw := (G.U (t - a)).inner_map_map v (G.U (a - t) (D.op t w))
  rw [G.add, show t - a + (a - t) = 0 by ring, G.zero] at hw
  rw [interaction_apply, inner_smul_right]
  change (z * ⟪v, G.U (a - t) (D.op t w)⟫_ℂ).re = 0
  rw [← hw]
  change (z * ⟪w, D.op t w⟫_ℂ).re = 0
  simp [Complex.mul_re, hz, him]

private def clipped (V : ℝ → Op H) {a b : ℝ} (hab : a ≤ b) {B : ℝ≥0}
    (hB : ∀ t ∈ Icc a b, ‖V t‖ ≤ B)
    (hV : ∀ v, ContinuousOn (fun t => V t v) (Icc a b)) : Coefficient H where
  op t := V (projIcc a b hab t)
  bound := B
  norm_le t := hB _ (projIcc a b hab t).property
  continuous v :=
    (continuousOn_iff_continuous_domRestrict.mp (hV v)).comp continuous_projIcc

private theorem clipped_of_mem (V : ℝ → Op H) {a b : ℝ} (hab : a ≤ b) {B : ℝ≥0}
    (hB : ∀ t ∈ Icc a b, ‖V t‖ ≤ B)
    (hV : ∀ v, ContinuousOn (fun t => V t v) (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    (clipped V hab hB hV).op t = V t := by
  change V (projIcc a b hab t) = V t
  rw [projIcc_of_mem hab ht]

end Interaction

section Apparatus

variable {c : Constants} {x : Realized c}

/-- A strongly continuous, uniformly bounded self-adjoint drive on the full
apparatus has a strongly continuous unitary evolution on the whole pulse interval. -/
theorem exists_evolved_of_strong (P : Apparatus x)
    (hFree : ∀ v, Continuous (fun t => P.free t v))
    {V : ℝ → Op P.H} {a b : ℝ} (hab : a ≤ b) {B : ℝ≥0}
    (hB : ∀ t ∈ Icc a b, ‖V t‖ ≤ B)
    (hV : ∀ v, ContinuousOn (fun t => V t v) (Icc a b))
    (hself : ∀ t ∈ Icc a b, IsSelfAdjoint (V t)) :
    ∃ U : ℝ → Unitary P.H P.H, Evolved P V a b U ∧ ∀ v, Continuous (fun t => U t v) := by
  let G : BoundedInteraction.Group P.H := ⟨P.free, QG.Scalar.Integration.apparatus_free_add P, hFree⟩
  let D := clipped V hab hB hV
  let z : ℂ := -Complex.I / c.hbar
  have hz : z.re = 0 := by simp [z, Complex.div_re]
  let K := interaction G D z a
  have hD (t : ℝ) : IsSelfAdjoint (D.op t) := hself _ (projIcc a b hab t).property
  have hK (t : ℝ) (v : P.H.E) : (⟪v, K.op t v⟫_ℂ).re = 0 :=
    interaction_realInner G D hD hz a t v
  let Q := propagator K hK a
  let U (t : ℝ) := (Q t).trans (G.U (t - a))
  have hU (v : P.H.E) : Continuous (fun t => U t v) :=
    G.continuous_joint.comp ((continuous_id.sub continuous_const).prodMk
      (propagator_continuous K hK a v))
  have hback (t : ℝ) (v : P.H.E) : P.free (a - t) (U t v) = Q t v := by
    change G.U (a - t) (G.U (t - a) (Q t v)) = Q t v
    rw [G.add, show a - t + (t - a) = 0 by ring, G.zero]
  refine ⟨U, ⟨hab, hself, ?_⟩, hU⟩
  intro t ht v
  let f (s : ℝ) := P.free (a - s) (V s (U s v))
  let g (s : ℝ) := P.free (a - s) (D.op s (U s v))
  have hg : Continuous g :=
    G.continuous_joint.comp ((continuous_const.sub continuous_id).prodMk
      (D.continuous_apply (hU v)))
  have hfg : EqOn g f (uIcc a t) := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    change P.free (a - s) (D.op s (U s v)) = P.free (a - s) (V s (U s v))
    rw [show D.op s = V s from clipped_of_mem V hab hB hV ⟨hs.1, hs.2.trans ht.2⟩]
  change IntervalIntegrable f volume a t ∧ P.free (a - t) (U t v) = v + z • ∫ s in a..t, f s
  refine ⟨(hg.intervalIntegrable a t).congr (hfg.mono uIoc_subset_uIcc), ?_⟩
  rw [hback, ← intervalIntegral.integral_congr hfg, ← intervalIntegral.integral_smul]
  exact propagator_integral K hK a t v

end Apparatus

section Receipt

open QG.ScalarModel.BH QG.ScalarModel.BH.Body

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₀ a₁ : ℝ} {l : Catch s R T a₀ a₁} {H : Null.Harmonics}

/-- The free motion on the swap's full charged apparatus is strongly continuous. -/
theorem free_continuous (W : Swap x H l) (v : W.kit.H.E) :
    Continuous (fun t => W.kit.free t v) := by
  let E := ReceiptFreeCharge.ofSwap W
  have he (t : ℝ) : W.kit.free t v = E.total.bounded (forward c.hbar t) v :=
    (DFunLike.congr_fun (E.free t) v).symm
  simp_rw [he]
  refine QG.Spectral.continuousBoundedOrbit E.total v (c := 1) ?_ zero_le_one
    (fun t e => (QG.Recognition.forwardNorm c.hbar t e).le)
  unfold Function.uncurry forward
  fun_prop

/-- Existence on every prefix of the closed pulse interval for the actual
charged swap, with the norm bound furnished by the norm-continuous drive. -/
theorem exists_evolved (W : Swap x H l) {V : ℝ → Op W.kit.H} {a b : ℝ}
    (hab : a ≤ b) (hV : ContinuousOn V (Icc a b))
    (hself : ∀ t ∈ Icc a b, IsSelfAdjoint (V t)) :
    ∃ U : ℝ → Unitary W.kit.H W.kit.H,
      Evolved W.kit V a b U ∧ ∀ v, Continuous (fun t => U t v) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  refine exists_evolved_of_strong W.kit (free_continuous W) hab (B := B.toNNReal) ?_ ?_ hself
  · intro t ht
    exact (hB t ht).trans (Real.le_coe_toNNReal B)
  · intro v
    exact hV.clm_apply continuousOn_const

end Receipt

end QG.Scalar.Binding.ReceiptBoundedEvolution
