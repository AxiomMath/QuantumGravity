import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptBoundedEvolution
import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Graph transport for a time-dependent bounded receipt drive. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace Interval NNReal Topology
open QG.ScalarModel QG.Recognition

namespace QG.Scalar.Binding.ReceiptEvolutionGraph

open QG.Scalar.Scattering
open StrongVolterra (Coefficient)
open ReceiptBoundedEvolution (propagator propagator_initial propagator_mul
  propagator_deriv propagator_continuous)
open private interaction interaction_realInner interaction_apply
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptBoundedEvolution
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

section Evolution

variable {H : Hilbert} (G : BoundedInteraction.Group H) (z : ℂ) (hz : z.re = 0)
  (D : Coefficient H) (hD : ∀ t, IsSelfAdjoint (D.op t))

private def rotating (a t : ℝ) : Unitary H H :=
  (G.U (-a)).trans (propagator (interaction G D z 0)
    (interaction_realInner G D hD hz 0) a t)

/-- The physical two-time evolution, with the free motion factored at both ends. -/
def evolution (a t : ℝ) : Unitary H H :=
  (rotating G z hz D hD a t).trans (G.U t)

theorem evolution_initial (a : ℝ) (v : H.E) : evolution G z hz D hD a a v = v := by
  simp only [evolution, rotating, LinearIsometryEquiv.trans_apply, propagator_initial]
  rw [G.add, add_neg_cancel, G.zero]

theorem evolution_mul (a s t : ℝ) (v : H.E) :
    evolution G z hz D hD s t (evolution G z hz D hD a s v) =
      evolution G z hz D hD a t v := by
  simp only [evolution, rotating, LinearIsometryEquiv.trans_apply, G.neg_apply, propagator_mul]

private theorem rotating_deriv (a t : ℝ) (v : H.E) :
    HasDerivAt (fun s => rotating G z hz D hD a s v)
      ((interaction G D z 0).op t (rotating G z hz D hD a t v)) t :=
  propagator_deriv _ (interaction_realInner G D hD hz 0) a t _

private theorem rotating_continuous (a : ℝ) (v : H.E) :
    Continuous (fun t => rotating G z hz D hD a t v) :=
  propagator_continuous _ (interaction_realInner G D hD hz 0) a _

private theorem rotating_symm_continuous (a : ℝ) (v : H.E) :
    Continuous (fun t => (rotating G z hz D hD a t).symm v) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_unitary_symm_apply
    (fun u => (rotating_continuous G z hz D hD a u).continuousAt) v

theorem evolution_continuous (a : ℝ) (v : H.E) :
    Continuous (fun t => evolution G z hz D hD a t v) :=
  G.continuous_joint.comp (continuous_id.prodMk (rotating_continuous G z hz D hD a v))

private theorem evolution_symm_apply (a t : ℝ) (v : H.E) :
    (evolution G z hz D hD a t).symm v = evolution G z hz D hD t a v := by
  apply (evolution G z hz D hD a t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, evolution_mul, evolution_initial]

private theorem rotating_transport (a s t : ℝ) (v : H.E) :
    evolution G z hz D hD a t ((rotating G z hz D hD a s).symm (G.U (-s) v)) =
      evolution G z hz D hD s t v := by
  have he : (rotating G z hz D hD a s).symm (G.U (-s) v) =
      (evolution G z hz D hD a s).symm v := by
    apply (evolution G z hz D hD a s).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change G.U s (rotating G z hz D hD a s ((rotating G z hz D hD a s).symm
      (G.U (-s) v))) = v
    rw [LinearIsometryEquiv.apply_symm_apply, G.add, add_neg_cancel, G.zero]
  rw [he, evolution_symm_apply, evolution_mul]

theorem evolution_source_continuous (t : ℝ) (v : H.E) :
    Continuous (fun a => evolution G z hz D hD a t v) := by
  have he (a : ℝ) : evolution G z hz D hD a t v =
      evolution G z hz D hD 0 t ((evolution G z hz D hD 0 a).symm v) := by
    rw [evolution_symm_apply, evolution_mul]
  simp_rw [he]
  refine (evolution G z hz D hD 0 t).continuous.comp ?_
  exact continuous_iff_continuousAt.mpr fun _ => tendsto_unitary_symm_apply
    (fun u => (evolution_continuous G z hz D hD 0 u).continuousAt) v

/-- Duhamel comparison on the exact columns. The integral uses the signed limits
and the generator difference is applied to the second evolution's column. -/
theorem evolution_difference (D' : Coefficient H) (hD' : ∀ t, IsSelfAdjoint (D'.op t))
    (a t : ℝ) (v : H.E) :
    evolution G z hz D' hD' a t v - evolution G z hz D hD a t v =
      z • ∫ s in a..t, evolution G z hz D hD s t ((D'.op s - D.op s)
        (evolution G z hz D' hD' a s v)) := by
  let U := rotating G z hz D hD a
  let V := rotating G z hz D' hD' a
  let A := interaction G D z 0
  let B := interaction G D' z 0
  let diff (s : ℝ) := B.op s (V s v) - A.op s (V s v)
  have hc : Continuous diff :=
    (B.continuous_apply (rotating_continuous G z hz D' hD' a v)).sub
      (A.continuous_apply (rotating_continuous G z hz D' hD' a v))
  have heq := QG.Scalar.Fields.strong_unitary_comparison a t v
    (rotating_deriv G z hz D hD a) (rotating_deriv G z hz D' hD' a)
    (show U a v = V a v by
      simp only [U, V, rotating, LinearIsometryEquiv.trans_apply, propagator_initial])
    hc.continuousOn
  let L : Op H := unitaryOp (evolution G z hz D hD a t)
  let f (s : ℝ) := (U s).symm (diff s)
  have hf : Continuous f :=
    continuousAction (fun s => (U s).symm) (rotating_symm_continuous G z hz D hD a) hc
  have hmap := congrArg L heq
  change L ((U t).symm (V t v) - v) = L (∫ s in a..t, f s) at hmap
  rw [map_sub, ← L.intervalIntegral_comp_comm (hf.intervalIntegrable a t)] at hmap
  have hLt : L ((U t).symm (V t v)) = evolution G z hz D' hD' a t v := by
    change G.U t (U t ((U t).symm (V t v))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hLt] at hmap
  change _ - evolution G z hz D hD a t v = _ at hmap
  rw [hmap, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  change evolution G z hz D hD a t ((U s).symm (diff s)) = _
  have hd : diff s =
      z • G.U (-s) ((D'.op s - D.op s) (evolution G z hz D' hD' a s v)) := by
    simp only [diff, A, B, interaction_apply, zero_sub, sub_zero, ← smul_sub, ← map_sub,
      sub_apply]
    rfl
  rw [hd, map_smul, map_smul, rotating_transport]

end Evolution

section Shifts

variable {H : Hilbert} (G : BoundedInteraction.Group H) (z : ℂ) (hz : z.re = 0)
  (D : Coefficient H) (hD : ∀ t, IsSelfAdjoint (D.op t))

private def shiftDrive (D : Coefficient H) (h : ℝ) : Coefficient H where
  op t := D.op (t + h)
  bound := D.bound
  norm_le t := D.norm_le (t + h)
  continuous v := (D.continuous v).comp (continuous_id.add continuous_const)

include hD in
private theorem shiftDrive_selfAdjoint (h : ℝ) (t : ℝ) :
    IsSelfAdjoint ((shiftDrive D h).op t) := hD (t + h)

private theorem shift_interaction (h t : ℝ) (w : H.E) :
    (interaction G (shiftDrive D h) z 0).op t (G.U h w) =
      G.U h ((interaction G D z 0).op (t + h) w) := by
  simp only [interaction_apply, zero_sub, sub_zero, shiftDrive, map_smul, G.add]
  rw [show h + -(t + h) = -t by ring]

private theorem rotating_shift (h a : ℝ) (v : H.E) :
    (fun t => rotating G z hz (shiftDrive D h) (shiftDrive_selfAdjoint D hD h) a t v) =
      fun t => G.U h (rotating G z hz D hD (a + h) (t + h) v) := by
  apply (interaction G (shiftDrive D h) z 0).solution_unique (t₀ := a)
  · exact fun t => rotating_deriv G z hz (shiftDrive D h) (shiftDrive_selfAdjoint D hD h) a t v
  · intro t
    rw [shift_interaction]
    exact ((unitaryOp (G.U h)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      ((rotating_deriv G z hz D hD (a + h) (t + h) v).comp_add_const t h)
  · simp only [rotating, LinearIsometryEquiv.trans_apply, propagator_initial, G.add]
    rw [show h + -(a + h) = -a by ring]

/-- Translating the physical control translates both dates of its evolution. -/
theorem evolution_shift (h a t : ℝ) (v : H.E) :
    evolution G z hz (shiftDrive D h) (shiftDrive_selfAdjoint D hD h) a t v =
      evolution G z hz D hD (a + h) (t + h) v := by
  simp only [evolution, LinearIsometryEquiv.trans_apply]
  rw [congrFun (rotating_shift G z hz D hD h a v) t, G.add]

private theorem shifted_continuous (a t : ℝ) (v : H.E) :
    Continuous (fun h => evolution G z hz (shiftDrive D h) (shiftDrive_selfAdjoint D hD h) a t v) := by
  have he (h : ℝ) :
      evolution G z hz (shiftDrive D h) (shiftDrive_selfAdjoint D hD h) a t v =
      evolution G z hz D hD 0 (t + h) (evolution G z hz D hD (a + h) 0 v) := by
    rw [evolution_shift, evolution_mul]
  simp_rw [he]
  exact continuousAction _ (fun w => (evolution_continuous G z hz D hD 0 w).comp
    (continuous_const.add continuous_id)) ((evolution_source_continuous G z hz D hD 0 v).comp
      (continuous_const.add continuous_id))

private theorem shift_zero (a t : ℝ) (v : H.E) :
    evolution G z hz (shiftDrive D 0) (shiftDrive_selfAdjoint D hD 0) a t v =
      evolution G z hz D hD a t v := by
  rw [evolution_shift, add_zero, add_zero]

end Shifts

section DriveDerivative

variable {H : Hilbert} (G : BoundedInteraction.Group H) (z : ℂ) (hz : z.re = 0)
  (D : Coefficient H) (hD : ∀ t, IsSelfAdjoint (D.op t))

private theorem driveSlope_bound {V V' : ℝ → Op H}
    (hV : ∀ s, HasDerivAt V (V' s) s) (hV' : Continuous V') (a t : ℝ) :
    ∃ M : ℝ, ∀ s ∈ uIcc a t, ∀ h : ℝ, |h| < 1 → h ≠ 0 →
      ‖h⁻¹ • (V (s + h) - V s)‖ ≤ M := by
  have hJ : IsCompact (Icc (min a t - 1) (max a t + 1)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hJ.exists_bound_of_continuousOn hV'.continuousOn
  refine ⟨M, fun s hs h hh hn => ?_⟩
  have hs' : min a t ≤ s ∧ s ≤ max a t := hs
  have hh' := abs_lt.mp hh
  have hsub : uIcc s (s + h) ⊆ Icc (min a t - 1) (max a t + 1) := by
    intro r hr
    have hr' : min s (s + h) ≤ r ∧ r ≤ max s (s + h) := hr
    exact ⟨(le_min (by linarith [hs'.1]) (by linarith [hs'.1, hh'.1])).trans hr'.1,
      hr'.2.trans (max_le (by linarith [hs'.2]) (by linarith [hs'.2, hh'.2]))⟩
  have hseg := (convex_uIcc s (s + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun q _ => (hV q).hasDerivWithinAt) (fun q hq => hM q (hsub hq))
    left_mem_uIcc right_mem_uIcc
  rw [norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul, div_le_iff₀ (abs_pos.mpr hn)]
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hseg

/-- The derivative when both dates move together is the transported derivative
of the bounded control, on the exact reached column. -/
theorem evolution_simultaneous_deriv {V' : ℝ → Op H} (hV : ∀ s, HasDerivAt D.op (V' s) s)
    (hV' : Continuous V') (a t : ℝ) (v : H.E) :
    HasDerivAt (fun h => evolution G z hz D hD (a + h) (t + h) v)
      (z • ∫ s in a..t, evolution G z hz D hD s t (V' s (evolution G z hz D hD a s v))) 0 := by
  let Y := evolution G z hz D hD
  let Z (h : ℝ) := evolution G z hz (shiftDrive D h) (shiftDrive_selfAdjoint D hD h)
  let slope (h s : ℝ) := h⁻¹ • (D.op (s + h) - D.op s)
  let f (h s : ℝ) := Y s t (slope h s (Z h a s v))
  let g (s : ℝ) := Y s t (V' s (Y a s v))
  have hf (h : ℝ) : Continuous (f h) := by
    have hZ := evolution_continuous G z hz (shiftDrive D h) (shiftDrive_selfAdjoint D hD h) a v
    change Continuous (fun s => Y s t (slope h s (Z h a s v)))
    apply continuousAction _ (evolution_source_continuous G z hz D hD t)
    change Continuous (fun s => h⁻¹ •
      ((shiftDrive D h).op s (Z h a s v) - D.op s (Z h a s v)))
    exact continuous_const.smul (((shiftDrive D h).continuous_apply hZ).sub (D.continuous_apply hZ))
  have hlim (s : ℝ) : Tendsto (fun h => f h s) (𝓝[≠] (0 : ℝ)) (𝓝 (g s)) := by
    have hOp : Tendsto (fun h => slope h s) (𝓝[≠] (0 : ℝ)) (𝓝 (V' s)) :=
      (hV s).tendsto_slope_zero
    have hZ : Tendsto (fun h => Z h a s v) (𝓝[≠] (0 : ℝ)) (𝓝 (Y a s v)) := by
      have hc := (shifted_continuous G z hz D hD a s v).tendsto 0
      simpa only [shift_zero G z hz D hD a s v, Y, Z] using
        hc.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    have hEval : Continuous (fun p : Op H × H.E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    change Tendsto (fun h => Y s t (slope h s (Z h a s v))) _ _
    exact ((Y s t).continuous.tendsto _).comp
      ((hEval.tendsto (V' s, Y a s v)).comp (hOp.prodMk_nhds hZ))
  obtain ⟨M, hM⟩ := driveSlope_bound hV hV' a t
  have hInt : Tendsto (fun h => ∫ s in a..t, f h s) (𝓝[≠] (0 : ℝ)) (𝓝 (∫ s in a..t, g s)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (fun _ => M * ‖v‖)
    · exact Eventually.of_forall fun h => (hf h).aestronglyMeasurable
    · have hnear : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), |h| < 1 :=
        nhdsWithin_le_nhds ((continuous_abs.continuousAt.tendsto.eventually_lt_const
          (show |(0 : ℝ)| < 1 by norm_num)))
      filter_upwards [hnear, self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0)] with h hh hn
      exact ae_of_all _ fun s hs => by
        change ‖Y s t (slope h s (Z h a s v))‖ ≤ M * ‖v‖
        rw [LinearIsometryEquiv.norm_map]
        exact ((slope h s).le_of_opNorm_le (hM s (uIoc_subset_uIcc hs) h hh hn) _).trans_eq
          (by rw [LinearIsometryEquiv.norm_map])
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun s _ => hlim s
  have hq (h : ℝ) : h⁻¹ • (Z h a t v - Y a t v) = z • ∫ s in a..t, f h s := by
    rw [evolution_difference G z hz D hD (shiftDrive D h) (shiftDrive_selfAdjoint D hD h),
      smul_comm h⁻¹ z, ← intervalIntegral.integral_smul]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    change h⁻¹ • Y s t ((D.op (s + h) - D.op s) (Z h a s v)) = f h s
    simp only [f, slope, ← Complex.coe_smul, map_smul, smul_apply]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, add_zero]
  change Tendsto (fun h => h⁻¹ •
    (Y (a + h) (t + h) v - Y a t v)) _ (𝓝 (z • ∫ s in a..t, g s))
  exact (hInt.const_smul z).congr fun h => by rw [← hq, evolution_shift]

end DriveDerivative

section GraphTransport

variable {H : Hilbert} (G : BoundedInteraction.Group H) (z : ℂ) (hz : z.re = 0)
  (D : Coefficient H) (hD : ∀ t, IsSelfAdjoint (D.op t))

private theorem moving_unitary_deriv_zero {U : ℝ → Unitary H H} {f : ℝ → H.E} {p q : H.E}
    (hc : ∀ v, ContinuousAt (fun h => U h v) 0)
    (hf : HasDerivAt f p 0) (hU : HasDerivAt (fun h => U h (f 0)) q 0) :
    HasDerivAt (fun h => U h (f h)) (q + U 0 p) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf hU ⊢
  simp only [zero_add] at hf hU ⊢
  have hm := QG.Boson.unitary_tendsto_apply (fun v =>
    (hc v).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)) hf
  refine (hU.add hm).congr fun h => ?_
  rw [map_real_smul (U h) (U h).continuous, map_sub, ← smul_add]
  congr 1
  abel

private theorem diagonal_correction_deriv (a : ℝ) (v : H.E) :
    HasDerivAt (fun h => evolution G z hz D hD a (a + h) v - G.U h v)
      (z • D.op a v) 0 := by
  let f (h : ℝ) := rotating G z hz D hD a (a + h) v - G.U (-a) v
  have hf₀ : f 0 = 0 := by
    simp only [f, add_zero, rotating, LinearIsometryEquiv.trans_apply, propagator_initial, sub_self]
  have hr : HasDerivAt f ((interaction G D z 0).op a (G.U (-a) v)) 0 := by
    have h := ((rotating_deriv G z hz D hD a (a + 0) v).comp_const_add a 0)
    simpa only [f, add_zero, rotating, LinearIsometryEquiv.trans_apply, propagator_initial] using
      h.sub_const (G.U (-a) v)
  have hc (w : H.E) : ContinuousAt (fun h => G.U (a + h) w) 0 :=
    ((G.continuous w).comp (continuous_const.add continuous_id)).continuousAt
  have hconst : HasDerivAt (fun h => G.U (a + h) (f 0)) 0 0 := by
    simp only [hf₀, map_zero]
    exact hasDerivAt_const 0 0
  have hm := moving_unitary_deriv_zero hc hr hconst
  have hp (h : ℝ) : G.U (a + h) (f h) = evolution G z hz D hD a (a + h) v - G.U h v := by
    simp only [f, evolution, LinearIsometryEquiv.trans_apply, map_sub, G.add,
      show a + h + -a = h by ring]
  have hd : 0 + G.U (a + 0) ((interaction G D z 0).op a (G.U (-a) v)) =
      z • D.op a v := by
    simp only [zero_add, add_zero, interaction_apply, zero_sub, sub_zero, map_smul, G.add,
      add_neg_cancel, G.zero]
  simpa only [hp, hd] using hm

/-- Strong propagation on the maximal energy graph, with the exact
explicit time derivative of the bounded drive as the source. -/
theorem evolution_graph_transport (S : Spectrum H)
    (hStone : ∀ v w, HasDerivAt (fun h => G.U h v) (z • w) 0 ↔ Graph S.operator v w)
    {V' : ℝ → Op H} (hV : ∀ s, HasDerivAt D.op (V' s) s) (hV' : Continuous V')
    (a t e : ℝ) {v w : H.E} (hw : Graph S.operator v w) :
    let Y := evolution G z hz D hD
    let y := Y a t v
    ∃ w', Graph S.operator y w' ∧
      w' + D.op t y - e • y =
        Y a t (w + D.op a v - e • v) + ∫ s in a..t, Y s t (V' s (Y a s v)) := by
  let Y := evolution G z hz D hD
  let I := ∫ s in a..t, Y s t (V' s (Y a s v))
  let y := Y a t v
  let q := Y a t (w + D.op a v) + I
  have hstart : HasDerivAt (fun h => Y a (a + h) v) (z • (w + D.op a v)) 0 := by
    have hd := (hStone v w).mpr hw |>.add (diagonal_correction_deriv G z hz D hD a v)
    change HasDerivAt (fun h => G.U h v + (Y a (a + h) v - G.U h v))
      (z • w + z • D.op a v) 0 at hd
    have he (h : ℝ) : G.U h v + (Y a (a + h) v - G.U h v) = Y a (a + h) v := by abel
    simpa only [he, ← smul_add] using hd
  let U (h : ℝ) := Y (a + h) (t + h)
  let f (h : ℝ) := Y a (a + h) v
  have hf₀ : f 0 = v := by simp only [f, add_zero, Y, evolution_initial]
  have hc (u : H.E) : ContinuousAt (fun h => U h u) 0 := by
    change ContinuousAt (fun h => evolution G z hz D hD (a + h) (t + h) u) 0
    simp_rw [← evolution_shift G z hz D hD]
    exact (shifted_continuous G z hz D hD a t u).continuousAt
  have hU : HasDerivAt (fun h => U h (f 0)) (z • I) 0 := by
    simpa only [hf₀, U, Y, I] using evolution_simultaneous_deriv G z hz D hD hV hV' a t v
  have hd := moving_unitary_deriv_zero hc hstart hU
  have hcol (h : ℝ) : U h (f h) = Y t (t + h) y := by
    simp only [U, f, y, Y, evolution_mul]
  have hspeed : z • I + U 0 (z • (w + D.op a v)) = z • q := by
    simp only [U, q, add_zero, map_smul, ← smul_add, add_comm I]
  have hEnd : HasDerivAt (fun h => Y t (t + h) y) (z • q) 0 := by
    change HasDerivAt (fun h => U h (f h)) (z • I + U 0 (z • (w + D.op a v))) 0 at hd
    rwa [show (fun h => U h (f h)) = (fun h => Y t (t + h) y) from funext hcol, hspeed] at hd
  have hFree := hEnd.sub (diagonal_correction_deriv G z hz D hD t y)
  change HasDerivAt (fun h => Y t (t + h) y - (Y t (t + h) y - G.U h y))
    (z • q - z • D.op t y) 0 at hFree
  have he (h : ℝ) : Y t (t + h) y - (Y t (t + h) y - G.U h y) = G.U h y := by abel
  have hg : Graph S.operator y (q - D.op t y) :=
    (hStone y _).mp (by simpa only [he, ← smul_sub] using hFree)
  refine ⟨q - D.op t y, hg, ?_⟩
  change q - D.op t y + D.op t y - e • y = Y a t (w + D.op a v - e • v) + I
  rw [sub_add_cancel, map_sub, map_real_smul (Y a t) (Y a t).continuous]
  unfold q y
  abel

end GraphTransport

section Receipt

open QG.ScalarModel.BH QG.ScalarModel.BH.Body

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₀ a₁ : ℝ} {l : Catch s R T a₀ a₁} {H : Null.Harmonics}
  (W : Swap x H l)

/-- The free group of the complete charged receipt apparatus. -/
def receiptGroup : BoundedInteraction.Group W.kit.H where
  U := W.kit.free
  add := QG.Scalar.Integration.apparatus_free_add W.kit
  continuous := ReceiptBoundedEvolution.free_continuous W

/-- The physical Schrödinger rate in the receipt's time standard. -/
def receiptRate (c : Constants) : ℂ := -Complex.I / c.hbar

theorem receiptRate_re (c : Constants) : (receiptRate c).re = 0 := by
  simp [receiptRate, Complex.div_re]

/-- The actual total spectral resolution is Stone's generator after rescaling
the receipt's time by the signed quantum constant. -/
theorem receipt_free_stone :
    Stone (ReceiptFreeCharge.ofSwap W).total (fun t => (receiptGroup W).U (-c.hbar * t)) := by
  apply stoneOfGroup
  intro t v
  have ht : forward c.hbar (-c.hbar * t) = wave t := by
    rw [waveForward c.quantum]
    congr 1
    ring
  change W.kit.free (-c.hbar * t) v = (ReceiptFreeCharge.ofSwap W).total.bounded (wave t) v
  rw [← ht]
  exact (DFunLike.congr_fun ((ReceiptFreeCharge.ofSwap W).free _) v).symm

/-- The free derivative at zero detects exactly the maximal total-charge
graph in the physical time standard. -/
theorem receipt_free_graph_iff (v w : W.kit.H.E) :
    HasDerivAt (fun t => (receiptGroup W).U t v) (receiptRate c • w) 0 ↔
      Graph (ReceiptFreeCharge.ofSwap W).total.operator v w := by
  let G := receiptGroup W
  have h := (receipt_free_stone W).2 v w
  have hlin (r : ℝ) : HasDerivAt (fun q : ℝ => r * q) r 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul r
  constructor
  · intro hd
    apply h.mp
    have hscale : (-c.hbar) • (receiptRate c • w) = Complex.I • w := by
      rw [← Complex.coe_smul, smul_smul]
      congr 1
      simp only [Complex.ofReal_neg, receiptRate]
      field_simp [Complex.ofReal_ne_zero.mpr c.quantum.ne']
    simpa only [Function.comp_def, hscale] using hd.scomp_of_eq 0 (hlin (-c.hbar)) (mul_zero _).symm
  · intro hg
    have hd := (h.mpr hg).scomp_of_eq 0 (hlin (-1 / c.hbar)) (mul_zero _).symm
    have htime (t : ℝ) : -c.hbar * ((-1 / c.hbar) * t) = t := by
      field_simp [c.quantum.ne']
    have hscale : (-1 / c.hbar : ℝ) • (Complex.I • w) = receiptRate c • w := by
      rw [← Complex.coe_smul, smul_smul]
      congr 1
      simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, receiptRate]
      ring
    change HasDerivAt (fun t => G.U (-c.hbar * ((-1 / c.hbar) * t)) v) _ 0 at hd
    simpa only [htime, hscale, G] using hd

/-- The physical ordered receipt evolution from any preparation date. -/
def receiptEvolution (D : Coefficient W.kit.H) (hD : ∀ t, IsSelfAdjoint (D.op t))
    (a t : ℝ) : Unitary W.kit.H W.kit.H :=
  evolution (receiptGroup W) (receiptRate c) (receiptRate_re c) D hD a t

/-- The same two-date evolution satisfies the canonical receipt contract
on every closed subinterval, with the exact field and equipment free motion. -/
theorem receipt_evolved (D : Coefficient W.kit.H) (hD : ∀ t, IsSelfAdjoint (D.op t))
    {a b : ℝ} (hab : a ≤ b) : Evolved W.kit D.op a b (receiptEvolution W D hD a) := by
  let G := receiptGroup W
  let z := receiptRate c
  let hz := receiptRate_re c
  let Q := rotating G z hz D hD a
  let Y := receiptEvolution W D hD a
  refine ⟨hab, fun t _ => hD t, fun t _ v => ?_⟩
  let f (s : ℝ) := W.kit.free (a - s) (D.op s (Y s v))
  change IntervalIntegrable f volume a t ∧
    W.kit.free (a - t) (Y t v) = v + z • ∫ s in a..t, f s
  have hf : Continuous f :=
    G.continuous_joint.comp ((continuous_const.sub continuous_id).prodMk
      (D.continuous_apply (evolution_continuous G z hz D hD a v)))
  have hpic (r : ℝ) : W.kit.free (a - r) (Y r v) = G.U a (Q r v) := by
    change G.U (a - r) (G.U r (Q r v)) = _
    rw [G.add, sub_add_cancel]
  have hd (r : ℝ) : HasDerivAt (fun s => G.U a (Q s v)) (z • f r) r := by
    have h := ((unitaryOp (G.U a)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r
      (rotating_deriv G z hz D hD a r v)
    change HasDerivAt (fun s => G.U a (Q s v)) (G.U a ((interaction G D z 0).op r (Q r v))) r at h
    change HasDerivAt (fun s => G.U a (Q s v))
      (z • G.U (a - r) (D.op r (G.U r (Q r v)))) r
    simpa only [interaction_apply, zero_sub, sub_zero, map_smul, G.add, ← sub_eq_add_neg] using h
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((hf.intervalIntegrable a t).smul z)
  rw [intervalIntegral.integral_smul, ← hpic t, ← hpic a, sub_self,
    QG.Scalar.Integration.apparatus_free_zero, show Y a v = v from evolution_initial G z hz D hD a v] at hi
  refine ⟨hf.intervalIntegrable a t, ?_⟩
  calc
    W.kit.free (a - t) (Y t v) = v + (W.kit.free (a - t) (Y t v) - v) := by abel
    _ = _ := by rw [← hi]

/-- Exact centered transport on the charged receipt graph. The source
is the explicit derivative of the norm-C¹ drive on the actual orbit. -/
theorem receipt_graph_transport (D : Coefficient W.kit.H) (hD : ∀ t, IsSelfAdjoint (D.op t))
    (hV : ContDiff ℝ 1 D.op) (a t e : ℝ) {v w : W.kit.H.E}
    (hw : Graph (ReceiptFreeCharge.ofSwap W).total.operator v w) :
    let Y := receiptEvolution W D hD
    let y := Y a t v
    ∃ w', Graph (ReceiptFreeCharge.ofSwap W).total.operator y w' ∧
      w' + D.op t y - e • y =
        Y a t (w + D.op a v - e • v) + ∫ s in a..t, Y s t (deriv D.op s (Y a s v)) :=
  evolution_graph_transport (receiptGroup W) (receiptRate c) (receiptRate_re c) D hD
    (ReceiptFreeCharge.ofSwap W).total (receipt_free_graph_iff W)
    (fun s => ((hV.differentiable_one s).hasDerivAt)) hV.continuous_deriv_one a t e hw

end Receipt

end QG.Scalar.Binding.ReceiptEvolutionGraph
