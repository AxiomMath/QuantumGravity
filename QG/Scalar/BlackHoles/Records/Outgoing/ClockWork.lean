import QG.Canonical.BlackHoles.PoweredRequest
import QG.Scalar.BlackHoles.Records.Memory.Flagged

/-! Exact clock work for the actual autonomous evolution on its total operator graph. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Spectral (symmetricPair)
open QG.Canonical.BH.Driven (poweredAtTimeGraph poweredGraph poweredStart poweredWork
  poweredWorkBalance poweredBaseControl)

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- The engine pairs with an individual dial mode span a dense subspace. -/
theorem clock_mode_total (Y : Engine E) :
    Total (fun p : E.kit.H.E × Fin (dimension R Y.dial.T) => Y.parts.pair p.1 (ket p.2)) := by
  let S := Submodule.span ℂ (Set.range
    (fun p : E.kit.H.E × Fin (dimension R Y.dial.T) => Y.parts.pair p.1 (ket p.2)))
  apply (totalSpan _).mpr
  change Dense (S : Set Y.H.E)
  apply Y.parts.full.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨u, v, rfl⟩
  let L := pairWith (swapLegs Y.parts) u
  change L v ∈ S
  have hv := congrArg L
    ((EuclideanSpace.basisFun (Fin (dimension R Y.dial.T)) ℂ).sum_repr' v)
  rw [← hv, map_sum]
  simp only [map_smul]
  exact Submodule.sum_mem S fun i _ =>
    Submodule.smul_mem S _ (Submodule.subset_span ⟨(u, i), rfl⟩)

/-- The dial tick on the actual engine carrier. -/
def clockTick (Y : Engine E) : Op Y.H := Y.parts.right.pull (tick Y.dial)

/-- The order of the commutator matches the forward phase `exp (-I * t * e)`. -/
def clockCommutator (Y : Engine E) : Op Y.H :=
  Y.control * clockTick Y - clockTick Y * Y.control

theorem spectral_forward_hasDerivAt_zero_iff {H : Hilbert} (A : Spectrum H) (v w : H.E) :
    HasDerivAt (fun t : ℝ => A.bounded (forward 1 t) v) (-Complex.I • w) 0 ↔
      Graph A.operator v w := by
  have hinv (t : ℝ) (z : H.E) : A.bounded (wave (-t)) (A.bounded (wave t) z) = z := by
    rw [boundedMul _ (waveBB _) (waveBB _), ← waveAdd, neg_add_cancel, waveZero, boundedOne]
  let U (t : ℝ) : Unitary H H := {
    toLinearEquiv := {
      toLinearMap := (A.bounded (wave t)).toLinearMap
      invFun := A.bounded (wave (-t))
      left_inv := hinv t
      right_inv := fun z => by
        change A.bounded (wave t) (A.bounded (wave (-t)) z) = z
        simpa only [neg_neg] using hinv (-t) z }
    norm_map' := fun z => by
      change ‖A.bounded (wave t) z‖ = ‖z‖
      have hp := boundedPair A (waveBB t) (waveBB t) z z
      rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero, boundedOne] at hp
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (A.bounded (wave t) z), hp,
        ← norm_eq_sqrt_re_inner (𝕜 := ℂ) z] }
  have hu (t : ℝ) (z : H.E) : U t z = A.bounded (wave t) z := rfl
  have hstone := (stoneOfGroup A hu).2 v w
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
  constructor
  · intro h
    apply hstone.mp
    have hd := h.scomp_of_eq 0 hneg (neg_zero.symm)
    simpa only [Function.comp_def, id_eq, neg_smul, one_smul, neg_neg, hu, forwardWave,
      div_one] using hd
  · intro h
    have hd := (hstone.mpr h).scomp_of_eq 0 hneg (neg_zero.symm)
    simpa only [Function.comp_def, id_eq, neg_smul, one_smul, neg_neg, hu, forwardWave,
      div_one] using hd

/-- The forward spectral wait differentiates on the maximal generator graph. -/
theorem spectral_forward_hasDerivAt {H : Hilbert} (S : Spectrum H) {v w : H.E}
    (h : Graph S.operator v w) (t : ℝ) :
    HasDerivAt (fun s : ℝ => S.bounded (forward 1 s) v)
      (-Complex.I • S.bounded (forward 1 t) w) t := by
  have hgraph := Spectral.boundedPreserves freqMeas (forwardBB 1 t) h
  have hd := (spectral_forward_hasDerivAt_zero_iff S _ _).mpr hgraph
  have hadd (s : ℝ) :
      S.bounded (forward 1 s) (S.bounded (forward 1 t) v) =
        S.bounded (forward 1 (t + s)) v := by
    rw [boundedMul _ (forwardBB _ _) (forwardBB _ _)]
    simp only [forwardWave, neg_add, div_one, waveAdd, mul_comm]
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  simpa only [zero_add, hadd, add_zero] using hd

/-- Forward evolution differentiates with generator `-I` times the evolved graph value. -/
theorem autonomous_evolution_hasDerivAt (Y : Engine E) {v w : Y.H.E}
    (h : Graph Y.total.operator v w) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Y.evolution s v) (-Complex.I • Y.evolution t w) t := by
  simp_rw [Y.wait]
  exact spectral_forward_hasDerivAt Y.total h t

theorem autonomous_atTime_hasDerivAt (Y : Engine E) (v : x.H.E) {w : Y.H.E}
    (h : Graph Y.total.operator (Y.atTime 0 v) w) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Y.atTime s v) (-Complex.I • Y.evolution t w) t := by
  rw [poweredStart] at h
  exact autonomous_evolution_hasDerivAt Y h t

theorem clockTick_symmetric (Y : Engine E) (v w : Y.H.E) :
    ⟪clockTick Y v, w⟫_ℂ = ⟪v, clockTick Y w⟫_ℂ := by
  unfold clockTick tick
  simp only [map_sum, sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : IsStarProjection ((swapLegs Y.parts).left.pull (diag j)) :=
    split_left_projection (swapLegs Y.parts)
      (InnerProductSpace.isStarProjection_rankOne_self ((EuclideanSpace.basisFun _ ℂ).norm_eq_one j))
  change IsStarProjection (Y.parts.right.pull (diag j)) at hp
  rw [← Complex.coe_smul, map_smul]
  simp only [smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [← ContinuousLinearMap.adjoint_inner_right, hp.isSelfAdjoint.adjoint_eq]

private theorem clockTick_on_mode (Y : Engine E) (u : E.kit.H.E)
    (j : Fin (dimension R Y.dial.T)) :
    clockTick Y (Y.parts.pair u (ket j)) =
      (modePrice Y.dial.T j.val : ℂ) • Y.parts.pair u (ket j) := by
  have hdiag (l : Fin (dimension R Y.dial.T)) : diag l (ket j) = if l = j then ket l else 0 := by
    rw [diag, mu_ket l l j]
    split <;> simp_all
  have ht : tick Y.dial (ket j) = modePrice Y.dial.T j.val • ket j := by
    simp only [tick, sum_apply, smul_apply, hdiag, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [clockTick, Y.parts.second, ht, ← Complex.coe_smul]
  exact map_smul (pairWith (swapLegs Y.parts) u) _ _

/-- The matrix entry of the clock commutator is the installed compression
weighted by the ket price minus the bra price. -/
theorem autonomous_clock_commutator_entry (Y : Engine E)
    (i j : Fin (dimension R Y.dial.T)) (u v : E.kit.H.E) :
    ⟪Y.parts.pair u (ket i), clockCommutator Y (Y.parts.pair v (ket j))⟫_ℂ =
      ((modePrice Y.dial.T j.val - modePrice Y.dial.T i.val : ℝ) : ℂ) *
        ⟪u, cutoff Y.schedule Y.dial.T i.val j.val v⟫_ℂ := by
  change ⟪Y.parts.pair u (ket i),
    Y.control (clockTick Y (Y.parts.pair v (ket j))) -
      clockTick Y (Y.control (Y.parts.pair v (ket j)))⟫_ℂ = _
  rw [inner_sub_right, ← clockTick_symmetric, clockTick_on_mode, clockTick_on_mode, map_smul,
    inner_smul_right, inner_smul_left, Complex.conj_ofReal, Y.compressed, ← sub_mul,
    Complex.ofReal_sub]

/-- The bounded tick commutes with every bare free evolution by `Engine.sum`. -/
theorem autonomous_tick_commutes_forward (Y : Engine E) (t : ℝ) (v : Y.H.E) :
    Y.base.bounded (forward 1 t) (clockTick Y v) =
      clockTick Y (Y.base.bounded (forward 1 t) v) := by
  have h : (Y.base.bounded (forward 1 t)).comp (clockTick Y) =
      (clockTick Y).comp (Y.base.bounded (forward 1 t)) := by
    apply onTotal (pairTotal Y.parts)
    rintro ⟨u, a⟩
    simp only [ContinuousLinearMap.comp_apply, clockTick, Y.sum, Y.parts.second]
  exact DFunLike.congr_fun h v

/-- Differentiating the free commutation identity gives commutation on the maximal bare graph. -/
theorem autonomous_tick_preserves_base_graph (Y : Engine E) {v w : Y.H.E}
    (h : Graph Y.base.operator v w) :
    Graph Y.base.operator (clockTick Y v) (clockTick Y w) := by
  apply (spectral_forward_hasDerivAt_zero_iff Y.base _ _).mp
  have hd := (spectral_forward_hasDerivAt_zero_iff Y.base _ _).mpr h
  have hc := ((clockTick Y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun t : ℝ => clockTick Y (Y.base.bounded (forward 1 t) v))
    (clockTick Y (-Complex.I • w)) 0 at hc
  simpa only [map_smul, ← autonomous_tick_commutes_forward] using hc

private theorem control_symmetric_on_total_graph (Y : Engine E) {v w y z : Y.H.E}
    (h : Graph Y.total.operator v y) (k : Graph Y.total.operator w z) :
    ⟪Y.control v, w⟫_ℂ = ⟪v, Y.control w⟫_ℂ := by
  have ht := symmetricPair (realSymmetric Y.total measurable_id) h k
  have hb := symmetricPair (realSymmetric Y.base measurable_id) ((Y.aut v y).mp h) ((Y.aut w z).mp k)
  change ⟪y - clockTick Y v - Y.control v, w⟫_ℂ =
    ⟪v, z - clockTick Y w - Y.control w⟫_ℂ at hb
  simp only [inner_sub_left, inner_sub_right] at hb
  linear_combination ht - hb - clockTick_symmetric Y v w

private theorem clock_graph_commutator (Y : Engine E) {v w : Y.H.E}
    (h : Graph Y.total.operator v w) :
    ⟪w, clockTick Y v⟫_ℂ - ⟪v, clockTick Y w⟫_ℂ = ev v (clockCommutator Y) := by
  let P := clockTick Y
  let b := w - P v - Y.control v
  have hb : Graph Y.base.operator v b := (Y.aut v w).mp h
  have hp := autonomous_tick_preserves_base_graph Y hb
  have ht : Graph Y.total.operator (P v) (P b + P (P v) + Y.control (P v)) := by
    apply (Y.aut _ _).mpr
    change Graph Y.base.operator (P v) (P b + P (P v) + Y.control (P v) - P (P v) - Y.control (P v))
    rwa [add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
  have hcontrol := control_symmetric_on_total_graph Y h ht
  have hs := symmetricPair (realSymmetric Y.base measurable_id) hb hp
  change ⟪w - P v - Y.control v, P v⟫_ℂ = ⟪v, P (w - P v - Y.control v)⟫_ℂ at hs
  simp only [map_sub, inner_sub_left, inner_sub_right] at hs
  change ⟪w, P v⟫_ℂ - ⟪v, P w⟫_ℂ = ⟪v, Y.control (P v) - P (Y.control v)⟫_ℂ
  rw [inner_sub_right]
  linear_combination hs + hcontrol + clockTick_symmetric Y v (P v)

/-- The actual clock reading has the real expectation of `I [control, tick]` as derivative. -/
theorem autonomous_clock_hasDerivAt (Y : Engine E) (v : x.H.E) {w : Y.H.E}
    (h : Graph Y.total.operator (Y.atTime 0 v) w) (t : ℝ) :
    HasDerivAt (Y.energyRead v)
      (Complex.I * ev (Y.atTime t v) (clockCommutator Y)).re t := by
  let ψ (s : ℝ) := Y.atTime s v
  let P := clockTick Y
  let z := Y.evolution t w
  have hd : HasDerivAt ψ (-Complex.I • z) t := autonomous_atTime_hasDerivAt Y v h t
  have hp := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  change HasDerivAt (fun s : ℝ => P (ψ s)) (P (-Complex.I • z)) t at hp
  have hi := hd.inner ℂ hp
  have hread := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hi
  have he : ⟪ψ t, P (-Complex.I • z)⟫_ℂ + ⟪-Complex.I • z, P (ψ t)⟫_ℂ =
      Complex.I * ev (ψ t) (clockCommutator Y) := by
    simp only [map_smul, inner_smul_right, inner_smul_left, map_neg, Complex.conj_I, neg_neg]
    rw [← clock_graph_commutator Y (poweredAtTimeGraph Y v t h)]
    change _ = Complex.I * (⟪z, P (ψ t)⟫_ℂ - ⟪ψ t, P z⟫_ℂ)
    ring
  rw [he] at hread
  exact hread

/-- The commutator expectation is continuous and hence integrable on every finite interval. -/
theorem autonomous_clock_deriv_continuous (Y : Engine E) (v : x.H.E) {w : Y.H.E}
    (h : Graph Y.total.operator (Y.atTime 0 v) w) :
    Continuous (deriv (Y.energyRead v)) := by
  have hψ : Continuous (fun t : ℝ => Y.atTime t v) :=
    continuous_iff_continuousAt.mpr fun t => (autonomous_atTime_hasDerivAt Y v h t).continuousAt
  have he : deriv (Y.energyRead v) =
      fun t => (Complex.I * ev (Y.atTime t v) (clockCommutator Y)).re :=
    funext fun t => (autonomous_clock_hasDerivAt Y v h t).deriv
  rw [he]
  unfold ev
  fun_prop

/-- The derivative is bounded by the commutator norm times the conserved squared vector norm. -/
theorem autonomous_clock_deriv_bound (Y : Engine E) (v : x.H.E) {w : Y.H.E}
    (h : Graph Y.total.operator (Y.atTime 0 v) w) (t : ℝ) :
    |deriv (Y.energyRead v) t| ≤ ‖clockCommutator Y‖ * ‖v‖ ^ 2 := by
  rw [(autonomous_clock_hasDerivAt Y v h t).deriv]
  let ψ := Y.atTime t v
  let C := clockCommutator Y
  have hn : ‖ψ‖ = ‖v‖ := (Y.atTime t).norm_map v
  calc
    |(Complex.I * ev ψ C).re| ≤ ‖Complex.I * ev ψ C‖ := Complex.abs_re_le_norm _
    _ = ‖ev ψ C‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ‖ψ‖ * ‖C ψ‖ := norm_inner_le_norm ψ (C ψ)
    _ ≤ ‖ψ‖ * (‖C‖ * ‖ψ‖) :=
      mul_le_mul_of_nonneg_left (C.le_opNorm ψ) (norm_nonneg _)
    _ = _ := by rw [hn]; ring

/-- The signed dial loss balances the whole bare and control gains at each endpoint. -/
theorem autonomous_clock_endpoint_balance (Y : Engine E) (v : x.H.E) {w : Y.H.E}
    (h : Graph Y.total.operator (Y.atTime 0 v) w) (t : ℝ) :
    poweredWork Y v t =
      (rawMean Y.base (Y.atTime t v) - rawMean Y.base (Y.atTime 0 v)) +
      ((ev (Y.atTime t v) Y.control).re - (ev (Y.atTime 0 v) Y.control).re) := by
  rw [poweredWorkBalance Y v t h, poweredBaseControl, poweredBaseControl]
  ring

/-- Integrating the commutator gives the signed change of the clock reading. -/
theorem autonomous_clock_integral (Y : Engine E) (v : x.H.E) {w : Y.H.E}
    (h : Graph Y.total.operator (Y.atTime 0 v) w) (s t : ℝ) :
    (∫ q in s..t, (Complex.I * ev (Y.atTime q v) (clockCommutator Y)).re) =
      Y.energyRead v t - Y.energyRead v s := by
  simp_rw [← (autonomous_clock_hasDerivAt Y v h _).deriv]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun q _ => (autonomous_clock_hasDerivAt Y v h q).differentiableAt)
    ((autonomous_clock_deriv_continuous Y v h).intervalIntegrable s t)

end QG.Scalar.Records
