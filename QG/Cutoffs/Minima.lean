import QG.Cutoffs.Raw

/-! Strong raw resolvent convergence and the common trial inequality suffice. Recover the
limiting ground as a graph pair. Its overlap with every late finite ground controls the
bottom error. The residual estimate then recovers the line before choosing its phase. -/

noncomputable section
open Filter NormedSpace
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Cutoffs
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} {g s : ℕ}

/-- The residual of a raw eigenvalue test controls its error times the
overlap. This does not use any spectral discreteness above the bottom. -/
theorem bottomResidual (A : ScalarModel.Oscillator H hbar g s) {x y : H.E}
    (h : Graph A.raw x y) (b : ℝ) :
    ‖A.bottom - b‖ * ‖⟪A.dyn.S.vacuum,x⟫_ℂ‖ ≤ ‖y - b • x‖ := by
  have ht : A.raw.IsFormalAdjoint A.raw := by
    have hs := LinearPMap.adjoint_isFormalAdjoint A.selfAdjoint.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp A.selfAdjoint] at hs
  have he := ht ⟨_, A.attained.choose⟩ ⟨_, h.choose⟩
  change ⟪A.raw ⟨_, _⟩,x⟫_ℂ = ⟪A.dyn.S.vacuum,A.raw ⟨_, _⟩⟫_ℂ at he
  rw [A.attained.choose_spec, h.choose_spec, ← Complex.coe_smul, inner_smul_left,
    Complex.conj_ofReal] at he
  have hi := norm_inner_le_norm (𝕜 := ℂ) A.dyn.S.vacuum (y - b • x)
  rw [inner_sub_right, ← he, ← Complex.coe_smul, inner_smul_right,
    ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, vacuumNorm, one_mul] at hi
  exact hi

private theorem crossOverlap (u x y z : H.E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hux : ‖u - x‖ ≤ 1 / 2) (huy : ‖u - y‖ ≤ 1 / 2) (hz : dist z y < 1 / 4) :
    1 / 4 ≤ ‖⟪x,z⟫_ℂ‖ := by
  have hxy : ‖x - y‖ ≤ 1 := by
    rw [← dist_eq_norm]
    apply (dist_triangle _ u _).trans
    rw [dist_comm x, dist_eq_norm, dist_eq_norm]
    linarith
  have hp := pow_le_pow_left₀ (norm_nonneg _) hxy 2
  rw [norm_sub_sq (𝕜 := ℂ), hx, hy, RCLike.re_to_complex] at hp
  have he := norm_sub_norm_le ⟪x,y⟫_ℂ ⟪x,z⟫_ℂ
  rw [← inner_sub_right] at he
  have hh := he.trans (norm_inner_le_norm _ _)
  rw [hx, one_mul, ← dist_eq_norm, dist_comm] at hh
  linarith [Complex.re_le_norm ⟪x,y⟫_ℂ]

variable {ι : Type} {l : Filter ι} {A : ι → ScalarModel.Oscillator H hbar g s}
  {B : ScalarModel.Oscillator H hbar g s} {u : H.E} {κ Δ : ℝ}

theorem bottomLimit
    (hr : ∀ v, Tendsto (fun i => resolvent (A i) v) l (𝓝 (resolvent B v)))
    (ht : ∀ᶠ i in l, Trial (A i) u κ Δ ∧ Oriented (A i).dyn u)
    (hB : Trial B u κ Δ) (ho : Oriented B.dyn u) :
    Tendsto (fun i => (A i).bottom) l (𝓝 B.bottom) := by
  obtain ⟨x,y,hxy,hx,hy⟩ := rawRecovery hr B.attained
  have he : Tendsto (fun i => 4 * ‖y i - B.bottom • x i‖) l (𝓝 0) := by
    simpa using (hy.sub (hx.const_smul B.bottom)).norm.const_mul 4
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [ht, Metric.tendsto_nhds.mp hx (1 / 4) (by norm_num)] with i hi hi'
  have hc := crossOverlap _ _ _ _ (vacuumNorm _) (vacuumNorm _)
    (hi.1.nearReference hi.2) (hB.nearReference ho) hi'
  linarith [mul_le_mul_of_nonneg_left hc (norm_nonneg ((A i).bottom - B.bottom)),
    bottomResidual (A i) (hxy i) B.bottom]

/-- On any converging sequence of shifted graph pairs with output tending to
zero, subtracting a multiple of the minimizing vector leaves a vanishing
remainder. The multiple need not have a phase chosen in advance. -/
theorem recoverLine (hΔ : 0 < Δ) (ht : ∀ᶠ i in l, Trial (A i) u κ Δ)
    {x y : ι → H.E} {v : H.E}
    (hg : ∀ᶠ i in l, Graph (A i).dyn.energy.operator (x i) (y i))
    (hx : Tendsto x l (𝓝 v)) (hy : Tendsto y l (𝓝 0)) :
    ∃ z : ι → H.E, (∀ i, Graph (A i).dyn.energy.operator (z i) 0) ∧
      Tendsto z l (𝓝 v) := by
  let c i := ⟪u,x i⟫_ℂ / ⟪u,(A i).dyn.S.vacuum⟫_ℂ
  let z i := c i • (A i).dyn.S.vacuum
  have hgap : 0 < 7 * Δ / 8 := by positivity
  have he : Tendsto (fun i => (⟪x i,y i⟫_ℂ).re / (7 * Δ / 8)) l (𝓝 0) := by
    simpa [Function.comp_def] using ((Complex.continuous_re.tendsto _).comp
      (hx.inner (𝕜 := ℂ) hy)).div_const (7 * Δ / 8)
  have hz : Tendsto (fun i => ‖x i - z i‖ ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ he
    filter_upwards [ht, hg] with i hi hi'
    rw [le_div_iff₀ hgap, mul_comm]
    exact hi.residual hi'
  refine ⟨z, fun i => ?_, hx.congr_dist ?_⟩
  · apply Recognition.graphMem.mpr
    have hk := (A i).dyn.energy.operator.graph.smul_mem (c i)
      (Recognition.graphMem.mp (A i).dyn.zero)
    simpa only [Prod.smul_mk, smul_zero] using hk
  · simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hz.sqrt

theorem projectUsingLine {D : Dynamics H hbar} (hs : D.simple) {z : H.E}
    (hz : Graph D.energy.operator z 0) (hn : z ≠ 0) (v : H.E) :
    groundProjection D v = (⟪z,v⟫_ℂ / ⟪z,z⟫_ℂ) • z := by
  obtain ⟨d, hd⟩ := hs _ hz
  have hd' : d ≠ 0 := by
    intro he
    exact hn (hd.trans (by rw [he, zero_smul]))
  have he : groundProjection D v = (⟪D.S.vacuum,v⟫_ℂ / d) • z := by
    rw [lineProjection hs, hd, smul_smul, div_mul_cancel₀ _ hd']
  have ho := projectOrthogonal D v z hz
  rw [← inner_eq_zero_symm, inner_sub_right, sub_eq_zero, he, inner_smul_right] at ho
  rw [ho, mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hn)]
  exact he

/-- No continuity of point spectral projections at atoms is presumed. -/
theorem projectionLimit
    (hr : ∀ v, Tendsto (fun i => resolvent (A i) v) l (𝓝 (resolvent B v)))
    (hb : Tendsto (fun i => (A i).bottom) l (𝓝 B.bottom))
    (ht : ∀ᶠ i in l, Trial (A i) u κ Δ) (hB : Trial B u κ Δ) (v : H.E) :
    Tendsto (fun i => groundProjection (A i).dyn v) l (𝓝 (groundProjection B.dyn v)) := by
  obtain ⟨x,y,hxy,hx,hy⟩ := rawRecovery hr B.attained
  have hy' : Tendsto (fun i => y i - (A i).bottom • x i) l (𝓝 0) := by
    simpa using hy.sub (hb.smul hx)
  have hg (i) : Graph (A i).dyn.energy.operator (x i) (y i - (A i).bottom • x i) := by
    rw [(A i).shifted, sub_add_cancel]
    exact hxy i
  obtain ⟨z,hz,hlim⟩ := recoverLine hB.gap ht (.of_forall hg) hx hy'
  have hn : ⟪B.dyn.S.vacuum,B.dyn.S.vacuum⟫_ℂ ≠ 0 := by rw [B.dyn.S.normalized]; exact one_ne_zero
  rw [projectUsingLine hB.simple B.dyn.zero (inner_self_ne_zero.mp hn)]
  have he := (hlim.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))).div
    (hlim.inner (𝕜 := ℂ) hlim) hn
  apply (he.smul hlim).congr'
  filter_upwards [ht, hlim.eventually_ne (inner_self_ne_zero.mp hn)] with i hi hi'
  exact (projectUsingLine hi.simple (hz i) hi' v).symm

/-- Ground comparison at a fixed site, including a reference outside its original box. -/
theorem minimaAt {c : Constants} {r : Regulator c} {a : Site}
    {ref : (r.H a).E}
    (hr : ∀ v, Tendsto (fun m => resolvent (r.law a (some m)) v)
      (degreeTail a r.series) (𝓝 (resolvent (r.law a none) v)))
    (ht : ∀ᶠ m in degreeTail a r.series, Trial (r.law a (some m)) ref κ Δ ∧
      Oriented (r.law a (some m)).dyn ref)
    (hB : Trial (r.law a none) ref κ Δ) (ho : Oriented (r.law a none).dyn ref) :
    Tendsto (fun m => (r.law a (some m)).bottom) (degreeTail a r.series)
      (𝓝 (r.law a none).bottom) ∧ GroundAt r a := by
  have hb := bottomLimit hr ht hB ho
  have hp := projectionLimit hr hb (ht.mono fun _ h => h.1) hB ref
  exact ⟨hb, groundAt_of_projection r a ref hp hB.projectionNe
    (ht.mono fun _ h => h.2) (ho hB.projectionNe)⟩

end QG.Cutoffs
