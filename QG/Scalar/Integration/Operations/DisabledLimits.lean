import QG.Scalar.Integration.Operations.Admission
import QG.Scalar.Integration.PairedLimits

/-! In a disabled native run only the field wait depends on the regulator.
The equipment wait acts with its original spectral weight on the same split. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration
open ScalarModel Witness Recognition Cutoffs
open Canonical

variable {c : Constants} {x : Realized c}

/-- The native field wait converges strongly across all eligible levels,
uniformly for times in a fixed compact set. -/
theorem nativeWait_uniform (h : FullFit x.Q.cutoff x.C x.Q.embed)
    (bg bs : ℕ) {T : Set ℝ} (hT : IsCompact T) (v : x.H.E) :
    TendstoUniformlyOn
      (fun (i : LevelSetting bg bs x.Q.cutoff.series.threshold) t =>
        (Native.Index.wait ⟨bg, bs, i⟩ t) v)
      (fun t => x.wait t v) (levelGrid bg bs x.Q.cutoff.series.threshold).tail T := by
  let dates := fun t : ℝ => fun _ : Fin 1 => t
  have hdates : IsCompact (dates '' T) := hT.image (by unfold dates; fun_prop)
  have hp := ((allLevelsOfFit h bg bs).simultaneous.2.2.1.products
    1 [.date 0] _ hdates).1 v
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hp ε hε] with i hi t ht
  have he := hi (dates t) ⟨t, ht, rfl⟩
  rw [dist_zero_left] at he
  simp only [wordError, boundedWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, BoundedLetter.eval, sub_apply] at he
  change ‖carry (x.Q.embed (site i.setting))
    ((x.Q.cutoff.law (site i.setting) i.level).dyn.S.act (.wait t)).toLinearIsometry.toContinuousLinearMap v -
    x.wait t v‖ < ε at he
  rw [carryApply] at he
  rw [dist_comm, dist_eq_norm]
  exact he

private theorem uniformOnTotal {ι E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {l : Filter ι} {T : Set ℝ} {b : X → E} (hb : Total b)
    (U : ι → ℝ → E ≃ₗᵢ[ℂ] E) (V : ℝ → E ≃ₗᵢ[ℂ] E)
    (h : ∀ j, TendstoUniformlyOn (fun i t => U i t (b j)) (fun t => V t (b j)) l T) (v : E) :
    TendstoUniformlyOn (fun i t => U i t v) (fun t => V t v) l T := by
  let W (p : ι × ℝ) := (U p.1 p.2).trans (V p.2).symm
  have hd (p : ι × ℝ) (w : E) : dist (W p w) w = dist (V p.2 w) (U p.1 p.2 w) := by
    rw [dist_comm]
    change dist w ((V p.2).symm (U p.1 p.2 w)) = _
    rw [← (V p.2).isometry.dist_eq, (V p.2).apply_symm_apply]
  have hb' (j : X) : Tendsto (fun p => W p (b j)) (l ×ˢ 𝓟 T) (𝓝 (b j)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact eventually_prod_principal_iff.mpr
      ((Metric.tendstoUniformlyOn_iff.mp (h j) ε hε).mono fun i hi t ht =>
        (hd (i, t) (b j)).symm ▸ hi t ht)
  have hv := strongOnTotal hb W (LinearIsometryEquiv.refl ℂ E) hb' v
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply Eventually.mono (eventually_prod_principal_iff.mp (Metric.tendsto_nhds.mp hv ε hε))
  intro i hi t ht
  exact (hd (i, t) v) ▸ hi t ht

private theorem splitDist {H A L : Hilbert} (J : Split H A L) (u v : H.E) (a : A.E) :
    dist (J.pair u a) (J.pair v a) = dist u v * ‖a‖ := by
  change dist (pairWith J a u) (pairWith J a v) = _
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact pairNorm J (u - v) a

/-- The actual free dynamics of a disabled run converges on each full
apparatus vector, uniformly on compact signed wait times. -/
theorem nativeDisabledFree_uniform (h : FullFit x.Q.cutoff x.C x.Q.embed)
    (P : Apparatus x) (bg bs : ℕ) (start stop : ℝ)
    {T : Set ℝ} (hT : IsCompact T) (v : P.H.E) :
    TendstoUniformlyOn
      (fun (i : LevelSetting bg bs x.Q.cutoff.series.threshold) t =>
        (nativeDisabled P ⟨bg, bs, i⟩ start stop).free t v)
      (fun t => P.free t v) (levelGrid bg bs x.Q.cutoff.series.threshold).tail T := by
  apply uniformOnTotal (pairTotal P.split) _ _ _ v
  rintro ⟨u, a⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hb : 0 < ‖a‖ + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (nativeWait_uniform h bg bs hT u)
    (ε / (‖a‖ + 1)) (div_pos hε hb)] with i hi t ht
  rw [P.action, (nativeDisabled P ⟨bg, bs, i⟩ start stop).action,
    splitDist, ← QG.Oscillator.waitUnitary_apply, LinearIsometryEquiv.norm_map]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans_lt
    ((lt_div_iff₀ hb).mp (hi t ht))

/-- Shift wait time to the actual start date in the disabled ordered run. -/
theorem nativeDisabled_uniform (h : FullFit x.Q.cutoff x.C x.Q.embed)
    (P : Apparatus x) (bg bs : ℕ) (start stop : ℝ)
    {T : Set ℝ} (hT : IsCompact T) (v : P.H.E) :
    TendstoUniformlyOn
      (fun (i : LevelSetting bg bs x.Q.cutoff.series.threshold) t =>
        (nativeDisabled P ⟨bg, bs, i⟩ start stop).U t v)
      (fun t => P.free (t - start) v) (levelGrid bg bs x.Q.cutoff.series.threshold).tail T := by
  let elapsed := fun t : ℝ => t - start
  have he : IsCompact (elapsed '' T) := hT.image (by unfold elapsed; fun_prop)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (nativeDisabledFree_uniform h P bg bs start stop he v) ε hε] with i hi t ht
  exact hi (elapsed t) ⟨t, ht, rfl⟩

/-- Both count thresholds control every eligible level, including the
degree-first level, throughout the compact interval of tested dates. -/
theorem nativeDisabled_eventuallyBoth (h : FullFit x.Q.cutoff x.C x.Q.embed)
    (P : Apparatus x) (start stop : ℝ) {T : Set ℝ} (hT : IsCompact T)
    (v : P.H.E) {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth (x := x) fun i =>
      ∀ t ∈ T, dist (P.free (t - start) v) ((nativeDisabled P i start stop).U t v) < ε := by
  intro bg bs
  obtain ⟨N, hN⟩ := (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mp
    (Metric.tendstoUniformlyOn_iff.mp (nativeDisabled_uniform h P bg bs start stop hT v) ε hε)
  exact ⟨N, N, hN⟩

open Boson QG.Approximation in
/-- Each registered cut supplies the same disabled convergence statement
on its own apparatus and its own count tails. -/
theorem RegisteredPair.disabledLimits {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
    {o s : OperatingData completedHilbert} (h : RegisteredPair F p q o s)
    (A : Apparatus (finalCut F p o)) (B : Apparatus (stoppedCut F q s))
    (start stop : ℝ) {T : Set ℝ} (hT : IsCompact T)
    (u : A.H.E) (v : B.H.E) {ε : ℝ} (hε : 0 < ε) :
    (Native.EventuallyBoth (x := finalCut F p o) fun i =>
      ∀ t ∈ T, dist (A.free (t - start) u) ((nativeDisabled A i start stop).U t u) < ε) ∧
    (Native.EventuallyBoth (x := stoppedCut F q s) fun i =>
      ∀ t ∈ T, dist (B.free (t - start) v) ((nativeDisabled B i start stop).U t v) < ε) :=
  ⟨nativeDisabled_eventuallyBoth h.fits.1 A start stop hT u hε,
    nativeDisabled_eventuallyBoth h.fits.2 B start stop hT v hε⟩

end QG.Scalar.Integration
