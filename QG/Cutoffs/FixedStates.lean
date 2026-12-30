import QG.Cutoffs.FixedLetters
import QG.Recognition.Recovery

/-! At a fixed site the spectral damping argument works on the full degree filter. One
damping level per degree works for every strength and for the entire joint density. -/

noncomputable section
open Filter
open scoped Topology ENNReal
namespace QG.Cutoffs.AtDegree
open ScalarModel Recognition

variable {H : Hilbert} {R : Type}

private abbrev same (H : Hilbert) : Unitary H H := LinearIsometryEquiv.refl ℂ H.E

private theorem included (σ : Density (Idle H R)) : Included (same H).toLinearIsometry σ σ := by
  intro i j B
  apply congrArg (block σ i j)
  have hi : (same H).toLinearIsometry.toContinuousLinearMap.adjoint =
      (same H).toLinearIsometry.toContinuousLinearMap := (same H).adjoint_eq_symm
  rw [hi]
  rfl

private theorem ceiling {B : Spectrum H} {σ : Density (Idle H R)}
    (hm : jointMean σ B < ⊤) {b : ℝ} (hb : 0 < b) :
    (σ.read (amplify R (B.bounded (cost b)))).re ≤ (jointMean σ B).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hm.ne,meanRead]
  exact le_iSup (fun c : {r : ℝ // 0 < r} =>
    ENNReal.ofReal (σ.read (amplify R (B.bounded (cost c.val)))).re) ⟨b,hb⟩

variable {c : Constants} {r : Regulator c} {a : Site} (h : FixedDegreeLimit r a)
    {σ : Density (Idle (r.H a) R)}

private abbrev test (r : Regulator c) (a : Site) (R : Type) (l : ℕ × Wall) (f : ℝ → ℂ) :=
  jointCarry R (same (r.H a)) (finite r a l).energy f

include h in
private theorem joint {f : ℝ → ℂ} (hf : Continuous f) (hb : IsBoundedBorel f)
    (v : Idle (r.H a) R) :
    Tendsto (fun l => test r a R l f v) (degreeTail a r.series)
      (𝓝 (amplify R ((entire r a).energy.bounded f) v)) := by
  obtain ⟨M,hm,hM⟩ := bbBound hb
  refine amplifyLimits (M := M) (fun _ => (carryBound _ _).trans (boundedNorm _ hb hm hM)) ?_ v
  intro x
  simp only [carryApply]
  exact energy h hf hb x

include h in
theorem lower {ρ : ℕ × Wall → Density (Idle (r.H a) R)}
    (hp : Tendsto (fun l => predual (ρ l) σ) (degreeTail a r.series) (𝓝 0)) :
    jointMean σ (entire r a).energy ≤ liminf
      (fun l => jointMean (ρ l) (finite r a l).energy) (degreeTail a r.series) := by
  let _ := degreeNonempty a r.series
  rw [meanRead]
  refine iSup_le fun b => ?_
  have hb := b.property
  have ht := (Complex.continuous_re.tendsto _).comp
    (varyingReadLimit hp hb (fun _ => jointBound _ _ _ (costBB hb.le) hb.le (costBound hb.le))
      (joint h (costCont b) (costBB hb.le)))
  rw [← (ENNReal.tendsto_ofReal ht).liminf_eq]
  refine liminf_le_liminf ?_
  refine Eventually.of_forall fun l => ?_
  rw [meanIncluded (included (ρ l))]
  exact le_iSup (fun d : {x : ℝ // 0 < x} =>
    ENNReal.ofReal ((ρ l).read (test r a R l (cost d.val))).re) b

/-- Select a stage on an entire degree slice. -/
theorem selectDegree {b : Series} (a : Site) (P : ℕ → ℕ × Wall → Prop)
    (hz : ∀ l, P 0 l) (hp : ∀ n, ∀ᶠ l in degreeTail a b, P n l) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      ∀ᶠ l in degreeTail a b, P (N l.1) l := by
  classical
  choose D hD using fun n => degreeEventually.mp (hp n)
  let ready (d n : ℕ) := n = 0 ∨ D n ≤ d
  let N (d : ℕ) := Nat.findGreatest (ready d) d
  refine ⟨N,tendsto_atTop.mpr (fun n => ?_),degreeEventually.mpr ⟨0,fun d _ he ht w => ?_⟩⟩
  · filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (D n)] with d hn hd
    exact Nat.le_findGreatest hn (show ready d n from Or.inr hd)
  · have hr : ready d (N d) := Nat.findGreatest_spec (Nat.zero_le _)
      (show ready d 0 from Or.inl rfl)
    change P (N d) (d,w)
    rcases hr with hu|hu
    · rw [hu]
      exact hz _
    exact hD _ d hu he ht w

include h in
private theorem levels (hm : jointMean σ (entire r a).energy < ⊤) :
    ∃ b δ : ℕ → ℝ, (∀ d, 0 < b d) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ n, Tendsto (fun l => test r a R l (damp (b l.1)) (σ.vec n))
        (degreeTail a r.series) (𝓝 (σ.vec n))) ∧
      ∀ᶠ l in degreeTail a r.series, (σ.read (test r a R l (cost (b l.1)))).re ≤
        (jointMean σ (entire r a).energy).toReal + δ l.1 := by
  let A k l := test r a R l (damp (level k))
  let V k := amplify R ((entire r a).energy.bounded (damp (level k)))
  let T k l := test r a R l (cost (level k))
  let M := (jointMean σ (entire r a).energy).toReal
  let ε k := 1 / level k
  let P k l := k = 0 ∨ (σ.read (T k l)).re ≤ M + ε k ∧
    ∀ n ∈ Finset.range k, dist (A k l (σ.vec n)) (V k (σ.vec n)) < ε k
  have hp (k) : ∀ᶠ l in degreeTail a r.series, P k l := by
    have he : 0 < ε k := one_div_pos.mpr (levelPos k)
    have hb := (levelPos k).le
    have hl := (Complex.continuous_re.tendsto _).comp
      (readLimit σ (fun _ => jointBound _ _ _ (costBB hb) hb (costBound hb))
        (joint h (costCont _) (costBB hb)))
    have hx := hl.eventually_lt_const ((ceiling hm (levelPos k)).trans_lt (lt_add_of_pos_right M he))
    have hy : ∀ᶠ l in degreeTail a r.series, ∀ n ∈ Finset.range k,
        dist (A k l (σ.vec n)) (V k (σ.vec n)) < ε k :=
      (eventually_all_finset _).mpr fun n _ => Metric.tendsto_nhds.mp
        (joint h (dampCont (levelPos k)) (dampBB (levelPos k)) (σ.vec n)) _ he
    filter_upwards [hx,hy] with l hx hy using Or.inr ⟨hx.le,hy⟩
  obtain ⟨N,hN,hP⟩ := selectDegree a P (fun _ => Or.inl rfl) hp
  have hd : Tendsto Prod.fst (degreeTail a r.series) atTop :=
    tendsto_comap.mono_left inf_le_left
  have ht := hN.comp hd
  have hδ : Tendsto (ε ∘ N) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hN
  refine ⟨level ∘ N,ε ∘ N,fun _ => levelPos _,hδ,?_,?_⟩
  · intro n
    refine Metric.tendsto_nhds.mpr fun t hpos => ?_
    have hh := half_pos hpos
    filter_upwards [hP,ht.eventually (eventually_gt_atTop n),
      (hδ.comp hd).eventually_lt_const hh,
      Metric.tendsto_nhds.mp ((dampIdle (entire r a).energy (σ.vec n)).comp ht) _ hh]
      with l hl hn he hv
    have hy := (hl.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt hn))).2 n (Finset.mem_range.mpr hn)
    exact (dist_triangle _ (V (N l.1) (σ.vec n)) _).trans_lt
      ((add_lt_add (hy.trans he) hv).trans_eq (add_halves t))
  · filter_upwards [hP,ht.eventually (eventually_gt_atTop 0)] with l hl ht using
      (hl.resolve_left ht.ne').1

include h in
theorem recovery (hm : jointMean σ (entire r a).energy < ⊤) :
    ∃ ρ : ℕ × Wall → Density (Idle (r.H a) R),
      Tendsto (fun l => predual (ρ l) σ) (degreeTail a r.series) (𝓝 0) ∧
      Tendsto (fun l => jointMean (ρ l) (finite r a l).energy)
        (degreeTail a r.series) (𝓝 (jointMean σ (entire r a).energy)) := by
  let _ := degreeNonempty a r.series
  obtain ⟨b,δ,hb,hδ,hv,hc⟩ := levels h hm
  let A (l : ℕ × Wall) := test r a R l (damp (b l.1))
  have ha (l) : ‖A l‖ ≤ 1 :=
    jointBound _ _ _ (dampBB (hb l.1)) zero_le_one (dampBound (hb l.1))
  have hk (l) (v : Idle (r.H a) R) : A l v = 0 → v = 0 := jointKernel _ _ (hb l.1) _
  let ρ l := normalized σ (A l) (ha l) (hk l)
  have hp : Tendsto (fun l => predual (ρ l) σ) (degreeTail a r.series) (𝓝 0) :=
    normalizedLimit ha hv hk
  refine ⟨ρ,hp,tendsto_of_le_liminf_of_limsup_le (lower h hp) ?_⟩
  let M := (jointMean σ (entire r a).energy).toReal
  have hd : Tendsto Prod.fst (degreeTail a r.series) atTop :=
    tendsto_comap.mono_left inf_le_left
  have hu : Tendsto (fun l => ENNReal.ofReal (traceFactor σ (A l) ^ 2 * (M + δ l.1)))
      (degreeTail a r.series) (𝓝 (jointMean σ (entire r a).energy)) := by
    simpa only [M,A,Function.comp_apply,one_pow,add_zero,one_mul,ENNReal.ofReal_toReal hm.ne] using
      ENNReal.tendsto_ofReal (((factorLimit ha hv).pow 2).mul ((hδ.comp hd).const_add M))
  rw [← hu.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hc] with l hl
  exact (recoveryBound (σ := σ) (included (ρ l)) (finite r a l).energy
    (a := traceFactor σ (A l)) (hb l.1) (fun _ => rfl)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hl (sq_nonneg _)))

end QG.Cutoffs.AtDegree
