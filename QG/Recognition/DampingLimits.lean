import QG.Recognition.Damping
import QG.Recognition.StateLower

/-! Choose a damping level on each entire rectangle. Only the level may
depend on the state. All vectors and the cost use the same identifications. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {R : Type} {H : Hilbert}

def level (k : ℕ) : ℝ := (k : ℝ) + 1

theorem levelPos (k : ℕ) : 0 < level k := by unfold level; positivity

theorem dampVector (B : Spectrum H) (v : H.E) :
    Tendsto (fun k => B.bounded (damp (level k)) v) atTop (𝓝 v) := by
  let := B.finite v
  have hs : Tendsto (fun k => sqRep (B.law v) (damp (level k))) atTop
      (𝓝 (sqRep (B.law v) 1)) := by
    apply sqDominated (fun k => bbLp _ (dampBB (levelPos k))) (bbLp _ bbOne)
      (integrable_const (2 ^ 2 : ℝ))
    · refine Eventually.of_forall fun k => ae_of_all _ fun e => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_le
        (dampBound (levelPos k) e) (by simp : ‖(1 : ℝ → ℂ) e‖ ≤ 1) |>.trans_eq (by norm_num)) _
    · refine sqTendstoOfEq (ae_of_all _ fun e => ?_)
      obtain ⟨n, hn⟩ := exists_nat_ge e
      filter_upwards [eventually_ge_atTop n] with k hk
      have he : e ≤ level k := hn.trans ((Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one))
      simp only [damp, attenuation, max_eq_left he, div_self (levelPos k).ne',
        Complex.ofReal_one, Pi.one_apply]
  let h : Represents (fromSpectral B).action v (B.law v) := (fromSpectral B).repr v
  have hl : Tendsto (fun k => h.vec (damp (level k))) atTop (𝓝 (h.vec 1)) :=
    (h.iso.continuous.tendsto _).comp hs
  rw [h.one] at hl
  exact hl.congr fun k => (boundedEval B (dampBB (levelPos k)) v).symm

theorem dampIdle (B : Spectrum H) (v : Idle H R) :
    Tendsto (fun k => amplify R (B.bounded (damp (level k))) v) atTop (𝓝 v) := by
  have hl := amplifyLimits (V := (1 : Op H)) (M := 1)
    (fun k => boundedNorm B (dampBB (levelPos k)) zero_le_one (dampBound (levelPos k)))
    (dampVector B) v
  rwa [show amplify R (1 : Op H) v = v from lp.ext (funext fun _ => rfl)] at hl

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {J : ∀ i, Unitary (A.H i) C.H} {σ : Density (Idle C.H R)}

theorem costCeiling (hm : jointMean σ C.D.energy < ⊤) {b : ℝ} (hb : 0 < b) :
    (σ.read (amplify R (C.D.energy.bounded (cost b)))).re ≤ (jointMean σ C.D.energy).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hm.ne, meanRead]
  exact le_iSup (fun c : {r : ℝ // 0 < r} =>
    ENNReal.ofReal (σ.read (amplify R (C.D.energy.bounded (cost c.val)))).re) ⟨b, hb⟩

theorem selectDamping (hc : ColumnLimits A.net C.D.S J) (hm : jointMean σ C.D.energy < ⊤) :
    ∃ b δ : A.grid.Index → ℝ, (∀ i, 0 < b i) ∧ Tendsto δ A.grid.tail (𝓝 0) ∧
      (∀ n, Tendsto (fun i => jointCarry R (J i) (A.osc i).dyn.energy (damp (b i)) (σ.vec n))
        A.grid.tail (𝓝 (σ.vec n))) ∧
      ∀ᶠ i in A.grid.tail, (σ.read (jointCarry R (J i) (A.osc i).dyn.energy (cost (b i)))).re ≤
        (jointMean σ C.D.energy).toReal + δ i := by
  let F := fun k i => jointCarry R (J i) (A.osc i).dyn.energy (damp (level k))
  let V := fun k => amplify R (C.D.energy.bounded (damp (level k)))
  let T := fun k i => jointCarry R (J i) (A.osc i).dyn.energy (cost (level k))
  let M := (jointMean σ C.D.energy).toReal
  let ε := fun k => 1 / level k
  let P := fun k i => k = 0 ∨ (σ.read (T k i)).re ≤ M + ε k ∧
    ∀ n ∈ Finset.range k, dist (F k i (σ.vec n)) (V k (σ.vec n)) < ε k
  have hp (k) : ∀ᶠ i in A.grid.tail, P k i := by
    have he : 0 < ε k := one_div_pos.mpr (levelPos k)
    have hb := (levelPos k).le
    have hl := (Complex.continuous_re.tendsto _).comp
      (readLimit σ (fun i => jointBound R (J i) (A.osc i).dyn.energy (costBB hb) hb (costBound hb))
        (jointLimits hc (costCont _) (costBB hb)))
    have hx := hl.eventually_lt_const ((costCeiling hm (levelPos k)).trans_lt (lt_add_of_pos_right M he))
    have hy : ∀ᶠ i in A.grid.tail, ∀ n ∈ Finset.range k,
        dist (F k i (σ.vec n)) (V k (σ.vec n)) < ε k := by
      apply (eventually_all_finset _).mpr
      exact fun n _ => Metric.tendsto_nhds.mp
        (jointLimits hc (dampCont (levelPos k)) (dampBB (levelPos k)) (σ.vec n)) _ he
    filter_upwards [hx, hy] with i hi h using Or.inr ⟨hi.le, h⟩
  obtain ⟨N, ht, hP⟩ := selectStage A.grid P (fun _ => Or.inl rfl) hp
  have hδ : Tendsto (ε ∘ N) A.grid.tail (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  refine ⟨level ∘ N, ε ∘ N, fun _ => levelPos _, hδ, ?_, ?_⟩
  · intro n
    refine Metric.tendsto_nhds.mpr fun r hr => ?_
    have hh := half_pos hr
    filter_upwards [ht.eventually (eventually_gt_atTop n), hδ.eventually_lt_const hh,
      Metric.tendsto_nhds.mp ((dampIdle C.D.energy (σ.vec n)).comp ht) _ hh] with i hn hi hv
    have he := ((hP i).resolve_left (by omega)).2 n (Finset.mem_range.mpr hn)
    exact (dist_triangle _ (V (N i) (σ.vec n)) _).trans_lt
      ((add_lt_add (he.trans hi) hv).trans_eq (add_halves r))
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi using
      ((hP i).resolve_left hi.ne').1

end QG.Recognition
