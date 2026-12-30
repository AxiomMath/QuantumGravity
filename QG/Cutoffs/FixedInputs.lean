import QG.Cutoffs.FixedProducts

/-! A single degree threshold for every idle and every normalized
coordinate array on one finite family of converging inputs. -/

noncomputable section
open Filter
open scoped Topology ENNReal
namespace QG.Cutoffs.AtDegree
open ScalarModel

variable {c : Constants} {r : Regulator c} {a : Site} {n m : ℕ}

/-- The Hilbert-Schmidt bound on a finite column family, after any
amplification. The columns need not be independent. -/
theorem columnBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : Fin m → E) {R : Type} (b : R → Fin m → ℂ)
    (hb : (∑' j, ∑ i, ENNReal.ofReal (‖b j i‖ ^ 2)) ≤ 1) :
    (∑' j, ENNReal.ofReal (‖∑ i, b j i • e i‖ ^ 2)) ≤
      ENNReal.ofReal (∑ i, ‖e i‖ ^ 2) := by
  have ht (j) : ‖∑ i, b j i • e i‖ ^ 2 ≤ (∑ i, ‖b j i‖ ^ 2) * ∑ i, ‖e i‖ ^ 2 := by
    apply le_trans _ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖b j i‖) (fun i => ‖e i‖))
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [norm_smul] using norm_sum_le Finset.univ (fun i => b j i • e i)
  apply (ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (ht j)).trans
  have he (j) : ENNReal.ofReal ((∑ i, ‖b j i‖ ^ 2) * ∑ i, ‖e i‖ ^ 2) =
      (∑ i, ENNReal.ofReal (‖b j i‖ ^ 2)) * ENNReal.ofReal (∑ i, ‖e i‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (f := fun i => ‖b j i‖ ^ 2) (fun _ _ => sq_nonneg _)]
  simp_rw [he]
  rw [ENNReal.tsum_mul_right]
  simpa only [one_mul] using mul_le_mul_left hb (ENNReal.ofReal (∑ i, ‖e i‖ ^ 2))

theorem finiteInputs (h : FixedDegreeLimit r a) (v : Fin m → (r.H a).E)
    (f : ℕ × Wall → Fin m → (r.H a).E)
    (hf : ∀ j, Tendsto (fun l => f l j) (degreeTail a r.series) (𝓝 (v j)))
    (w : List (BoundedLetter n)) {T : Set (Fin n → ℝ)} (hT : IsCompact T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in degreeTail a r.series, ∀ t ∈ T, ∀ (R : Type) (b : R → Fin m → ℂ),
      (∑' j, ∑ i, ENNReal.ofReal (‖b j i‖ ^ 2)) ≤ 1 →
        (∑' j, ENNReal.ofReal (‖∑ i, b j i •
          (boundedWord (finite r a l) w t (f l i) - boundedWord (entire r a) w t (v i))‖ ^ 2)) <
        ENNReal.ofReal (ε ^ 2) := by
  let e l t i := boundedWord (finite r a l) w t (f l i) - boundedWord (entire r a) w t (v i)
  have hl : TendstoUniformlyOn (fun l t => ∑ i, ‖e l t i‖ ^ 2) (fun _ => 0)
      (degreeTail a r.series) T := by
    apply Recognition.compactUniform hT continuousOn_const
    intro t ht
    have he (i : Fin m) : Tendsto (fun z => e z.1 z.2 i)
        (degreeTail a r.series ×ˢ 𝓝[T] t) (𝓝 0) := by
      have hw := movingWord h hT w (hf i)
      refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
      filter_upwards [tendsto_fst.eventually (Metric.tendstoUniformlyOn_iff.mp hw δ hδ),
        tendsto_snd.eventually self_mem_nhdsWithin] with z hz hs
      have hb := hz z.2 hs
      rw [dist_comm,dist_eq_norm] at hb
      rw [dist_zero_right]
      exact hb
    simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => (he i).norm.pow 2)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl (ε^2) (by positivity)] with l hl t ht R b hb
  apply (columnBound (e l t) b hb).trans_lt
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have hδ := hl t ht
  rw [dist_zero_left,Real.norm_eq_abs] at hδ
  exact (le_abs_self _).trans_lt hδ

end QG.Cutoffs.AtDegree
