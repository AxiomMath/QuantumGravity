import QG.Cutoffs.FixedLetters

/-! Strong bounded-word limits on arbitrary converging inputs, uniform
on compact date families, and the full square-summable amplification. -/

noncomputable section
open Filter
open scoped Topology ENNReal
namespace QG.Cutoffs.AtDegree
open ScalarModel Recognition

variable {c : Constants} {r : Regulator c} {a : Site} (h : FixedDegreeLimit r a)
    {n : ℕ} {T : Set (Fin n → ℝ)} (hT : IsCompact T)

include h hT

theorem movingWord (w : List (BoundedLetter n)) {x : ℕ × Wall → (r.H a).E}
    {v : (r.H a).E} (hx : Tendsto x (degreeTail a r.series) (𝓝 v)) :
    TendstoUniformlyOn (fun m t => boundedWord (finite r a m) w t (x m))
      (fun t => boundedWord (entire r a) w t v) (degreeTail a r.series) T := by
  let _ := degreeNonempty a r.series
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp hT
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  apply MovingLimit.uniform
  induction w with
  | nil => exact fun _ => hx.comp tendsto_fst
  | cons e l ih =>
    obtain ⟨M,_,hb⟩ := letterBound c.hbar e
    intro t
    exact movingInput
      (A := fun z : (ℕ × Wall) × T => e.eval (finite r a z.1) z.2)
      (B := e.eval (entire r a) t) (c := M) (fun z => hb _ _ _)
      (fun u => (letters h hT continuous_id e).1 u t) (ih t)

/-- The fixed-site counterpart of the exposition Products. -/
theorem products (w : List (BoundedLetter n)) :
    let E := fun m t => boundedWord (finite r a m) w t - boundedWord (entire r a) w t
    (∀ v, TendstoUniformlyOn (fun m t => E m t v) (fun _ => 0) (degreeTail a r.series) T) ∧
    ∀ (R : Type) (v : Idle (r.H a) R) (ε : ℝ), 0 < ε →
      ∀ᶠ m in degreeTail a r.series, ∀ t ∈ T,
        (∑' j, ENNReal.ofReal (‖E m t (v j)‖ ^ 2)) < ENNReal.ofReal (ε ^ 2) := by
  intro E
  have hl (v : (r.H a).E) :
      TendstoUniformlyOn (fun m t => E m t v) (fun _ => 0) (degreeTail a r.series) T := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hw := movingWord h hT w (tendsto_const_nhds (x := v))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hw ε hε] with m hm t ht
    have he := hm t ht
    rw [dist_comm,dist_eq_norm] at he
    rw [dist_zero_left]
    exact he
  obtain ⟨M,_,hb⟩ := wordBound c.hbar w
  have hn (m t) : ‖E m t‖ ≤ M + M := norm_sub_le_of_le (hb _ _ _) (hb _ _ _)
  exact ⟨hl,fun _ v _ hε => idleStrong hT hn hl v hε⟩

end QG.Cutoffs.AtDegree
