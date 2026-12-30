import QG.Cutoffs.ShapeParameters

/-! Compare two free choices of cutoff at the same shape and sample.
The second one can then go to infinity pointwise. -/

noncomputable section
open Filter NormedSpace
open scoped Topology
namespace QG.Cutoffs

variable {ι Ω E : Type} [PseudoMetricSpace E] {l : Filter ι}
    {Y : ι → Ω → E} {V : Ω → E}

theorem alongUniform {α : Type} {f : Filter α} (h : TendstoUniformly Y V l)
    {m : α → ι} (hm : Tendsto m f l) (z : α → Ω) :
    Tendsto (fun i => dist (V (z i)) (Y (m i) (z i))) f (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hm.eventually (Metric.tendstoUniformly_iff.mp h ε hε)] with i hi
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] using hi (z i)

theorem uniformOfPair [l.NeBot] (hv : ∀ t, Tendsto (fun m => Y m t) l (𝓝 (V t)))
    (h : ∀ {α : Type} (u : Ultrafilter α) (m m' : α → ι) (t : α → Ω),
      Tendsto m u l → Tendsto m' u l →
      Tendsto (fun x => dist (Y (m x) (t x)) (Y (m' x) (t x))) u (𝓝 0)) :
    TendstoUniformly Y V l := by
  have hp : Tendsto (fun x => dist (Y x.1.1 x.2) (Y x.1.2 x.2))
      (across (l ×ˢ l) Ω) (𝓝 0) := by
    rw [tendsto_iff_ultrafilter]
    intro u hu
    have hi := acrossFst.mono_left hu
    exact h u _ _ _ (tendsto_fst.comp hi) (tendsto_snd.comp hi)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨_,hs,_,ht,hh⟩ := eventually_prod_iff.mp
    (eventuallyAcross.mp (hp.eventually (gt_mem_nhds (half_pos hε))))
  filter_upwards [hs] with m hm t
  rw [dist_comm]
  exact lt_of_le_of_lt (le_of_tendsto (tendsto_const_nhds.dist (hv t))
    (ht.mono fun n hn => (hh hm hn t).le)) (half_lt_self hε)

theorem compactSample {α X : Type} [TopologicalSpace X] [CompactSpace X]
    (u : Ultrafilter α) (t : α → X) : ∃ z, Tendsto t u (𝓝 z) := by
  exact ⟨(u.map t).lim,by simpa only [Tendsto,Ultrafilter.coe_map] using (u.map t).le_nhds_lim⟩

theorem normalizedDistance {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x y : H} (hx : 7/8 ≤ ‖x‖^2) (hy : y ≠ 0) :
    dist (normalize x) (normalize y) ≤ 4 * dist x y := by
  have h₁ : (1:ℝ)/2 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
  have h₂ : ‖y - ‖x‖ • normalize y‖ ≤ dist x y := by
    have he : y - ‖x‖ • normalize y = (‖y‖ - ‖x‖) • normalize y := by
      rw [sub_smul,norm_smul_normalize]
    rw [he,norm_smul,norm_normalize hy,mul_one,Real.norm_eq_abs,abs_sub_comm,dist_eq_norm]
    exact abs_norm_sub_norm_le _ _
  have h₃ : ‖x‖ * dist (normalize x) (normalize y) ≤ dist x y + dist x y := by
    rw [dist_eq_norm,← norm_smul_of_nonneg (norm_nonneg x),smul_sub,norm_smul_normalize]
    rw [← dist_eq_norm]
    exact (dist_triangle _ y _).trans (add_le_add le_rfl (by rwa [dist_eq_norm]))
  linarith [mul_le_mul_of_nonneg_right h₁ (dist_nonneg (x := normalize x) (y := normalize y))]

end QG.Cutoffs
