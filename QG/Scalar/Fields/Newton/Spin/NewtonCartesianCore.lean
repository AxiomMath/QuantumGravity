import QG.Boson.GraphCore
import QG.Boson.Ordinary
import QG.Scalar.Fields.Operators.Continuity

/-! Extension of a finite coherent comparison to the first free energy graph. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

private theorem annular_coherent_sum {H : Hilbert} (S : Sectors H) {h : ℝ}
    {v : H.E} (hv : v ∈ S.annularSpan h) :
    ∃ a : {z : Label // BoundedLabel h z} →₀ ℂ,
      (∑ i : a.support, a i.val • S.expVec (amplitude h i.val.val)) = v := by
  classical
  have hRange : Set.range (fun z : {z : Label // BoundedLabel h z} =>
      S.expVec (amplitude h z.val)) =
      (fun z => S.expVec (amplitude h z)) '' {z | BoundedLabel h z} := by
    ext w
    exact ⟨fun ⟨z, hz⟩ => ⟨z.val, z.property, hz⟩,
      fun ⟨z, hz, hw⟩ => ⟨⟨z, hz⟩, hw⟩⟩
  unfold Sectors.annularSpan at hv
  rw [← hRange] at hv
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  refine ⟨a, ?_⟩
  rw [← ha, Finsupp.sum]
  conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]

/-- A dual estimate on finite coherent combinations gives a norm estimate at
every input of the first free energy graph after displacement. -/
theorem newton_cartesian_core {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {f : Amp} (hf : Amplitude f) (T W : Op H) (t : ℂ)
    (r K : ℝ) (hr : 1 ≤ r) (hK : 0 ≤ K)
    (hFinite : ∀ {v y : H.E}, Graph ((S.fock h).energy.power 1) v y →
      ∀ {ι₀ : Type} [Fintype ι₀] (p : ι₀ → Amp), (∀ i, Amplitude (p i)) → ∀ d : ι₀ → ℂ,
        let u := S.displacement (r • f) v
        u = (∑ i, d i • S.expVec (p i)) →
        ∀ {ι : Type} [Fintype ι] (g : ι → Amp), (∀ i, Amplitude (g i)) → ∀ c : ι → ℂ,
          let w := ∑ i, c i • S.expVec (g i)
          ‖⟪w, T u⟫_ℂ - t * ⟪w, u⟫_ℂ‖ ≤ K * (‖y‖ / r + ‖u - W u‖) * ‖w‖)
    {v y : H.E} (hy : Graph ((S.fock h).energy.power 1) v y) :
    let u := S.displacement (r • f) v
    ‖T u - t • u‖ ≤ K * (‖y‖ / r + ‖u - W u‖) := by
  classical
  let D := S.displacement (r • f)
  have hAnnular {v₀ y₀ : H.E} (hy₀ : Graph ((S.fock h).energy.power 1) v₀ y₀)
      (hv₀ : v₀ ∈ S.annularSpan h) :
      ‖T (D v₀) - t • D v₀‖ ≤ K * (‖y₀‖ / r + ‖D v₀ - W (D v₀)‖) := by
    obtain ⟨a, ha⟩ := annular_coherent_sum S hv₀
    let g (i : a.support) := amplitude h i.val.val
    have hg (i : a.support) : Amplitude (g i) := amplitude_valid hh _
    have hShift : Amplitude (r • f) := line_valid hf r
    have hInput :
        D v₀ = ∑ i : a.support, (a i.val * shiftCoeff (r • f) (g i)) •
          S.expVec (r • f + g i) := by
      rw [← ha, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change D (a i.val • S.expVec (g i)) = _
      rw [map_smul, S.ordinary hShift (hg i), smul_smul]
    let e := T (D v₀) - t • D v₀
    let B := K * (‖y₀‖ / r + ‖D v₀ - W (D v₀)‖)
    let tests : Set H.E := {w | ‖⟪w, e⟫_ℂ‖ ≤ B * ‖w‖}
    have hClosed : IsClosed tests :=
      isClosed_le (continuous_id.inner continuous_const).norm
        (continuous_const.mul continuous_norm)
    have hTests : (S.annularSpan h : Set H.E) ⊆ tests := by
      intro w hw
      obtain ⟨b, hb⟩ := annular_coherent_sum S hw
      have h := hFinite hy₀ (fun i => r • f + g i)
        (fun i => amplitude_add hShift (hg i)) (fun i => a i.val * shiftCoeff (r • f) (g i))
        hInput (fun j : b.support => amplitude h j.val.val) (fun _ => amplitude_valid hh _)
        (fun j => b j.val)
      change ‖⟪w, T (D v₀) - t • D v₀⟫_ℂ‖ ≤ B * ‖w‖
      simpa only [hb, inner_sub_right, inner_smul_right] using h
    have he : e ∈ tests := closure_minimal hTests hClosed (S.annular_dense hh e)
    change ‖⟪e, e⟫_ℂ‖ ≤ B * ‖e‖ at he
    change ‖e‖ ≤ B
    by_cases he₀ : ‖e‖ = 0
    · rw [he₀]
      exact mul_nonneg hK (add_nonneg (div_nonneg (norm_nonneg _) (zero_le_one.trans hr))
        (norm_nonneg _))
    · rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at he
      exact le_of_mul_le_mul_right he (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he₀))
  let comparison : Set (H.E × H.E) :=
    {z | ‖T (D z.1) - t • D z.1‖ ≤ K * (‖z.2‖ / r + ‖D z.1 - W (D z.1)‖)}
  have hD : Continuous (fun z : H.E × H.E => D z.1) := D.continuous.comp continuous_fst
  have hComparison : IsClosed comparison :=
    isClosed_le ((T.continuous.comp hD).sub (continuous_const.smul hD)).norm
      (continuous_const.mul ((continuous_snd.norm.div_const r).add
        (hD.sub (W.continuous.comp hD)).norm))
  have hvy : (v, y) ∈ closure comparison := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨hv, rfl⟩ := hy
    let A := (S.fock h).energy.power 1
    obtain ⟨w, hw, hDist⟩ := (S.energy_power_core hh zero_le_one).2 ⟨v, hv⟩ ε hε
    refine ⟨((w : H.E), A w), hAnnular ⟨w.property, rfl⟩ hw, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨(sq_lt_sq₀ (norm_nonneg _) hε.le).mp
        ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt hDist),
      (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
        ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hDist)⟩
  exact closure_minimal Set.Subset.rfl hComparison hvy

end QG.Scalar.Fields
