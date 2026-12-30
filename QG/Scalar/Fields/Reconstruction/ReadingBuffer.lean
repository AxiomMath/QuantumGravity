import QG.Canonical.Evolution

/-! A common interior margin for the sampled dates of canonical readings. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel

/-- The indexed signed wait dates of a canonical good family form a compact set. -/
theorem goodFamily_waitTime_compact {c : Constants} {C : Chart c} {e : Canonical.Evolution C}
    {D : Set History} (hD : Canonical.GoodFamily e D) (i : ℕ) :
    IsCompact ((fun d => waitTime d i) '' D) := by
  rcases hD with hD | ⟨d, _, rfl⟩
  · obtain ⟨n, S, hS, rfl⟩ := hD.1
    rw [image_image]
    by_cases hi : i < n
    · have he : (fun a : Fin n → Label × ℝ => waitTime (List.ofFn a) i) = fun a => (a ⟨i, hi⟩).2 := by
        funext a
        simp [waitTime, hi]
      rw [he]
      exact hS.image (continuous_snd.comp (continuous_apply _))
    · have he : (fun a : Fin n → Label × ℝ => waitTime (List.ofFn a) i) = fun _ => (0 : ℝ) := by
        funext a
        simp [waitTime, hi]
      rw [he]
      exact hS.image continuous_const
  · simp only [image_singleton]
    exact isCompact_singleton

private def readingMargin (q : ℝ × ℝ) : ℝ :=
  min (q.1 - min 0 q.2) (max 0 q.2 - q.1)

private theorem readingMargin_continuous : Continuous readingMargin :=
  (continuous_fst.sub (continuous_const.min continuous_snd)).min
    ((continuous_const.max continuous_snd).sub continuous_fst)

/-- A common positive radius keeps every closed-ball offset inside every applicable signed wait. -/
theorem goodFamily_inside_offset_buffer {c : Constants} {C : Chart c} {e : Canonical.Evolution C}
    {D : Set History} (hD : Canonical.GoodFamily e D) {i : ℕ} {K : Set Four} (hK : Inside D i K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ d ∈ D, ∀ p ∈ K, ∀ z : Four, ‖z‖ ≤ ρ → (p + z).1 ∈ interior d i := by
  let S := (Prod.fst '' K) ×ˢ ((fun d => waitTime d i) '' D)
  have hS : IsCompact S := (hK.1.image continuous_fst).prod (goodFamily_waitTime_compact hD i)
  have hpos : ∀ q ∈ S, 0 < readingMargin q := by
    rintro ⟨t, T⟩ ⟨ht, ⟨d, hd, rfl⟩⟩
    have hp := (hK.2 d hd).2 ht
    change min 0 (waitTime d i) < t ∧ t < max 0 (waitTime d i) at hp
    exact lt_min (sub_pos.mpr hp.1) (sub_pos.mpr hp.2)
  obtain ⟨δ, hδ, hmargin⟩ := hS.exists_forall_le' readingMargin_continuous.continuousOn hpos
  refine ⟨δ / 2, by positivity, ?_⟩
  intro d hd p hp z hz
  have hlower : δ ≤ readingMargin (p.1, waitTime d i) :=
    hmargin _ ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hd⟩
  have hleft : δ ≤ p.1 - min 0 (waitTime d i) := hlower.trans (min_le_left _ _)
  have hright : δ ≤ max 0 (waitTime d i) - p.1 := hlower.trans (min_le_right _ _)
  have hz' : |z.1| ≤ δ / 2 := (norm_fst_le z).trans hz
  obtain ⟨hlo, hhi⟩ := abs_le.mp hz'
  change min 0 (waitTime d i) < p.1 + z.1 ∧ p.1 + z.1 < max 0 (waitTime d i)
  exact ⟨by linarith, by linarith⟩

/-- Every sufficiently small positive quadrature radius shares the same interior date margin. -/
theorem goodFamily_inside_quadrature_nodes {c : Constants} {C : Chart c} {e : Canonical.Evolution C}
    {D : Set History} (hD : Canonical.GoodFamily e D) {i : ℕ} {K : Set Four} (hK : Inside D i K) :
    ∃ R : ℝ, 0 < R ∧ ∀ {ρ : ℝ}, ρ ≤ R → ∀ {A : ∀ n, Sampling n}, Quadrature ρ A →
      ∀ d ∈ D, ∀ p ∈ K, ∀ n (j : Fin (A n).count), (p + (A n).offset j).1 ∈ interior d i := by
  obtain ⟨R, hR, hbuffer⟩ := goodFamily_inside_offset_buffer hD hK
  exact ⟨R, hR, fun {_} hρ {_} hA d hd p hp n j => hbuffer d hd p hp _ ((hA.1 n j).trans hρ)⟩

theorem goodFamily_inside_eventually_quadrature_nodes {c : Constants} {C : Chart c}
    {e : Canonical.Evolution C} {D : Set History} (hD : Canonical.GoodFamily e D)
    {i : ℕ} {K : Set Four} (hK : Inside D i K) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ A : ∀ n, Sampling n, Quadrature ρ A →
      ∀ d ∈ D, ∀ p ∈ K, ∀ n (j : Fin (A n).count), (p + (A n).offset j).1 ∈ interior d i := by
  obtain ⟨R, hR, hnodes⟩ := goodFamily_inside_quadrature_nodes hD hK
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Iio R := nhdsWithin_le_nhds (Iio_mem_nhds hR)
  filter_upwards [hρ] with ρ hρ A hA
  exact hnodes (mem_Iio.mp hρ).le hA

end QG.Scalar.Fields
