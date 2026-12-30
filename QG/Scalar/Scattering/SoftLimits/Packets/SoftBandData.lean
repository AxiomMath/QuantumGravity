import QG.Canonical.Scattering
import QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates

/-! Compactness and nondegeneracy of the hard-pair soft observation band. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel

/-- The observation band is compact and has uniform positive leg size,
future hard-pair totals, and a uniform finite total-energy ceiling. -/
theorem softBand_data {U V : Set (Shell 2)} (hUV : Hard U V)
    {r R : ℝ} (hr : 0 < r) :
    let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    IsCompact P ∧
      (∃ δ > (0 : ℝ), ∀ k ∈ P, ∀ j, δ ≤ ‖k j‖) ∧
      (∀ k ∈ P, total (firstTwo k) ∈ futureCone ∧ k 2 ≠ 0) ∧
      (∃ C > (0 : ℝ), ∀ k ∈ P, (total k).1 ≤ C) := by
  let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
  change IsCompact P ∧
    (∃ δ > (0 : ℝ), ∀ k ∈ P, ∀ j, δ ≤ ‖k j‖) ∧
    (∀ k ∈ P, total (firstTwo k) ∈ futureCone ∧ k 2 ≠ 0) ∧
    (∃ C > (0 : ℝ), ∀ k ∈ P, (total k).1 ≤ C)
  have hV := hUV.2.1
  obtain ⟨d, hd, _, hhard, _⟩ := hUV.2.2
  let A := {q : Space3 | ‖q‖ ∈ Icc r R}
  have hA : IsCompact A := by
    have heq : A = Metric.closedBall (0 : Space3) R ∩ {q : Space3 | r ≤ ‖q‖} := by
      ext q
      simp [A, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [heq]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  let join (x : Shell 2 × Space3) : Shell 3 := Fin.snoc x.1 x.2
  have hjoin : Continuous join := by
    apply continuous_pi
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [join, Fin.snoc_last] using
        (continuous_snd : Continuous (Prod.snd : Shell 2 × Space3 → Space3))
    · simpa only [join, Fin.snoc_castSucc, Function.comp_def] using
        (continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : Shell 2 × Space3 → Shell 2))
  have hfirst (k : Shell 3) (i : Fin 2) : firstTwo k i = k i.castSucc := by
    fin_cases i <;> rfl
  have hsplit : P = join '' (V ×ˢ A) := by
    ext k
    constructor
    · intro hk
      refine ⟨(firstTwo k, k 2), hk, ?_⟩
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact Fin.snoc_last _ _
      · simpa only [join, Fin.snoc_castSucc] using hfirst k i
    · rintro ⟨⟨q, l⟩, hmem, rfl⟩
      have hq : firstTwo (join (q, l)) = q := funext fun i => by
        rw [hfirst]
        exact Fin.snoc_castSucc _ _ _
      have hl : join (q, l) 2 = l := Fin.snoc_last _ _
      change firstTwo (join (q, l)) ∈ V ∧ ‖join (q, l) 2‖ ∈ Icc r R
      rw [hq, hl]
      exact hmem
  have hP : IsCompact P := hsplit ▸ (hV.prod hA).image hjoin
  refine ⟨hP, ⟨min d r, lt_min hd hr, ?_⟩, ?_, ?_⟩
  · intro k hk j
    refine Fin.lastCases ((min_le_right d r).trans hk.2.1) (fun i => ?_) j
    rw [← hfirst k i]
    exact (min_le_left d r).trans ((hhard _ hk.1).1 i)
  · intro k hk
    have hkv := hhard (firstTwo k) hk.1
    have hm : massShell (firstTwo k) :=
      ⟨fun i => norm_ne_zero_iff.mp (hd.trans_le (hkv.1 i)).ne', hd.trans_le hkv.2⟩
    exact ⟨future_total_of_massShell hm, norm_ne_zero_iff.mp (hr.trans_le hk.2.1).ne'⟩
  · have hEnergy : Continuous (fun k : Shell 3 => (total k).1) := by
      unfold total nullVec
      fun_prop
    obtain ⟨E, hE⟩ := hP.bddAbove_image hEnergy.continuousOn
    exact ⟨max E 1, zero_lt_one.trans_le (le_max_right _ _),
      fun k hk => (hE (mem_image_of_mem _ hk)).trans (le_max_left E 1)⟩

end QG.Scalar.Scattering
