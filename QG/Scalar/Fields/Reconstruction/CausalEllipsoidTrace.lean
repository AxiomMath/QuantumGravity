import QG.Scalar.Fields.Reconstruction.CausalTrace
import QG.Scalar.Fields.Slices.ADMSystemEnergy

/-! Closing the thickened local ellipsoid before taking a backward step. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields
open ScalarModel

private theorem source_or_slice_in_closed_ellipsoid {K : Set Four} (hK : IsClosed K)
    {S : Set Space3} (hS : IsClosed S)
    {T : Space3 →L[ℝ] Space3} {w y : Space3} {a b κ Δ : ℝ} (hΔ : 0 < Δ)
    (hκ : 0 < κ) (hT : ∀ z, κ * ‖z‖ ≤ ‖T z‖)
    (hδ : ∀ δ ∈ Ioc (0 : ℝ) Δ, ∃ q : Four, q.1 ∈ Icc a b ∧
      (q ∈ K ∨ (q.1 = a ∧ q.2 ∈ S)) ∧
      ‖waveEllipsoidOffset T w y b q‖ < δ + (b-q.1)) :
    ∃ q : Four, q.1 ∈ Icc a b ∧
      (q ∈ K ∨ (q.1 = a ∧ q.2 ∈ S)) ∧ ‖waveEllipsoidOffset T w y b q‖ ≤ b-q.1 := by
  let R := (Δ + (b-a))/κ + (b-a)*‖w‖
  let box := Icc a b ×ˢ Metric.closedBall y R
  let Z : Set Four := box ∩ (K ∪ ({a} ×ˢ S))
  have hZ : IsCompact Z :=
    (isCompact_Icc.prod (isCompact_closedBall y R)).inter_right
      (hK.union (isClosed_singleton.prod hS))
  let D (q : Four) := ‖waveEllipsoidOffset T w y b q‖ - (b-q.1)
  have hD : Continuous D := by unfold D waveEllipsoidOffset; fun_prop
  have hbound {δ : ℝ} (hδ₁ : δ ≤ Δ) {q : Four} (hq : q.1 ∈ Icc a b)
      (hbox : ‖waveEllipsoidOffset T w y b q‖ < δ + (b-q.1)) : q ∈ box := by
    have hdt : 0 ≤ b-q.1 := sub_nonneg.mpr hq.2
    have huv : ‖q.2-y + (b-q.1) • w‖ ≤ (Δ+(b-a))/κ := by
      apply (le_div_iff₀ hκ).mpr
      rw [mul_comm]
      exact (hT _).trans (by unfold waveEllipsoidOffset at hbox; linarith [hq.1])
    refine ⟨hq, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hnorm := norm_sub_le (q.2-y + (b-q.1) • w) ((b-q.1) • w)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt] at hnorm
    have hcoef := mul_le_mul_of_nonneg_right (sub_le_sub_left hq.1 b) (norm_nonneg w)
    exact hnorm.trans (add_le_add huv hcoef)
  have hZδ (δ : ℝ) (hδ' : δ ∈ Ioc (0 : ℝ) Δ) : ∃ q ∈ Z, D q < δ := by
    obtain ⟨q, hq, hsource, he⟩ := hδ δ hδ'
    have hsource' : q ∈ K ∪ ({a} ×ˢ S) := hsource
    exact ⟨q, ⟨hbound hδ'.2 hq he, hsource'⟩, by dsimp [D]; linarith⟩
  obtain ⟨q, hq, hmin⟩ := hZ.exists_isMinOn (by
    obtain ⟨q, hq, _⟩ := hZδ Δ ⟨hΔ, le_rfl⟩
    exact ⟨q, hq⟩) hD.continuousOn
  refine ⟨q, hq.1.1, hq.2, ?_⟩
  by_contra! hpos
  have hDpos : 0 < D q := sub_pos.mpr hpos
  let δ := min Δ (D q / 2)
  obtain ⟨r, hr, hrδ⟩ := hZδ δ ⟨lt_min hΔ (half_pos hDpos), min_le_left _ _⟩
  have hqr : D q ≤ D r := hmin hr
  have hdq : δ ≤ D q / 2 := min_le_right _ _
  linarith

/-- A final-slice support point has either a source point or a support point
on the earlier slice in the closed enclosing cone. The initial support is
the topological support in the spatial slice. -/
theorem adm_wave_system_source_or_slice_in_closed_ellipsoid
    {ι : Type*} [Fintype ι] {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {U : Four → ι → ADMFirstOrderState} {K : Set Four} (hK : IsClosed K)
    (T : Space3 →L[ℝ] Space3) (w y : Space3) {a b C κ Δ : ℝ}
    (hab : a ≤ b) (hΔ : 0 < Δ) (hκ : 0 < κ) (hT : ∀ z, κ * ‖z‖ ≤ ‖T z‖)
    (hh : ∀ t ∈ Icc a b, ∀ x, (h (t,x)).PosDef)
    (hN : ∀ t ∈ Ico a b, ∀ x, 0 ≤ N (t,x))
    (henclose : ∀ t ∈ Ico a b, ∀ x, ‖waveEllipsoidOffset T w y b (t,x)‖ < Δ + (b-t) →
      ∀ v : Space3, (fun k => v k) ∈ admVelocities (h (t,x)) (N (t,x)) (V (t,x)) →
        ‖T (v-w)‖ ≤ 1)
    (hLive : y ∈ tsupport (fun x => U (b,x))) :
    let E : Function4 := fun p => admWaveSystemEnergy (h p) (U p)
    let F : Axis → Function4 := fun k p => admWaveSystemFlux (h p) (N p) (V p) (U p) k
    ContDiff ℝ 1 E → (∀ k, ContDiff ℝ 1 (F k)) →
    (∀ t ∈ Ico a b, ∀ x, (t,x) ∉ K →
      d4 E 0 (t,x) + ∑ k, partialD (fun z => F k (t,z)) k x ≤ C * E (t,x)) →
    ∃ q : Four, q.1 ∈ Icc a b ∧
      (q ∈ K ∨ (q.1 = a ∧ q.2 ∈ tsupport (fun x => U (a,x)))) ∧
      ‖waveEllipsoidOffset T w y b q‖ ≤ b-q.1 := by
  intro E F hE hF hbulk
  apply source_or_slice_in_closed_ellipsoid hK (isClosed_tsupport _) hΔ hκ hT
  intro δ hδ
  by_contra! hnone
  have hinit (x : Space3) (hx : ‖waveEllipsoidOffset T w y b (a,x)‖ < δ + (b-a)) :
      U (a,x) = 0 := by
    by_contra hne
    exact (not_le.mpr hx)
      (hnone (a,x) (left_mem_Icc.mpr hab) (Or.inr ⟨rfl, subset_tsupport _ hne⟩))
  have hzero := adm_wave_system_vanishes_in_ellipsoid T w y hab hδ.1 hκ hT hh hN hinit
    (fun t ht x hx => henclose t ht x (hx.trans_le (by linarith [hδ.2])))
    hE hF (fun t ht x hx => hbulk t ht x (by
      intro hmem
      exact (not_le.mpr hx) (hnone (t,x) (Ico_subset_Icc_self ht) (Or.inl hmem))))
  let B := {x | ‖waveEllipsoidOffset T w y b (b,x)‖ < δ + (b-b)}
  have hB : IsOpen B := by
    apply isOpen_lt _ continuous_const
    unfold waveEllipsoidOffset
    fun_prop
  have hy : y ∈ B := by simp [B, waveEllipsoidOffset, hδ.1]
  obtain ⟨x, hx, hxs⟩ := (mem_closure_iff_nhds.mp hLive) B (hB.mem_nhds hy)
  exact hxs (hzero b (right_mem_Icc.mpr hab) x hx)

/-- Local ellipsoid certificates with a uniform backward step supply the
vanishing oracle and hence exact retarded support. Only the enclosing
ellipsoid and the cone error on its radial segments depend on the mesh. -/
theorem adm_wave_system_reaches_from_source
    {ι : Type*} [Fintype ι] {g : Metric4} {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {U : Four → ι → ADMFirstOrderState} {K : Set Four} {J : Set ℝ} (hK : IsClosed K)
    {a b ρ κ L C : ℝ} {y : Space3} {p : Four}
    (hab : a ≤ b) (hρ : 0 < ρ) (hκ : 0 < κ) (hL : 0 ≤ L) (hJ : Icc a (b+ρ) ⊆ J)
    (hroom : ∀ d ∈ Icc 0 ρ, Reaches g J (b+d,y) p)
    (hh : ∀ t ∈ Icc a b, ∀ x, (h (t,x)).PosDef)
    (hN : ∀ t ∈ Icc a b, ∀ x, 0 ≤ N (t,x))
    (hinit : ∀ x, U (a,x) = 0)
    (hLive : y ∈ tsupport (fun x => U (b,x)))
    (hfamily : ∀ err > (0 : ℝ), ∃ step > (0 : ℝ), ∀ z : Four,
      z.1 ∈ Icc a b →
      let last := max a (z.1-step)
      ∃ T : Space3 →L[ℝ] Space3, ∃ w : Space3, ∃ k > (0 : ℝ), ∃ Δ > (0 : ℝ),
        (∀ u, k * ‖u‖ ≤ ‖T u‖) ∧
        (∀ t ∈ Ico last z.1, ∀ x,
          ‖waveEllipsoidOffset T w z.2 z.1 (t,x)‖ < Δ + (z.1-t) →
          ∀ v : Space3, (fun k => v k) ∈ admVelocities (h (t,x)) (N (t,x)) (V (t,x)) →
            ‖T (v-w)‖ ≤ 1) ∧
        ∀ q : Four, q.1 ∈ Ico last z.1 →
          ‖waveEllipsoidOffset T w z.2 z.1 q‖ ≤ z.1-q.1 →
          approxCausalAffineEdge g a b ρ κ L err q z) :
    let E : Function4 := fun p => admWaveSystemEnergy (h p) (U p)
    let F : Axis → Function4 := fun k p => admWaveSystemFlux (h p) (N p) (V p) (U p) k
    ContDiff ℝ 1 E → (∀ k, ContDiff ℝ 1 (F k)) →
    (∀ t ∈ Ico a b, ∀ x, (t,x) ∉ K →
      d4 E 0 (t,x) + ∑ k, partialD (fun z => F k (t,z)) k x ≤ C * E (t,x)) →
    ∃ q ∈ K, Reaches g J q p := by
  intro E F hE hF hbulk
  let Live : Set Four := {z | z.2 ∈ tsupport (fun x => U (z.1,x))}
  apply reaches_of_affine_vanishing_oracle (live := Live) hab hρ hκ hL hJ hroom hLive
  intro err herr
  obtain ⟨step, hstep, hG⟩ := hfamily err herr
  refine ⟨step, hstep, ?_⟩
  intro z hz hzl
  let last := max a (z.1-step)
  have hlast : last ≤ z.1 := max_le hz.1 (sub_le_self _ hstep.le)
  have hsub : Icc last z.1 ⊆ Icc a b := Icc_subset_Icc (le_max_left ..) hz.2
  have hsub' : Ico last z.1 ⊆ Ico a b := Ico_subset_Ico (le_max_left ..) hz.2
  obtain ⟨T, w, k, hk, Δ, hΔ, hT, henc, hedge⟩ := hG z hz
  obtain ⟨q, hq, hqcase, hqd⟩ := adm_wave_system_source_or_slice_in_closed_ellipsoid hK T w z.2
    hlast hΔ hk hT (fun t ht => hh t (hsub ht))
    (fun t ht => hN t (hsub (Ico_subset_Icc_self ht))) henc hzl hE hF
    (fun t ht => hbulk t (hsub' ht))
  rcases eq_or_lt_of_le hq.2 with ht | ht
  · have hzero : ‖T (q.2 - z.2)‖ ≤ 0 := by
      simpa [waveEllipsoidOffset, ht] using hqd
    have hxs : q.2 = z.2 := by
      have hp := (hT (q.2-z.2)).trans hzero
      have hnorm : ‖q.2-z.2‖ ≤ 0 := nonpos_of_mul_nonpos_right hp hk
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
    have heq : q = z := Prod.ext ht hxs
    rcases hqcase with hqK | ⟨ht₀, hqs⟩
    · exact Or.inl (heq ▸ hqK)
    · have hza : z.1 = a := by
        have h := ht.symm.trans ht₀
        change z.1 = max a (z.1-step) at h
        rcases max_cases a (z.1-step) with hn | hn
        · exact h.trans hn.1
        · linarith only [h.trans hn.1, hstep]
      have hz0 : (fun x => U (z.1,x)) = 0 := by funext x; rw [hza]; exact hinit x
      have hh0 : z.2 ∈ tsupport (fun x => U (z.1,x)) := hzl
      simp [hz0] at hh0
  · refine Or.inr ⟨q, hedge q ⟨hq.1, ht⟩ hqd, ?_⟩
    rcases hqcase with hqK | ⟨ht₀, hqs⟩
    · exact Or.inl hqK
    · have hqa : q.1 ≠ a := by
        intro he
        have hu : (fun x => U (q.1,x)) = 0 := by funext x; rw [he]; exact hinit x
        have hs' : q.2 ∈ tsupport (fun x => U (q.1,x)) := by rw [ht₀]; exact hqs
        simp [hu] at hs'
      have hqt : q.1 ≤ z.1 - step := by
        change q.1 = max a (z.1-step) at ht₀
        rcases max_cases a (z.1-step) with hn | hn
        · exact (hqa (ht₀.trans hn.1)).elim
        · exact (ht₀.trans hn.1).le
      exact Or.inr ⟨by
        change q.2 ∈ tsupport (fun x => U (q.1,x))
        rw [ht₀]
        exact hqs, hqt⟩


/-- The scalar instance of the closed ellipsoid source or slice step. -/
theorem adm_wave_source_or_slice_in_closed_ellipsoid
    {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {U : Four → ADMFirstOrderState} {K : Set Four} (hK : IsClosed K)
    (T : Space3 →L[ℝ] Space3) (w y : Space3) {a b C κ Δ : ℝ}
    (hab : a ≤ b) (hΔ : 0 < Δ) (hκ : 0 < κ) (hT : ∀ z, κ * ‖z‖ ≤ ‖T z‖)
    (hh : ∀ t ∈ Icc a b, ∀ x, (h (t,x)).PosDef)
    (hN : ∀ t ∈ Ico a b, ∀ x, 0 ≤ N (t,x))
    (henclose : ∀ t ∈ Ico a b, ∀ x, ‖waveEllipsoidOffset T w y b (t,x)‖ < Δ + (b-t) →
      ∀ v : Space3, (fun k => v k) ∈ admVelocities (h (t,x)) (N (t,x)) (V (t,x)) →
        ‖T (v-w)‖ ≤ 1)
    (hLive : y ∈ tsupport (fun x => U (b,x))) :
    let E : Function4 := fun p => admWaveEnergyPair (h p) (U p) (U p)
    let F : Axis → Function4 := fun k p => admWaveFlux (h p) (N p) (V p) (U p) k
    ContDiff ℝ 1 E → (∀ k, ContDiff ℝ 1 (F k)) →
    (∀ t ∈ Ico a b, ∀ x, (t,x) ∉ K →
      d4 E 0 (t,x) + ∑ k, partialD (fun z => F k (t,z)) k x ≤ C * E (t,x)) →
    ∃ q : Four, q.1 ∈ Icc a b ∧
      (q ∈ K ∨ (q.1 = a ∧ q.2 ∈ tsupport (fun x => U (a,x)))) ∧
      ‖waveEllipsoidOffset T w y b q‖ ≤ b-q.1 := by
  intro E F hE hF hbulk
  let U' (p : Four) (_ : Unit) := U p
  have he (t : ℝ) : tsupport (fun x => U' (t,x)) = tsupport (fun x => U (t,x)) := by
    apply congrArg closure
    ext x
    simp only [Function.mem_support]
    exact not_congr ⟨fun h => congrFun h (), fun h => by funext i; exact h⟩
  have hLive' : y ∈ tsupport (fun x => U' (b,x)) := (he b).symm ▸ hLive
  have h := adm_wave_system_source_or_slice_in_closed_ellipsoid (C := C) hK T w y
    hab hΔ hκ hT hh hN henclose hLive'
  simp only [admWaveSystemEnergy, admWaveSystemFlux, Fintype.sum_unique, U', he] at h
  exact h hE hF hbulk

/-- The scalar instance of the ADM source trace. -/
theorem adm_wave_reaches_from_source
    {g : Metric4} {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {U : Four → ADMFirstOrderState} {K : Set Four} {J : Set ℝ} (hK : IsClosed K)
    {a b ρ κ L C : ℝ} {y : Space3} {p : Four}
    (hab : a ≤ b) (hρ : 0 < ρ) (hκ : 0 < κ) (hL : 0 ≤ L) (hJ : Icc a (b+ρ) ⊆ J)
    (hroom : ∀ d ∈ Icc 0 ρ, Reaches g J (b+d,y) p)
    (hh : ∀ t ∈ Icc a b, ∀ x, (h (t,x)).PosDef)
    (hN : ∀ t ∈ Icc a b, ∀ x, 0 ≤ N (t,x))
    (hinit : ∀ x, U (a,x) = 0)
    (hLive : y ∈ tsupport (fun x => U (b,x)))
    (hfamily : ∀ err > (0 : ℝ), ∃ step > (0 : ℝ), ∀ z : Four,
      z.1 ∈ Icc a b →
      let last := max a (z.1-step)
      ∃ T : Space3 →L[ℝ] Space3, ∃ w : Space3, ∃ k > (0 : ℝ), ∃ Δ > (0 : ℝ),
        (∀ u, k * ‖u‖ ≤ ‖T u‖) ∧
        (∀ t ∈ Ico last z.1, ∀ x,
          ‖waveEllipsoidOffset T w z.2 z.1 (t,x)‖ < Δ + (z.1-t) →
          ∀ v : Space3, (fun k => v k) ∈ admVelocities (h (t,x)) (N (t,x)) (V (t,x)) →
            ‖T (v-w)‖ ≤ 1) ∧
        ∀ q : Four, q.1 ∈ Ico last z.1 →
          ‖waveEllipsoidOffset T w z.2 z.1 q‖ ≤ z.1-q.1 →
          approxCausalAffineEdge g a b ρ κ L err q z) :
    let E : Function4 := fun p => admWaveEnergyPair (h p) (U p) (U p)
    let F : Axis → Function4 := fun k p => admWaveFlux (h p) (N p) (V p) (U p) k
    ContDiff ℝ 1 E → (∀ k, ContDiff ℝ 1 (F k)) →
    (∀ t ∈ Ico a b, ∀ x, (t,x) ∉ K →
      d4 E 0 (t,x) + ∑ k, partialD (fun z => F k (t,z)) k x ≤ C * E (t,x)) →
    ∃ q ∈ K, Reaches g J q p := by
  intro E F hE hF hbulk
  let U' (p : Four) (_ : Unit) := U p
  have he : tsupport (fun x => U' (b,x)) = tsupport (fun x => U (b,x)) := by
    apply congrArg closure
    ext x
    simp only [Function.mem_support]
    exact not_congr ⟨fun h => congrFun h (), fun h => by funext i; exact h⟩
  have hLive' : y ∈ tsupport (fun x => U' (b,x)) := he.symm ▸ hLive
  have h := adm_wave_system_reaches_from_source (C := C) hK hab hρ hκ hL hJ hroom hh hN
    (fun x => funext fun i => hinit x) hLive' hfamily
  simp only [admWaveSystemEnergy, admWaveSystemFlux, Fintype.sum_unique, U'] at h
  exact h hE hF hbulk

end QG.Scalar.Fields
