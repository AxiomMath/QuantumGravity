import QG.Boson.Completion
import QG.Boson.Diagonal
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSpectralParts
import QG.Recognition.Additivity
import Mathlib.MeasureTheory.Function.Floor

/-! A uniform spectral ray bound is unchanged by an additive spectator
observable whose projections commute with the two outer operators. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private def spectatorRounded (A B : ShellObservable ℝ) (δ : ℝ) : ShellObservable ℝ where
  value n k := A.value n k + (⌊B.value n k / δ⌋ : ℤ) * δ
  measurable n := (A.measurable n).add <|
    (measurable_of_countable (fun i : ℤ => (i : ℝ) * δ)).comp
      (Int.measurable_floor.comp ((B.measurable n).div_const δ))
  perm n σ k := by rw [A.perm, B.perm]

private theorem spectatorRound_bounds {A B C : ShellObservable ℝ}
    (hadd : ∀ n k, C.value n k = A.value n k + B.value n k)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (k : Shell n) :
    (spectatorRounded A B δ).value n k ≤ C.value n k ∧
      C.value n k < (spectatorRounded A B δ).value n k + δ := by
  have hlo := (le_div_iff₀ hδ).mp (Int.floor_le (B.value n k / δ))
  have hhi := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (B.value n k / δ))
  simp only [spectatorRounded, hadd]
  constructor <;> linarith

private theorem spectator_events_commute (A B : ShellObservable ℝ)
    {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    Commute ((A.spectral completedSectors).P U) ((B.spectral completedSectors).P V) := by
  show (A.spectral completedSectors).P U * (B.spectral completedSectors).P V =
    (B.spectral completedSectors).P V * (A.spectral completedSectors).P U
  ext v
  simp only [mul_apply_eq_comp]
  apply completedSectors.ext
  intro n
  filter_upwards [A.spectral_event completedSectors U hU n ((B.spectral completedSectors).P V v),
    B.spectral_event completedSectors V hV n v,
    B.spectral_event completedSectors V hV n ((A.spectral completedSectors).P U v),
    A.spectral_event completedSectors U hU n v] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  split <;> split <;> rfl

private theorem spectator_round_norm {A B : ShellObservable ℝ}
    {X Y : Op completedHilbert}
    (hX : ∀ U, MeasurableSet U → Commute X ((B.spectral completedSectors).P U))
    (hY : ∀ U, MeasurableSet U → Commute Y ((B.spectral completedSectors).P U))
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ t : ℝ, ‖X * (A.spectral completedSectors).P (Iic t) * Y‖ ≤ ε)
    (δ s : ℝ) (v : completedHilbert.E) :
    ‖(X * ((spectatorRounded A B δ).spectral completedSectors).P (Iic s) * Y) v‖ ≤ ε * ‖v‖ := by
  let e : ℕ ≃ ℤ := (Denumerable.eqv ℤ).symm
  let J (j : ℕ) : Set ℝ := (fun b : ℝ => ⌊b / δ⌋) ⁻¹' {e j}
  let E := B.spectral completedSectors
  let Q (j : ℕ) : Op completedHilbert := E.P (J j)
  let D := spectatorRounded A B δ
  let P := (D.spectral completedSectors).P (Iic s)
  let PA (t : ℝ) := (A.spectral completedSectors).P (Iic t)
  let t (j : ℕ) : ℝ := s - (e j : ℝ) * δ
  let R := X * P * Y
  have hJ (j : ℕ) : MeasurableSet (J j) :=
    (Int.measurable_floor.comp (measurable_id.div_const δ)) (measurableSet_singleton _)
  have hDisjoint : Pairwise fun i j => Disjoint (J i) (J j) := by
    intro i j hij
    exact (disjoint_singleton.mpr (e.injective.ne hij)).preimage _
  have hCover : (⋃ j, J j) = univ := by
    apply eq_univ_of_forall
    intro b
    exact mem_iUnion.mpr ⟨e.symm ⌊b / δ⌋, e.apply_symm_apply _ |>.symm⟩
  have hBin (j : ℕ) : P * Q j = PA (t j) * Q j := by
    ext u
    change P (Q j u) = PA (t j) (Q j u)
    apply completedSectors.ext
    intro n
    filter_upwards [D.spectral_event completedSectors (Iic s) measurableSet_Iic n (Q j u),
      A.spectral_event completedSectors (Iic (t j)) measurableSet_Iic n (Q j u),
      B.spectral_event completedSectors (J j) (hJ j) n u] with k hD hA hB
    by_cases hk : B.value n k ∈ J j
    · have he : ⌊B.value n k / δ⌋ = e j := hk
      have hevent : D.value n k ∈ Iic s ↔ A.value n k ∈ Iic (t j) := by
        simp only [D, spectatorRounded, mem_Iic, he, t, le_sub_iff_add_le]
      rw [hD, hA, hevent]
    · rw [hD, hA, show completedSectors.wave n (Q j u) k = 0 from
        hB.trans (ite_eq_right hk)]
      simp
  change ‖R v‖ ≤ ε * ‖v‖
  refine broad_spectral_parts E J hJ hDisjoint R v hε (fun j => ?_) ?_
  · have hPX : Commute P (Q j) := spectator_events_commute D B measurableSet_Iic (hJ j)
    have hYQ : Commute Y (Q j) := hY _ (hJ j)
    have hRQ : Commute R (Q j) := ((hX _ (hJ j)).mul_left hPX).mul_left hYQ
    have hQ : Q j * Q j = Q j := by
      change E.P (J j) * E.P (J j) = E.P (J j)
      rw [← E.inter _ _ (hJ j) (hJ j), inter_self]
    have hFix : Q j * (R * Q j) = R * Q j := by
      rw [← mul_assoc, ← hRQ.eq, mul_assoc, hQ]
    have hRead : R * Q j = (X * PA (t j) * Y) * Q j := by
      calc
        R * Q j = (X * (P * Q j)) * Y := by
          simp only [R, mul_assoc, hYQ.eq]
        _ = (X * (PA (t j) * Q j)) * Y := by rw [hBin]
        _ = (X * PA (t j) * Y) * Q j := by
          simp only [mul_assoc, hYQ.eq]
    refine ⟨DFunLike.congr_fun hFix v, ?_⟩
    change ‖(R * Q j) v‖ ≤ ε * ‖Q j v‖
    rw [hRead]
    exact (X * PA (t j) * Y).le_of_opNorm_le (h (t j)) (Q j v)
  · rw [hCover, compl_univ, (lawZero E MeasurableSet.empty v).mp measure_empty, map_zero]

private theorem spectator_round_error {A B C : ShellObservable ℝ}
    (hadd : ∀ n k, C.value n k = A.value n k + B.value n k)
    {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (v : completedHilbert.E) :
    ‖((spectatorRounded A B δ).spectral completedSectors).P (Iic s) v -
      (C.spectral completedSectors).P (Iic s) v‖ ≤
        ‖(C.spectral completedSectors).P (Ioc s (s + δ)) v‖ := by
  let D := spectatorRounded A B δ
  let P := (D.spectral completedSectors).P (Iic s)
  let T := (C.spectral completedSectors).P (Iic s)
  let U := (C.spectral completedSectors).P (Ioc s (s + δ))
  have hEq : P v = T v + P (U v) := by
    apply completedSectors.ext
    intro n
    filter_upwards [D.spectral_event completedSectors (Iic s) measurableSet_Iic n v,
      C.spectral_event completedSectors (Iic s) measurableSet_Iic n v,
      C.spectral_event completedSectors (Ioc s (s + δ)) measurableSet_Ioc n v,
      D.spectral_event completedSectors (Iic s) measurableSet_Iic n (U v),
      completedSectors.wave_add n (T v) (P (U v))] with k hP hT hU hPU hAdd
    rw [hP, hAdd, Pi.add_apply, hT, hPU, hU]
    have hb := spectatorRound_bounds hadd hδ n k
    by_cases hc : C.value n k ≤ s
    · have hd : D.value n k ≤ s := hb.1.trans hc
      have hu : C.value n k ∉ Ioc s (s + δ) := fun hh => (not_lt_of_ge hc) hh.1
      simp only [mem_Iic, hc, hd, hu, ite_true, ite_false, add_zero]
    · by_cases hd : D.value n k ≤ s
      · have hu : C.value n k ∈ Ioc s (s + δ) :=
          ⟨lt_of_not_ge hc, hb.2.le.trans (add_le_add_left hd δ)⟩
        simp only [mem_Iic, hc, hd, hu, ite_true, ite_false, zero_add]
      · simp only [mem_Iic, hc, hd, ite_false, add_zero]
  change ‖P v - T v‖ ≤ ‖U v‖
  rw [hEq, add_sub_cancel_left]
  exact (fromSpectral (D.spectral completedSectors)).contract measurableSet_Iic (U v)

private def spectatorWidth (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹

private theorem spectatorWidth_pos (m : ℕ) : 0 < spectatorWidth m := by
  unfold spectatorWidth
  positivity

private theorem spectator_window_tendsto (E : Spectrum completedHilbert)
    (s : ℝ) (v : completedHilbert.E) :
    Tendsto (fun m => ‖E.P (Ioc s (s + spectatorWidth m)) v‖) atTop (𝓝 0) := by
  let U (m : ℕ) : Set ℝ := Ioc s (s + spectatorWidth m)
  let μ := E.law v
  let := E.finite v
  have hWidth : Tendsto spectatorWidth atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hUpper : Tendsto (fun m => s + spectatorWidth m) atTop (𝓝 s) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := s)).add hWidth
  have hAnti : Antitone U := by
    intro i j hij
    apply Ioc_subset_Ioc_right
    apply add_le_add_right
    exact inv_anti₀ (by positivity) (add_le_add_left (by exact_mod_cast hij) (1 : ℝ))
  have hInter : (⋂ m, U m) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hmem (m : ℕ) : a ∈ U m := mem_iInter.mp ha m
    have hle : a ≤ s := ge_of_tendsto' hUpper fun m => (hmem m).2
    exact (not_lt_of_ge hle) (hmem 0).1
  have hmass : Tendsto (fun m => μ (U m)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := μ) (fun m =>
      (measurableSet_Ioc : MeasurableSet (U m)).nullMeasurableSet) hAnti
      ⟨0, measure_ne_top μ _⟩
    change Tendsto (fun m => μ (U m)) atTop (𝓝 (μ (⋂ m, U m))) at ht
    rwa [hInter, measure_empty] at ht
  have hreal : Tendsto (fun m => (E.law v).real (U m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def, μ] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmass
  have hSq : Tendsto (fun m => ‖E.P (U m) v‖ ^ 2) atTop (𝓝 0) := by
    have hs (m : ℕ) := E.mass v (U m) measurableSet_Ioc
    simpa only [hs] using hreal
  simpa only [U, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hSq.sqrt

/-- A bound uniform over inside rays holds for the ray of the sum with
any additive spectator preserved by both outer operators. -/
theorem broad_spectator_ray {A B C : ShellObservable ℝ}
    (hadd : ∀ n k, C.value n k = A.value n k + B.value n k) {X Y : Op completedHilbert}
    (hX : ∀ U, MeasurableSet U → Commute X ((B.spectral completedSectors).P U))
    (hY : ∀ U, MeasurableSet U → Commute Y ((B.spectral completedSectors).P U))
    {ε : ℝ} (hε : 0 < ε) (h : ∀ t : ℝ, ‖X * (A.spectral completedSectors).P (Iic t) * Y‖ ≤ ε)
    (s : ℝ) : ‖X * (C.spectral completedSectors).P (Iic s) * Y‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε.le
  intro v
  let u (m : ℕ) := ((spectatorRounded A B (spectatorWidth m)).spectral completedSectors).P
    (Iic s) (Y v)
  let w := (C.spectral completedSectors).P (Iic s) (Y v)
  have hlim : Tendsto u atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun m =>
      spectator_round_error hadd (spectatorWidth_pos m) s (Y v))
        (spectator_window_tendsto (C.spectral completedSectors) s (Y v))
  exact le_of_tendsto' ((X.continuous.tendsto w).comp hlim).norm fun m =>
    spectator_round_norm hX hY hε.le h (spectatorWidth m) s v

end QG.Scalar.Dynamics.Radiation
