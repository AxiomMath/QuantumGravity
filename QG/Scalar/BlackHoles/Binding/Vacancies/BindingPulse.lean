import QG.Canonical.RadialProduct
import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The cancelling radial pulse fixes the high five/six binding vacancies. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open QG.Canonical.RadialDelay QG.Canonical.RadialGroup QG.Canonical.RadialPulse
open QG.Canonical.BindingRanges QG.Scalar.Scattering
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Binding

open private freeTotal_eq_mass_mul mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private momentumCoord lpMultiplier sectors from QG.Canonical.RadialDelay

variable {c : Constants} {x : Realized c} {M : UpperMesh}

private theorem binding_strip_energy (n : ℕ) (k : Shell n) :
    energy c k = Body.energy c k := by
  unfold energy
  rw [freeTotal_eq_mass_mul, mul_comm, mul_div_cancel_right₀ _ (mass_pos (c := c)).ne']

private theorem high_energy_outside_piece (d : Design c M) {n : ℕ} (a : ℤ) (k : Shell n)
    (hn : n = 5 ∨ n = 6) (hE : (12 : ℝ) ≤ energy c k) :
    k ∉ pieceSet c d.windows n a := by
  intro hk
  let E := energy c k
  have hRatio : E^2 / (n : ℝ) ≤ Real.log (Real.exp 1 + E) := hk.1.2.2.1.2
  have h₀ : (0 : ℝ) < E := lt_of_lt_of_le (by norm_num) hE
  have hn₀ : (0 : ℝ) < n := by rcases hn with rfl | rfl <;> norm_num
  have hn₆ : (n : ℝ) ≤ 6 := by rcases hn with rfl | rfl <;> norm_num
  have hLog : Real.log (Real.exp 1 + E) ≤ E + 2 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith [Real.exp_one_lt_three])
  have hSq : 6 * (E + 2) < E^2 := by
    nlinarith only [hE, mul_nonneg h₀.le (sub_nonneg.mpr hE)]
  have hTooLarge : Real.log (Real.exp 1 + E) < E^2 / (n : ℝ) := by
    apply (lt_div_iff₀ hn₀).mpr
    calc
      Real.log (Real.exp 1 + E) * (n : ℝ) ≤ (E + 2) * n :=
        mul_le_mul_of_nonneg_right hLog hn₀.le
      _ ≤ (E + 2) * 6 := mul_le_mul_of_nonneg_left hn₆ (by positivity)
      _ = 6 * (E + 2) := mul_comm _ _
      _ < E^2 := hSq
  exact (not_lt_of_ge hRatio) hTooLarge

private theorem piece_kills_of_wave (d : Design c M) (n : ℕ) (a : ℤ)
    (v : x.H.E) (hv : ∀ᵐ k : Shell n ∂volume,
      k ∈ pieceSet c d.windows n a → x.F.wave n v k = 0) :
    Pna x d n a v = 0 := by
  let S := pieceSet c d.windows n a
  have hBound (k : Shell n) : ‖ind S k‖ ≤ 1 := by
    by_cases hk : k ∈ S <;> simp [ind, hk]
  let hB := indBB (d.pieceBorel n a)
  let P := lpMultiplier (μ := (volume : Measure (Shell n))) (ind S) hB hBound
  have hZero (s : Spins n) : P (momentumCoord x s v) = 0 := by
    let u := momentumCoord x s v
    have hP : ⇑(P u) =ᵐ[volume] ind S * ⇑u :=
      sqCoe (bbTimes hB (Lp.memLp u))
    have hu : ⇑u =ᵐ[volume] fun k => x.F.wave n v k s :=
      (sectors x).coordinate_ae ⟨n,s⟩ v
    apply Lp.ext
    filter_upwards [hP, hu, hv, Lp.coeFn_zero ℂ 2 (volume : Measure (Shell n))]
      with k hPk huk hvk hz
    rw [hPk, hz, Pi.mul_apply, huk]
    by_cases hk : k ∈ S
    · simp [hvk hk]
    · simp [ind, Set.indicator_of_notMem hk]
  change (∑ s : Spins n, (momentumCoord x s).adjoint.comp (P.comp (momentumCoord x s))) v = 0
  rw [sum_apply]
  exact Finset.sum_eq_zero fun s _ => by
    simp only [ContinuousLinearMap.comp_apply, hZero s, map_zero]

/-- No radial piece reads a five- or six-particle binding vacancy above
strip twelve. Its aligned normalized energy violates the fast-window
upper bound at those two counts. -/
theorem bindingVacancy_piece_zero (d : Design c M) {i : ℕ} (hi : 12 ≤ i)
    (V : Vacancy x (stripWindow i)) {v : x.H.E} (hv : V.reads v)
    (n : ℕ) (a : ℤ) : Pna x d n a v = 0 := by
  apply piece_kills_of_wave d n a v
  have hi' : (12 : ℝ) ≤ i := by exact_mod_cast hi
  by_cases h5 : n = 5
  · subst n
    filter_upwards [hv.2.1] with k hk hp
    funext σ
    by_contra hne
    have hE : (12 : ℝ) ≤ energy c k := by
      rw [binding_strip_energy]
      exact hi'.trans (hk σ hne).1.1
    exact high_energy_outside_piece d a k (.inl rfl) hE hp
  by_cases h6 : n = 6
  · subst n
    filter_upwards [hv.2.2] with k hk hp
    funext σ
    by_contra hne
    have hE : (12 : ℝ) ≤ energy c k := by
      rw [binding_strip_energy]
      exact hi'.trans (hk σ hne).1.1
    exact high_energy_outside_piece d a k (.inr rfl) hE hp
  exact (hv.1 n h5 h6).mono fun _ hk _ => hk

private theorem bindingVacancy_core {i : ℕ} (V : Vacancy x (stripWindow i))
    {v : x.H.E} (hv : V.reads v) :
    v ∈ collisionCore x := by
  refine ⟨6, c.mass * ((i : ℝ) + 1), ?_, ?_⟩
  · exact PhysicalBindingShiftGraph.vacancy_fixes_energy V measurableSet_Iic
      (fun E hE => mul_le_mul_of_nonneg_left hE.2.le (mass_pos (c := c)).le) hv
  · exact (finiteCount_iff 6 v).mpr fun n hn =>
      hv.1 n (by omega) (by omega)

private theorem flow_fixed_of_equal_entries (F : Flow x)
    {form : ℕ → x.H.E → x.H.E → ℂ → Prop} (hF : F.entries form)
    {v : x.H.E} (hv : v ∈ collisionCore x)
    (heq : ∀ N w z z', form N v w z → form N 0 w z' → z = z')
    (t : ℝ) : F.run t v = v := by
  obtain ⟨y, hy⟩ := F.core v hv
  have hy₀ : y = 0 := by
    apply (dense_collisionCore x).denseRange_val.eq_zero_of_inner_right ℂ
    intro w
    obtain ⟨n, D, hvE, hvN⟩ := hv
    obtain ⟨m, E, hwE, hwN⟩ := w.property
    have hZv : HasDerivAt (fun s : ℝ => F.run s (0 : x.H.E)) 0 0 := by
      simpa only [map_zero] using (hasDerivAt_const (0 : ℝ) (0 : x.H.E))
    have hTest := hF (max n m) (max D E) v w.val y
      (boundedEnergy_mono (le_max_left _ _) hvE) (boundedEnergy_mono (le_max_right _ _) hwE)
      (finiteCount_mono (le_max_left _ _) hvN) (finiteCount_mono (le_max_right _ _) hwN) hy
    have hZero := hF (max n m) (max D E) 0 w.val 0
      (by simp [boundedEnergy]) (boundedEnergy_mono (le_max_right _ _) hwE)
      (by simp [finiteCount]) (finiteCount_mono (le_max_right _ _) hwN) hZv
    simpa only [inner_zero_right] using heq _ _ _ _ hTest hZero
  rw [hy₀] at hy
  have hall (s : ℝ) : HasDerivAt (fun r : ℝ => F.run r v) 0 s := by
    let L := ((F.run s).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
    have hshift := hy.scomp_of_eq s ((hasDerivAt_id' s).sub_const s) (sub_self _).symm
    have h := L.hasFDerivAt.comp_hasDerivAt s hshift
    have hfun : (fun r : ℝ => L (F.run (r - s) v)) = (fun r : ℝ => F.run r v) := by
      funext r
      change F.run s (F.run (r - s) v) = F.run r v
      rw [← F.group, add_comm s, sub_add_cancel]
    change HasDerivAt (fun r : ℝ => L (F.run (r - s) v)) _ s at h
    simpa only [hfun, smul_zero, map_zero] using h
  exact (is_const_of_deriv_eq_zero (fun s => (hall s).differentiableAt)
    (fun s => (hall s).deriv) t 0).trans (F.zero v)

private theorem compare_pieces
    {law : ℕ → ℤ → x.H.E → x.H.E → ℂ → Prop} {N : ℕ} {v w : x.H.E} {z z' : ℂ}
    (h : pieces law N v w z) (h' : pieces law N 0 w z')
    (heq : ∀ k a b b', law k a v w b → law k a 0 w b' → b = b') :
    z = z' := by
  obtain ⟨rows, hrows, hs⟩ := h
  obtain ⟨rows', hrows', hs'⟩ := h'
  have he : rows = rows' := by
    funext q
    exact heq q.1 q.2 _ _ (hrows q.1 q.2) (hrows' q.1 q.2)
  rw [he] at hs
  exact hs.unique hs'

/-- Both runs in the canonical cancelling pulse fix the same high
five/six vacancy. The generator entries coincide with those of zero
because every piece and its close-position compression annihilate the
input. -/
theorem bindingPulse_fixes_vacancy {A : CollisionData} {p : Packets x}
    {ϑ : QG.Canonical.LogMass.Cutoff} {d : Design c M} (pulse : Pulse A p ϑ d)
    {i : ℕ} (hi : 12 ≤ i) (V : Vacancy x (stripWindow i)) (v : x.H.E) (hv : V.reads v) :
    pulse.apply v = v := by
  have hc := bindingVacancy_core V hv
  have hP := bindingVacancy_piece_zero d hi V hv
  have hFirst : pulse.first.run 1 v = v := by
    apply flow_fixed_of_equal_entries pulse.first pulse.activeStar hc
    intro N w z z' h h'
    refine compare_pieces h h' (fun k a b b' e e' => ?_)
    have h₁ := e.2
    have h₂ := e'.2
    rw [hP (2+k) a] at h₁
    rw [map_zero] at h₂
    exact h₁.trans h₂.symm
  have hD (n : ℕ) (a : ℤ) : (Pna x d n a * (1 - Lna x d n a)) v = 0 := by
    simp only [Lna, mul_apply_eq_comp, sub_apply, one_apply_eq_self, hP, map_zero, sub_zero]
  have hSecond : pulse.second.run (-1) v = v := by
    apply flow_fixed_of_equal_entries pulse.second pulse.delayed hc
    intro N w z z' h h'
    refine compare_pieces h h' (fun k a b b' e e' => ?_)
    have h₁ := e.2.2
    have h₂ := e'.2.2
    rw [hD (2+k) a] at h₁
    rw [map_zero] at h₂
    exact h₁.trans h₂.symm
  change pulse.second.run (-1) (pulse.first.run 1 v) = v
  rw [hFirst, hSecond]

/-- The canonical pulse is eventually exactly the identity on all of the
assigned strip vacancies, uniformly over the vacancy and input vector. -/
theorem bindingPulse_eventually_fixes_vacancies {A : CollisionData} {p : Packets x}
    {ϑ : QG.Canonical.LogMass.Cutoff} {d : Design c M} (pulse : Pulse A p ϑ d) :
    ∀ᶠ i : ℕ in atTop, ∀ (V : Vacancy x (stripWindow i)) (v : x.H.E),
      V.reads v → pulse.apply v = v :=
  (eventually_ge_atTop 12).mono fun _ hi V v hv => bindingPulse_fixes_vacancy pulse hi V v hv

end QG.Scalar.Binding
