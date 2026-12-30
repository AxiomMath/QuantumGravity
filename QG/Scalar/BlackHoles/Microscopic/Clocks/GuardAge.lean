import QG.Canonical.BlackHoles.ClockChart
import QG.Recognition.Spectral

/-! Volume V, protected dates. The exact switching multiplier is zero on
the age guard. Spectral tails control the error of omitting either face. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Recognition
open scoped Topology

namespace QG.Scalar.Microscopic

open QG.Canonical.BH.IdleLaw (Opening Table Live activated gamma)

section Key

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}

private def gridKey (B : Canonical.BH.System w f J F) (a : ℕ × ℤ × ℕ) : IdleLaw.Setting :=
  (a.1, a.2.1 * weight B.clock.s a.1, a.2.2 * B.clock.s.ζ a.1)

theorem activeKeys_countable (B : Canonical.BH.System w f J F) :
    {s | QG.Canonical.BH.IdleLaw.activeKey B s}.Countable := by
  refine (Set.countable_range (gridKey B)).mono ?_
  rintro s ⟨_, _, _, _, ⟨n, hn⟩, ⟨m, hm⟩⟩
  exact ⟨(s.1, n, m), by rcases s with ⟨j, p, q⟩; simp [gridKey, ← hn, ← hm]⟩

theorem gamma_continuous {s : IdleLaw.Setting} (P : Opening B s) :
    Continuous (gamma P) := by
  unfold gamma
  exact continuous_const.mul ((P.ramp.2.1 0).continuous.comp
    (continuous_const.add ((continuous_id.sub continuous_const).div_const _)))

theorem gamma_zero {s : IdleLaw.Setting} (P : Opening B s) {u : ℝ}
    (h : u ≤ IdleLaw.opens s - Real.sqrt (r s.1)) : gamma P u = 0 := by
  have hr : 0 < Real.sqrt (r s.1) := Real.sqrt_pos.mpr (by unfold r; positivity)
  unfold gamma
  rw [P.ramp.2.2.2.1 _ (by
    have hd : (u - IdleLaw.opens s) / Real.sqrt (r s.1) ≤ -1 := by
      apply (div_le_iff₀ hr).mpr
      linarith
    linarith), mul_zero]

theorem activated_zero (T : Table B) (s : IdleLaw.Setting) {u : ℝ}
    (h : u ≤ IdleLaw.opens s - Real.sqrt (r s.1)) : activated B T s u = 0 := by
  unfold activated
  split
  · exact gamma_zero _ h
  · rfl

theorem activated_measurable (T : Table B) :
    Measurable (fun y : IdleLaw.Setting × ℝ => activated B T y.1 y.2) := by
  classical
  let live : Set IdleLaw.Setting := {s | QG.Canonical.BH.IdleLaw.activeKey B s}
  have hc : live.Countable := activeKeys_countable B
  let _ : Countable (Live B) := hc.to_subtype
  intro S hS
  have he : (fun y : IdleLaw.Setting × ℝ => activated B T y.1 y.2) ⁻¹' S =
      (⋃ s : Live B, {s.val} ×ˢ (gamma (T.atKey s) ⁻¹' S)) ∪
        (liveᶜ ×ˢ ((fun _ : ℝ => (0 : ℝ)) ⁻¹' S)) := by
    ext y
    rcases y with ⟨s, u⟩
    by_cases hs : QG.Canonical.BH.IdleLaw.activeKey B s
    · constructor
      · intro h
        exact Or.inl (Set.mem_iUnion.mpr ⟨⟨s, hs⟩, rfl,
          by simpa [activated, hs] using h⟩)
      · rintro (h | h)
        · rcases Set.mem_iUnion.mp h with ⟨z, hz, hu⟩
          obtain rfl : s = z.val := hz
          simpa [activated, z.property] using hu
        · exact False.elim (h.1 hs)
    · constructor
      · intro hu
        exact Or.inr ⟨hs, by simpa [activated, hs] using hu⟩
      · rintro (h | h)
        · rcases Set.mem_iUnion.mp h with ⟨z, hz, _⟩
          exact False.elim (hs ((show s = z.val from hz) ▸ z.property))
        · simpa [activated, hs] using h.2
  rw [he]
  exact (MeasurableSet.iUnion fun s =>
    (measurableSet_singleton _).prod ((gamma_continuous (T.atKey s)).measurable hS)).union
    (hc.measurableSet.compl.prod (measurable_const hS))

theorem activated_sin_derivative_zero (T : Table B) (s : IdleLaw.Setting) {u : ℝ}
    (h : u < IdleLaw.opens s - Real.sqrt (r s.1)) (n : ℕ) :
    iteratedDeriv n (fun z => Real.sin (activated B T s z)) u = 0 := by
  have hz : (fun z => Real.sin (activated B T s z)) =ᶠ[𝓝 u] (fun _ => 0) := by
    filter_upwards [Iio_mem_nhds h] with z hz
    rw [activated_zero T s (le_of_lt hz), Real.sin_zero]
  rw [hz.iteratedDeriv_eq n]
  exact iteratedDeriv_const_zero

theorem activated_cos_derivative (T : Table B) (s : IdleLaw.Setting) {u : ℝ}
    (h : u < IdleLaw.opens s - Real.sqrt (r s.1)) (n : ℕ) :
    iteratedDeriv n (fun z => Real.cos (activated B T s z)) u = if n = 0 then 1 else 0 := by
  have hz : (fun z => Real.cos (activated B T s z)) =ᶠ[𝓝 u] (fun _ => 1) := by
    filter_upwards [Iio_mem_nhds h] with z hz
    rw [activated_zero T s (le_of_lt hz), Real.cos_zero]
  rw [hz.iteratedDeriv_eq n, iteratedDeriv_const]

end Key

section SpectralTail

variable {H : Hilbert} {X : Type} [MeasurableSpace X]

/-- A bounded multiplier supported on a tail is controlled by the tail
projection in the supplied spectral law, for every vector. -/
theorem spectral_tail_bound (A : Spectral H X) {g : X → ℂ}
    (hg : IsBoundedBorel g) {S : Set X} (hS : MeasurableSet S)
    (hs : ∀ y ∉ S, g y = 0) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖g y‖ ≤ M)
    (v : H.E) : ‖A.bounded g v‖ ≤ M * ‖A.P S v‖ := by
  have he : g * ind S = g := by
    funext y
    by_cases hy : y ∈ S <;> simp [ind, hy, hs]
  rw [← he, ← boundedMul A hg (indBB hS), boundedInd A hS]
  exact ((A.bounded g).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (boundedNorm A hg hM hb) (norm_nonneg _))

/-- A unitary that fixes the guard complement changes a column by at
most twice its norm in the exceptional spectral subspace. The same
pointwise norm is obtained for the reverse face. -/
theorem rotation_tail_bound (A : Spectral H X) {S : Set X} (hS : MeasurableSet S)
    (U : Unitary H H) (hfix : ∀ u, A.P S u = 0 → U u = u) (v : H.E) :
    ‖U v - v‖ ≤ 2 * ‖A.P S v‖ ∧ ‖U.symm v - v‖ = ‖U v - v‖ := by
  have hP : A.P S (A.P S v) = A.P S v := by
    change (A.P S * A.P S) v = A.P S v
    rw [← A.inter S S hS hS, Set.inter_self]
  have h := hfix (v - A.P S v) (by rw [map_sub, hP, sub_self])
  have he : U v - v = U (A.P S v) - A.P S v := by
    rw [map_sub] at h
    calc
      _ = (U v - U (A.P S v)) + (U (A.P S v) - A.P S v) - (v - A.P S v) := by abel
      _ = _ := by rw [h]; abel
  constructor
  · rw [he]
    exact (norm_sub_le _ _).trans_eq (by rw [U.norm_map, two_mul])
  · rw [← U.norm_map (U.symm v - v), map_sub, U.apply_symm_apply, norm_sub_rev]

end SpectralTail

end QG.Scalar.Microscopic
