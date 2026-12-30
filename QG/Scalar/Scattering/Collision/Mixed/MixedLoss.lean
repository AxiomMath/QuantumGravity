import QG.Scalar.Scattering.Collision.Angular.PacketNorm
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian
import QG.Scalar.Scattering.Probability

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem inject_count_other {c : Constants} {x : Realized c} (p : Packets x)
    {n k : ℕ} (hnk : n ≠ k) {u : Sector n} (hu : Ordered (cartesian c u)) :
    x.F.number.P {(k : ℝ)} (p.inject n u) = 0 := by
  have hproj (j : ℕ) : ∀ᵐ a ∂volume,
      x.F.wave j (x.F.number.P {(k : ℝ)} (p.inject n u)) a =
        if j = k then x.F.wave j (p.inject n u) a else 0 := by
    simpa only [Set.mem_singleton_iff, Nat.cast_inj] using
      x.F.count {(k : ℝ)} (measurableSet_singleton _) j (p.inject n u)
  let V := x.F.number.P {(k : ℝ)} (p.inject n u)
  have hz (j : ℕ) : x.F.wave j V =ᵐ[volume] 0 := by
    change ∀ᵐ a ∂volume, x.F.wave j V a = (0 : Spins j → ℂ)
    by_cases hj : j = k
    · subst j
      filter_upwards [hproj k, p.others n u hu k hnk] with a ha hu₀
      change x.F.wave k (p.inject n u) a = (0 : Spins k → ℂ) at hu₀
      simpa only [V, ite_true, hu₀] using ha
    · simpa only [V, ite_eq_right hj] using hproj j
  have hnorm : ⟪V, V⟫_ℂ = 0 := by
    rw [← (x.F.inner _ _).tsum_eq, ← tsum_zero (α := ℂ) (β := ℕ)]
    apply tsum_congr
    intro j
    rw [Boson.sectorInner_congr (hz j) (hz j)]
    simp [sectorInner]
  exact inner_self_eq_zero.mp hnorm

/-- Escape uses just one asymptotic comparison between two trial states. -/
theorem mixedEscape_of_trial {c : Constants} {x : Realized c} {p : Packets x}
    {u : Sector 2} {v : Sector 3} (huC : Ordered (cartesian c u)) (hvC : Ordered (cartesian c v))
    (hm : ∀ᵐ k ∂volume, ∀ i, ¬ mixedPair i → u k i = 0)
    (hu1 : ‖p.inject 2 u‖ = 1) (hv1 : ‖p.inject 3 v‖ = 1) (hB : bracketTree p u v ≠ 0)
    (herr : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ‖⟪p.trial a v, collision x 1 (p.trial a u) - p.trial a u⟫_ℂ / Complex.I -
        ((a ^ 3 : ℝ) : ℂ) * bracketTree p u v‖ < (‖bracketTree p u v‖ / 2) * a ^ 3) :
    MixedEscape p := by
  let C := ‖bracketTree p u v‖ / 2
  have hC : 0 < C := half_pos (norm_pos_iff.mpr hB)
  refine ⟨u, huC, hm, hu1, C ^ 2, pow_pos hC _, ?_⟩
  filter_upwards [herr, eventually_mem_nhdsWithin] with a hea ha
  have ha₀ : 0 < a := ha
  have huA := ordered_rescale c a ha₀ u huC
  have hvA := ordered_rescale c a ha₀ v hvC
  let U := p.trial a u
  let V := p.trial a v
  let W : x.H.E := collision x 1 U
  have hnormV : ‖V‖ = 1 := (inject_rescale p a ha₀ hvC).trans hv1
  have horth : ⟪V, U⟫_ℂ = 0 := inject_orthogonal p (by decide : (3 : ℕ) ≠ 2) hvA huA
  have hcount : x.F.number.P {2} V = 0 := inject_count_other p (by decide : (3 : ℕ) ≠ 2) hvA
  have herror : ‖⟪V, W⟫_ℂ / Complex.I - ((a ^ 3 : ℝ) : ℂ) * bracketTree p u v‖ < C * a ^ 3 := by
    change ‖⟪V, W - U⟫_ℂ / Complex.I - ((a ^ 3 : ℝ) : ℂ) * bracketTree p u v‖ < C * a ^ 3 at hea
    rwa [inner_sub_right, horth, sub_zero] at hea
  have hcompare : 2 * (C * a ^ 3) ≤
      ‖⟪V, W⟫_ℂ / Complex.I‖ +
        ‖⟪V, W⟫_ℂ / Complex.I - ((a ^ 3 : ℝ) : ℂ) * bracketTree p u v‖ := by
    calc
      _ = ‖((a ^ 3 : ℝ) : ℂ) * bracketTree p u v‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ha₀.le _)]
        dsimp [C]
        ring
      _ = ‖⟪V, W⟫_ℂ / Complex.I -
          (⟪V, W⟫_ℂ / Complex.I - ((a ^ 3 : ℝ) : ℂ) * bracketTree p u v)‖ := by
        rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have hamp : C * a ^ 3 ≤ ‖⟪V, W⟫_ℂ‖ := by
    rw [norm_div, Complex.norm_I, div_one] at hcompare
    linarith
  have hproj : ⟪V, (1 - x.F.number.P {2}) W⟫_ℂ = ⟪V, W⟫_ℂ := by
    have hP := ContinuousLinearMap.adjoint_inner_right (x.F.number.P {2}) V W
    rw [(x.F.number.symm _ (measurableSet_singleton 2)).adjoint_eq, hcount, inner_zero_left] at hP
    rw [sub_apply, one_apply_eq_self, inner_sub_right, hP, sub_zero]
  have hbound : C * a ^ 3 ≤ ‖(1 - x.F.number.P {2}) W‖ := by
    rw [← hproj] at hamp
    have hCS := norm_inner_le_norm (𝕜 := ℂ) V ((1 - x.F.number.P {2}) W)
    rw [hnormV, one_mul] at hCS
    exact hamp.trans hCS
  calc
    C ^ 2 * a ^ 6 = (C * a ^ 3) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hC.le (pow_nonneg ha₀.le _)) hbound 2

/-- A nonzero hard two-to-three coefficient forces escape from the
two-particle count projection on the same normalized mixed input. -/
theorem mixedEscape_of_bracket {c : Constants} {x : Realized c} {p : Packets x}
    {w : Field x} {f : Factors x} {z : Residues p f w} {m : Ends z}
    (h : HardEstimates m) {P : Set (Shell 2)} {Q : Set (Shell 3)}
    (hard : Hard P Q) {u : Sector 2} {v : Sector 3} (hu : supported P u) (hv : supported Q v)
    (hm : ∀ᵐ k ∂volume, ∀ i, ¬ mixedPair i → u k i = 0)
    (hu1 : ‖p.inject 2 u‖ = 1) (hv1 : ‖p.inject 3 v‖ = 1) (hB : bracketTree p u v ≠ 0) :
    MixedEscape p := by
  obtain ⟨huC, hvC⟩ := hard_cartesian c hard hu hv
  let C := ‖bracketTree p u v‖ / 2
  have hC : 0 < C := half_pos (norm_pos_iff.mpr hB)
  have herr : ∀ᶠ a in 𝓝[>] (0 : ℝ), hardError m none none u v a none < C * a ^ 3 :=
    eventually_iff_seq_eventually.mpr fun a ha =>
      hardError_undated m h (by decide) (by decide) (by decide) hard hu hv ha none none C hC
  refine mixedEscape_of_trial huC hvC hm hu1 hv1 hB ?_
  filter_upwards [herr] with a ha
  rw [inner_sub_right]
  exact ha

end QG.Scalar.Scattering
