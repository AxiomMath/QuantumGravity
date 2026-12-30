import QG.Scalar.Scattering.LateTime.Groups.LatePass

/-! The finite labelled profile family, including the gated raw Cartesian column. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private lowerClock_rawColumn LowerClockCartesianL2
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000

variable {c : Constants} {m n : ℕ} {t E D L : ℝ}

private theorem lateGroupSum_zero_profile (hD : 0 ≤ D) (hL : 0 ≤ L) :
    LateGroupProfile c E D L (0 : Shell n × Shell (2+m) → ℂ) := by
  refine ⟨fun _ => by simpa only [Pi.zero_apply, norm_zero] using hD, ?_, ?_⟩
  · intro k hk
    exact (hk rfl).elim
  · intro k l
    simpa only [Pi.zero_apply, sub_zero, norm_zero] using mul_nonneg hL (norm_nonneg (k-l))

/-- The per-partition bounds add and scale without a factor from the count of
partitions. -/
theorem LateGroupSum.linear (c : Constants) (m n : ℕ) : LateLinear (LateGroupSum c m n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro t E D L E' D' L' u ⟨f, hf, hz, hu⟩ he hd hl
    exact ⟨f, fun p => (hf p).mono he hd hl, hz, hu⟩
  · intro t E
    refine ⟨fun _ => 0, fun _ => lateGroupSum_zero_profile le_rfl le_rfl, fun _ _ => rfl, ?_⟩
    exact (Lp.coeFn_zero ℂ 2 _).trans
      (Eventually.of_forall fun k => by simp [lateGroupTerm])
  · rintro t E D L D' L' u v ⟨f, hf, hfz, hu⟩ ⟨g, hg, hgz, hv⟩
    refine ⟨fun p k => f p k + g p k, ?_, ?_, ?_⟩
    · intro p
      refine ⟨fun k => (norm_add_le _ _).trans (add_le_add ((hf p).size k) ((hg p).size k)),
        ?_, ?_⟩
      · intro k hk
        by_cases hfk : f p k = 0
        · apply (hg p).support k
          simpa only [hfk, zero_add] using hk
        · exact (hf p).support k hfk
      · intro k l
        rw [show f p k + g p k - (f p l + g p l) =
          (f p k - f p l) + (g p k - g p l) by abel, add_mul]
        exact (norm_add_le _ _).trans (add_le_add ((hf p).lip k l) ((hg p).lip k l))
    · intro p hp
      funext k
      simp only [hfz p hp, hgz p hp, Pi.zero_apply, add_zero]
    · filter_upwards [Lp.coeFn_add u v, hu, hv] with k hsum hu' hv'
      rw [hsum, Pi.add_apply, hu', hv', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by simp only [lateGroupTerm, mul_add]
  · rintro t E D L u ⟨f, hf, hfz, hu⟩ z
    refine ⟨fun p k => z * f p k, ?_, ?_, ?_⟩
    · intro p
      refine ⟨?_, fun k hk => (hf p).support k (right_ne_zero_of_mul hk), ?_⟩
      · intro k
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hf p).size k) (norm_nonneg _)
      · intro k l
        rw [← mul_sub, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hf p).lip k l) (norm_nonneg _)
    · intro p hp
      funext k
      simp only [hfz p hp, Pi.zero_apply, mul_zero]
    · filter_upwards [Lp.coeFn_smul z u, hu] with k hscale hk
      rw [hscale, Pi.smul_apply, smul_eq_mul, hk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by simp only [lateGroupTerm, mul_left_comm]

/-- Insert one admissible profile as the sole nonzero partition term. -/
theorem LateGroupSum.single {u : LowerClockCartesianL2 m n}
    (hD : 0 ≤ D) (hL : 0 ≤ L) (h : LateGroupMode c t E D L u) :
    LateGroupSum c m n t E D L u := by
  obtain ⟨p, hp, f, hf, hu⟩ := h
  let g (q : SignedPhasePartition (2+m+n)) := if q = p then f else 0
  refine ⟨g, ?_, ?_, hu.trans (Eventually.of_forall fun k => ?_)⟩
  · intro q
    by_cases hq : q = p
    · simpa only [g, ite_eq_left hq] using hf
    · simpa only [g, ite_eq_right hq] using
        (lateGroupSum_zero_profile (c := c) (m := m) (n := n) (E := E) hD hL)
  · intro q hq
    have hne : q ≠ p := fun he => hq (he ▸ hp)
    simp only [g, ite_eq_right hne]
  · symm
    change (∑ q, lateGroupTerm c q t (g q) k) = lateGroupTerm c p t f k
    calc
      _ = lateGroupTerm c p t (g p) k := Finset.sum_eq_single p
        (fun q _ hq => by simp [g, hq, lateGroupTerm])
        (fun hp' => (hp' (Finset.mem_univ _)).elim)
      _ = _ := by simp [g]

/-- Realize the labelled representatives in Cartesian `L²` and recover their
finite sum. -/
theorem LateGroupSum.decompose {u : LowerClockCartesianL2 m n}
    (h : LateGroupSum c m n t E D L u) (hL : 0 ≤ L) :
    ∃ v : SignedPhasePartition (2+m+n) → LowerClockCartesianL2 m n,
      u = ∑ π, v π ∧ ∀ π, v π = 0 ∨ LateGroupMode c t E D L (v π) := by
  obtain ⟨f, hf, hz, hu⟩ := h
  choose v hv using fun p => (hf p).realize hL p t
  refine ⟨v, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [hu, Lp.coeFn_fun_finsetSum Finset.univ v, ae_all_iff.mpr hv]
      with k hk hsum hkv
    rw [hk, hsum]
    exact Finset.sum_congr rfl fun p _ => (hkv p).symm
  · intro p
    by_cases hp : FieldMany p
    · exact Or.inr ⟨p, hp, f p, hf p, hv p⟩
    left
    apply Lp.ext
    filter_upwards [hv p, Lp.coeFn_zero ℂ 2 ((volume : Measure (Shell n)).prod volume)]
      with k hk h₀
    have hzero : lateGroupTerm c p t (f p) k = 0 := by
      simp only [lateGroupTerm, hz p hp, Pi.zero_apply, mul_zero]
    exact hk.trans (hzero.trans h₀.symm)

/-- The gated raw column has a labelled sum profile with the incident
energy, size, and Lipschitz bounds. -/
theorem LateGroupSum.raw {x : Realized c} {N J : ℕ} {B : ℝ} {u : x.H.E}
    (hu : LateManyWave x N t E D L u) (ϑ : Cutoff) (a : Spins n) (i : Spins (2+m))
    (hE : E < B) (hcap : E ≤ c.mass * Real.exp (-(((2+m+n : ℕ) : ℝ)^2)))
    (hJ : 2+m+n ≤ J) (hD : 0 ≤ D) (hL : 0 ≤ L) :
    LateGroupSum c m n t E D L
      (lowerClock_rawColumn ϑ m n a i (Canonical.LowerClock.cut x B J u)) := by
  obtain ⟨f, hf, hz, hw⟩ := hu.cut hE hcap (by omega) hJ hD hL
  refine ⟨fun p => lateSlotInput (f p) a i, fun p => (hf p).group a i, ?_,
    (late_raw_input ϑ hw a i).trans (Eventually.of_forall fun _ => rfl)⟩
  intro p hp
  funext k
  simp only [lateSlotInput, hz p hp, Pi.zero_apply]

end QG.Scalar.Scattering
