import QG.Canonical.Scattering
import QG.Boson.Sectors

noncomputable section
open MeasureTheory
open scoped InnerProductSpace Classical
namespace QG.Scalar.Scattering
open ScalarModel Canonical

private theorem sectorInner_self_re {n : ℕ} (u : Sector n) :
    (sectorInner u u).re = ∫ k, ∑ i, ‖u k i‖ ^ 2 := by
  simp only [sectorInner, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    integral_complex_ofReal, Complex.ofReal_re]

/-- The norm of a single occupation projection is precisely the mass of
the corresponding Fock sector. -/
theorem sectorInner_projected {c : Constants} (x : Realized c) (n : ℕ) (v : x.H.E) :
    (sectorInner (x.F.wave n v) (x.F.wave n v)).re = ‖x.F.number.P {(n : ℝ)} v‖ ^ 2 := by
  let w := x.F.number.P {(n : ℝ)} v
  have hs : ⟪w, w⟫_ℂ = sectorInner (x.F.wave n v) (x.F.wave n v) := by
    rw [← (x.F.inner w w).tsum_eq, tsum_eq_single n]
    · have he : x.F.wave n w =ᵐ[volume] x.F.wave n v := by
        filter_upwards [x.F.count {(n : ℝ)} (measurableSet_singleton _) n v] with k hk
        simpa [w] using hk
      exact Boson.sectorInner_congr he he
    · intro j hj
      have he : x.F.wave j w =ᵐ[volume] (0 : Sector j) := by
        filter_upwards [x.F.count {(n : ℝ)} (measurableSet_singleton _) j v] with k hk
        simpa [w, hj] using hk
      rw [Boson.sectorInner_congr he he]
      simp [sectorInner]
  rw [← hs]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm

theorem sectorInner_le_norm {c : Constants} (x : Realized c) (n : ℕ) (v : x.H.E) :
    (sectorInner (x.F.wave n v) (x.F.wave n v)).re ≤ ‖v‖ ^ 2 := by
  have hs : HasSum (fun j => (sectorInner (x.F.wave j v) (x.F.wave j v)).re) (‖v‖ ^ 2) := by
    have hsum := Complex.reCLM.hasSum (x.F.inner v v)
    have hnorm : Complex.reCLM ⟪v, v⟫_ℂ = ‖v‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    rw [hnorm] at hsum
    exact hsum
  rw [← hs.tsum_eq]
  refine hs.summable.le_tsum n fun j _ => ?_
  rw [sectorInner_self_re]
  exact integral_nonneg fun k => Finset.sum_nonneg fun i _ => sq_nonneg _

theorem triple_tensor_integrable {c : Constants} (x : Realized c) (v : x.H.E) :
    Integrable (fun k => ∑ i : Spins 3, if ∀ j, i j ≠ sc then ‖x.F.wave 3 v k i‖ ^ 2 else 0)
      volume := by
  refine integrable_finsetSum _ fun i _ => ?_
  by_cases hi : ∀ j, i j ≠ sc
  · simpa only [ite_eq_left hi] using ((x.F.valid 3 v).1 i).integrable_norm_pow (by decide)
  · simp only [ite_eq_right hi]
    exact integrable_zero _ _ _

private theorem triple_tensor_integral_le_sector {c : Constants} (x : Realized c) (v : x.H.E) :
    (∫ k, ∑ i : Spins 3, if ∀ j, i j ≠ sc then ‖x.F.wave 3 v k i‖ ^ 2 else 0) ≤
      (sectorInner (x.F.wave 3 v) (x.F.wave 3 v)).re := by
  rw [sectorInner_self_re]
  exact integral_mono (triple_tensor_integrable x v)
    (integrable_finsetSum _ fun i _ => ((x.F.valid 3 v).1 i).integrable_norm_pow (by decide))
    (fun k => Finset.sum_le_sum fun i _ => by split <;> simp)

theorem triple_tensor_integral_le_projected {c : Constants} (x : Realized c) (v : x.H.E) :
    (∫ k, ∑ i : Spins 3, if ∀ j, i j ≠ sc then ‖x.F.wave 3 v k i‖ ^ 2 else 0) ≤
      ‖x.F.number.P {3} v‖ ^ 2 :=
  (triple_tensor_integral_le_sector x v).trans_eq (sectorInner_projected x 3 v)

theorem tripleMass_le_projected {c : Constants} {x : Realized c}
    (q : Packets x) (a : ℝ) (u : Sector 2) :
    tripleMass q a u ≤ ‖x.F.number.P {3} (collision x 1 (q.trial a u))‖ ^ 2 :=
  triple_tensor_integral_le_projected x _

/-- An a.e. match on the tensor entries alone suffices to bound the mass
by the norm of the remainder state. -/
theorem tripleMass_le_remainder {c : Constants} {x : Realized c}
    (q : Packets x) (a : ℝ) (u : Sector 2) (w : x.H.E)
    (hw : ∀ᵐ k ∂volume, ∀ i : Spins 3, (∀ j, i j ≠ sc) →
      x.F.wave 3 (collision x 1 (q.trial a u)) k i = x.F.wave 3 w k i) :
    tripleMass q a u ≤ ‖w‖ ^ 2 := by
  calc
    _ = ∫ k, ∑ i : Spins 3, if ∀ j, i j ≠ sc then ‖x.F.wave 3 w k i‖ ^ 2 else 0 := by
      unfold tripleMass
      apply integral_congr_ae
      filter_upwards [hw] with k hk
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : ∀ j, i j ≠ sc
      · simp only [ite_eq_left hi, hk i hi]
      · simp only [ite_eq_right hi]
    _ ≤ _ := (triple_tensor_integral_le_sector x w).trans (sectorInner_le_norm x 3 w)

end QG.Scalar.Scattering
