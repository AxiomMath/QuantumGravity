import QG.Scalar.Integration.Splitting.RegisteredGroupSingleton
import QG.Scalar.Integration.Splitting.RegisteredGroups
import QG.Scalar.Scattering.Products.FieldGroupExcess
import QG.Scalar.Scattering.Products.FieldExcessFamilies

/-! The product of positive groups is a split family plus a free orbit. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering
open private orderedCount_wave from QG.Scalar.Scattering.Products.OrderedPower

set_option autoImplicit false

/-- At least two factors with zero vacuum count give a registered group family. -/
theorem fieldGroup_groupFamilies {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {r n : ℕ} {v : Fin n → x.H.E} (hn : 2 ≤ n)
    (hv : ∀ i, v i ∈ orderedLow S r) (hz : ∀ i, orderedCount S 0 (v i) = 0) :
    fieldGroup (x := x) S r v ∈ groupFamilies x := by
  classical
  let U := fieldGroup (x := x) S r v
  have hPhase : FieldPhase c n (fun t => x.F.wave n (U t)) := by
    simpa only [U, fieldGroup, Finset.card_univ, Fintype.card_fin] using
      fieldProduct_phase S hF hv (fun i => (field_count_wave S hF 0).mp (hz i)) Finset.univ n
  obtain ⟨f, _, hf, hw⟩ := hPhase
  have hWave (t : ℝ) : ∀ᵐ k ∂volume, x.F.wave n (U t) k =
      forward c.hbar t (freeTotal c.hbar k).1 • x.F.wave n (U 0) k := by
    filter_upwards [hw t, hw 0] with k ht h0
    rw [ht, h0]
    funext i
    change (∑ π, signedPhaseFactor c π t k * f π k i) =
      forward c.hbar t (freeTotal c.hbar k).1 *
        ∑ π, signedPhaseFactor c π 0 k * f π k i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hp : FieldBlocks n π
    · have hfactor : signedPhaseFactor c π t k = forward c.hbar t (freeTotal c.hbar k).1 := by
        rw [signedPhaseFactor, groupSingleton_energy c hp, cis, forward,
          neg_mul, div_mul_eq_mul_div, Complex.ofReal_neg, mul_neg, neg_mul]
      rw [hfactor]
      simp [signedPhaseFactor, cis]
    · rw [hf π hp]
      simp
  have hWaveEq : x.F.wave = S.wave := by rw [hF]; rfl
  have hFree (t : ℝ) : orderedCount S n (U t) = x.F.free t (orderedCount S n (U 0)) := by
    apply wave_extensionality x.F
    intro m
    have hCount (u : x.H.E) : ∀ᵐ k ∂volume, x.F.wave m (orderedCount S n u) k =
        if m = n then x.F.wave m u k else 0 := by
      rw [hWaveEq]
      exact orderedCount_wave S n m u
    have hOrbit := fock_energy_bounded_wave x.F (Recognition.forwardBB c.hbar t) m
      (orderedCount S n (U 0))
    change ∀ᵐ k ∂volume, x.F.wave m (x.F.free t (orderedCount S n (U 0))) k =
      forward c.hbar t (freeTotal c.hbar k).1 • x.F.wave m (orderedCount S n (U 0)) k at hOrbit
    by_cases hm : m = n
    · subst m
      filter_upwards [hCount (U t), hCount (U 0), hOrbit, hWave t] with k hct hc0 hO hW
      rw [hct, hO, hc0, ite_eq_left rfl, ite_eq_left rfl, hW]
    · filter_upwards [hCount (U t), hCount (U 0), hOrbit] with k hct hc0 hO
      rw [hct, hO, hc0, ite_eq_right hm, ite_eq_right hm, smul_zero]
  have hExcess : (fun t => U t - orderedCount S n (U t)) ∈ fieldFamilies x := by
    simpa only [U, one_smul, ← fieldGroup_count_singletons S hF hv hz] using
      (fieldGroup_excess S hF hv hz (1 : ℝ)).families hn
  refine groupFamilies_mem.mpr ⟨_, hExcess, orderedCount S n (U 0), ?_⟩
  funext t
  rw [← hFree t, sub_add_cancel]

end QG.Scalar.Integration.RegisteredSplitting
