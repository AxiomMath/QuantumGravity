import QG.Scalar.Scattering.LateTime.Waves.LateTreeFlight
import QG.Scalar.Scattering.LateTime.Groups.LateGroupPartition

/-! The surviving grouped terms at the original occupation share the free phase. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson

private theorem lateFlightFree_zeroBox {n : ℕ} {δ D : ℝ} (hD : 0 ≤ D) :
    LateTreeBox (0 : Sector n) δ D :=
  ⟨fun _ _ => by simpa only [Pi.zero_apply, norm_zero] using hD, fun _ _ hn => (hn rfl).elim⟩

private theorem lateFlightFree_addBox {n : ℕ} {δ D E : ℝ} {u v : Sector n}
    (hu : LateTreeBox u δ D) (hv : LateTreeBox v δ E) : LateTreeBox (u + v) δ (D+E) := by
  refine ⟨fun k i => (norm_add_le _ _).trans (add_le_add (hu.size k i) (hv.size k i)), ?_⟩
  intro k i hne
  by_cases hz : u k i = 0
  · exact hv.support k i (by simpa only [Pi.add_apply, hz, zero_add] using hne)
  · exact hu.support k i hz

/-- At equal input and output occupation, nonvanishing group modes have
one leg per group and hence the original free phase. -/
theorem LateTreeFlight.free (c : Constants) {n : ℕ} {a b δ η D : ℝ} {u : ℝ → Sector n}
    (h : LateTreeFlight n a b δ η u D) (ha : 0 < a) (hη : 0 ≤ η) :
    ∃ v : Sector n, LateTreeProfile v δ D ∧
      (∀ k i, v k i ≠ 0 → ∀ j, ‖k j‖ ∈ Icc a b) ∧
      ∀ t, (1 ≤ |t| * η^6 ∨ n ≤ 1) → ∃ e : Sector n,
        LateTreeBox e δ (D*η) ∧ (n ≤ 1 → e = 0) ∧
          u t =ᵐ[volume] fun k i => forward c.hbar t (freeTotal c.hbar k).1 * v k i + e k i := by
  induction h with
  | @mode ρ v D hD hp hb =>
    refine ⟨v, hp, ?_, ?_⟩
    · intro k i hne j
      have hOnto := hb.onto ha hne
      have hBij : Function.Bijective ρ :=
        (Fintype.bijective_iff_surjective_and_card ρ).mpr ⟨hOnto, rfl⟩
      have hSingleton : lateGrouped ρ k (ρ j) = k j := by
        simp [lateGrouped, hBij.1.eq_iff]
      simpa only [hSingleton] using hb k i hne (ρ j)
    · intro t _
      refine ⟨0, lateFlightFree_zeroBox (mul_nonneg hD hη), fun _ => rfl, ?_⟩
      apply Eventually.of_forall
      intro k
      funext i
      by_cases hz : v k i = 0
      · simp only [lateGroupMode, hz, mul_zero, Pi.zero_apply, add_zero]
      · simp only [lateGroupMode, late_group_free c (hb.onto ha hz), Pi.zero_apply, add_zero]
  | @error v D hD _ hZero he =>
    refine ⟨0, ⟨lateFlightFree_zeroBox hD, ?_⟩, fun _ _ hne => (hne rfl).elim, ?_⟩
    · intro k l i
      simpa only [Pi.zero_apply, sub_self, norm_zero] using mul_nonneg hD (norm_nonneg (k-l))
    · intro t ht
      refine ⟨v t, ?_, fun hn => hZero hn t, Eventually.of_forall fun k => ?_⟩
      · rcases ht with ht | hn
        · exact he t ht
        · rw [hZero hn t]
          exact lateFlightFree_zeroBox (mul_nonneg hD hη)
      · funext i
        simp only [Pi.zero_apply, mul_zero, zero_add]
  | @add u₁ u₂ D₁ D₂ _ _ ih₁ ih₂ =>
    obtain ⟨v₁, hv₁, hb₁, hr₁⟩ := ih₁
    obtain ⟨v₂, hv₂, hb₂, hr₂⟩ := ih₂
    refine ⟨v₁+v₂, ⟨lateFlightFree_addBox hv₁.toLateTreeBox hv₂.toLateTreeBox, ?_⟩, ?_, ?_⟩
    · intro k l i
      simp only [Pi.add_apply, add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hv₁.lip k l i) (hv₂.lip k l i))
    · intro k i hk
      by_cases hz : v₁ k i = 0
      · exact hb₂ k i (by simpa only [Pi.add_apply, hz, zero_add] using hk)
      · exact hb₁ k i hz
    · intro t ht
      obtain ⟨e₁, hE₁, hz₁, he₁⟩ := hr₁ t ht
      obtain ⟨e₂, hE₂, hz₂, he₂⟩ := hr₂ t ht
      refine ⟨e₁+e₂, ?_, fun hn => by rw [hz₁ hn, hz₂ hn, add_zero], ?_⟩
      · rw [add_mul]
        exact lateFlightFree_addBox hE₁ hE₂
      · filter_upwards [he₁, he₂] with k hk₁ hk₂
        funext i
        simp only [Pi.add_apply, hk₁, hk₂, mul_add]
        ring
  | congr _ he ih =>
    obtain ⟨v, hv, hb, hr⟩ := ih
    refine ⟨v, hv, hb, fun t ht => ?_⟩
    obtain ⟨e, hE, hz, hEv⟩ := hr t ht
    exact ⟨e, hE, hz, (he t).symm.trans hEv⟩
  | mono _ hle ih =>
    obtain ⟨v, hv, hb, hr⟩ := ih
    refine ⟨v, hv.mono le_rfl hle, hb, fun t ht => ?_⟩
    obtain ⟨e, hE, hz, hEv⟩ := hr t ht
    exact ⟨e, hE.mono le_rfl (mul_le_mul_of_nonneg_right hle hη), hz, hEv⟩

end QG.Scalar.Scattering
