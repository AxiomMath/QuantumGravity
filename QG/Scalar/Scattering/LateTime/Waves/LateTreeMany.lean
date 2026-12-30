import QG.Scalar.Scattering.LateTime.Waves.LateFlightFree
import QG.Scalar.Scattering.LateTime.Waves.FieldMany
import QG.Scalar.Scattering.Products.FieldPhaseSum

/-! Above the incident occupation, the regular tree flight retains
positive split phases with at least two groups. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel

open private lateFlightFree_zeroBox lateFlightFree_addBox
  from QG.Scalar.Scattering.LateTime.Waves.LateFlightFree

private theorem lateTreeMany_zeroProfile {m : ℕ} {δ D : ℝ} (hD : 0 ≤ D) :
    LateTreeProfile (0 : Sector m) δ D := by
  refine ⟨lateFlightFree_zeroBox hD, fun k l i => ?_⟩
  simpa only [Pi.zero_apply, sub_self, norm_zero] using mul_nonneg hD (norm_nonneg (k-l))

private theorem lateTreeMany_addProfile {m : ℕ} {δ D E : ℝ} {u v : Sector m}
    (hu : LateTreeProfile u δ D) (hv : LateTreeProfile v δ E) :
    LateTreeProfile (u+v) δ (D+E) := by
  refine ⟨lateFlightFree_addBox hu.toLateTreeBox hv.toLateTreeBox, ?_⟩
  intro k l i
  simp only [Pi.add_apply, add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hu.lip k l i) (hv.lip k l i))

private theorem lateTreeMany_zeroPhase {m : ℕ} (c : Constants) (t : ℝ) :
    signedPhaseSector c t (0 : SignedPhasePartition m → Sector m) = 0 := by
  funext k i
  simp [signedPhaseSector]

/-- The regular part on each higher occupation is supported on positive
signed partitions with at least two groups and a genuine split. The
remaining Lebesgue-a.e. error has box bound `D*η` at every late date. -/
theorem LateTreeFlight.many (c : Constants) {n m : ℕ} {a b δ η D : ℝ} {u : ℝ → Sector m}
    (h : LateTreeFlight n a b δ η u D) (hn : 2 ≤ n) (hm : n < m) (ha : 0 < a) (hη : 0 ≤ η) :
    ∃ f : SignedPhasePartition m → Sector m,
      (∀ p, LateTreeProfile (f p) δ D) ∧ (∀ p, ¬ FieldMany p → f p = 0) ∧
        ∀ t, 1 ≤ |t| * η^6 → ∃ e : Sector m,
          LateTreeBox e δ (D*η) ∧ u t =ᵐ[volume] signedPhaseSector c t f + e := by
  classical
  induction h with
  | @mode ρ v D hD hp hb =>
    by_cases hρ : Function.Surjective ρ
    · obtain ⟨π, hπ, hPhase⟩ := late_group_partition c hρ
      have hMany : FieldMany π := ⟨n, hπ, hn, hm⟩
      let f (p : SignedPhasePartition m) := if p = π then v else 0
      refine ⟨f, ?_, ?_, ?_⟩
      · intro p
        by_cases he : p = π
        · simpa only [f, ite_eq_left he] using hp
        · simpa only [f, ite_eq_right he] using (lateTreeMany_zeroProfile (m := m) (δ := δ) hD)
      · intro p hNot
        have hpπ : p ≠ π := by
          rintro rfl
          exact hNot hMany
        exact ite_eq_right hpπ
      · intro t _
        refine ⟨0, lateFlightFree_zeroBox (mul_nonneg hD hη), Eventually.of_forall fun k => ?_⟩
        funext i
        simp only [lateGroupMode, hPhase, Pi.add_apply, Pi.zero_apply, add_zero, signedPhaseSector]
        rw [Finset.sum_eq_single_of_mem π (Finset.mem_univ _)]
        · simp [f]
        · intro p _ hpπ
          simp only [f, ite_eq_right hpπ, Pi.zero_apply, mul_zero]
    · have hZero (t : ℝ) : lateGroupMode ρ v t = 0 := by
        funext k i
        have hz : v k i = 0 := not_ne_iff.mp fun hn => hρ (hb.onto ha hn)
        simp only [lateGroupMode, hz, mul_zero, Pi.zero_apply]
      refine ⟨0, fun _ => lateTreeMany_zeroProfile hD, fun _ _ => rfl, ?_⟩
      intro t _
      exact ⟨0, lateFlightFree_zeroBox (mul_nonneg hD hη), Eventually.of_forall fun k => by
        rw [hZero, lateTreeMany_zeroPhase, add_zero]⟩
  | @error v D hD _ _ he =>
    exact ⟨0, fun _ => lateTreeMany_zeroProfile hD, fun _ _ => rfl,
      fun t ht => ⟨v t, he t ht, Eventually.of_forall fun k => by
        rw [lateTreeMany_zeroPhase, zero_add]⟩⟩
  | @add u₁ u₂ D₁ D₂ _ _ ih₁ ih₂ =>
    obtain ⟨f₁, hf₁, hs₁, hr₁⟩ := ih₁
    obtain ⟨f₂, hf₂, hs₂, hr₂⟩ := ih₂
    refine ⟨f₁+f₂, fun p => lateTreeMany_addProfile (hf₁ p) (hf₂ p), ?_, ?_⟩
    · intro p hp
      simp only [Pi.add_apply, hs₁ p hp, hs₂ p hp, add_zero]
    · intro t ht
      obtain ⟨e₁, hE₁, he₁⟩ := hr₁ t ht
      obtain ⟨e₂, hE₂, he₂⟩ := hr₂ t ht
      refine ⟨e₁+e₂, ?_, ?_⟩
      · rw [add_mul]
        exact lateFlightFree_addBox hE₁ hE₂
      · filter_upwards [he₁, he₂] with k hk₁ hk₂
        funext i
        simp only [Pi.add_apply, hk₁, hk₂, signedPhaseSector, mul_add, Finset.sum_add_distrib]
        abel
  | congr _ he ih =>
    obtain ⟨f, hf, hs, hr⟩ := ih
    refine ⟨f, hf, hs, fun t ht => ?_⟩
    obtain ⟨e, hE, hRep⟩ := hr t ht
    exact ⟨e, hE, (he t).symm.trans hRep⟩
  | mono _ hle ih =>
    obtain ⟨f, hf, hs, hr⟩ := ih
    refine ⟨f, fun p => (hf p).mono le_rfl hle, hs, fun t ht => ?_⟩
    obtain ⟨e, hE, hRep⟩ := hr t ht
    exact ⟨e, hE.mono le_rfl (mul_le_mul_of_nonneg_right hle hη), hRep⟩

end QG.Scalar.Scattering
