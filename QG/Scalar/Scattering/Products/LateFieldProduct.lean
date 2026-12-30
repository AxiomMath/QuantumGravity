import QG.Scalar.Scattering.Products.FieldGroupOutput
import QG.Scalar.Scattering.Products.LateFieldJoin

/-! Uniform profile budgets for finite normalized field products. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

private def lateFieldProduct_vacPrice {H : Hilbert} (S : Sectors H) : ℝ :=
  max 1 ‖S.wave 0 S.vac 0 Fin.elim0‖

private theorem lateFieldProduct_vacPrice_nonneg {H : Hilbert} (S : Sectors H) :
    0 ≤ lateFieldProduct_vacPrice S := zero_le_one.trans (le_max_left _ _)

private theorem lateFieldProduct_vac {H : Hilbert} (S : Sectors H) (a b δ η : ℝ) :
    LateColourFlight S 0 a b δ η (fun _ => S.vac) (lateFieldProduct_vacPrice S) := by
  intro m
  have hPrice := lateFieldProduct_vacPrice_nonneg S
  cases m with
  | zero =>
    have hp : LateTreeProfile (S.wave 0 S.vac) δ (lateFieldProduct_vacPrice S) := by
      refine ⟨⟨?_, fun _ _ _ j => Fin.elim0 j⟩, ?_⟩
      · intro k i
        rw [Subsingleton.elim k (0 : Shell 0), Subsingleton.elim i Fin.elim0]
        exact le_max_right _ _
      · intro k q i
        rw [Subsingleton.elim k q, sub_self, norm_zero, sub_self, norm_zero, mul_zero]
    have hb : LateGroupBand (id : Fin 0 → Fin 0) (S.wave 0 S.vac) a b := fun _ _ _ j => Fin.elim0 j
    refine (LateTreeFlight.mode hPrice hp hb).congr fun t => Eventually.of_forall fun k => ?_
    funext i
    simp [lateGroupMode, lateGroupPhase, cis]
  | succ m =>
    have hVac : orderedCount S 0 S.vac = S.vac := by
      rw [← orderedPower_zero S 0, orderedCount_power]
    refine (LateTreeFlight.zero.mono hPrice).congr fun _ => ?_
    have hWave := orderedCount_wave_other S (Nat.succ_ne_zero m) S.vac
    rw [hVac] at hWave
    exact hWave.symm

private theorem late_field_product {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (r n k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b δ η D : ℝ}, 0 ≤ D → ∀ (v : Fin n → x.H.E),
      (∀ i, v i ∈ orderedLow S r) →
      (∀ i m, ∃ u : Sector m, LateTreeProfile u δ D ∧ LateGroupBand (fun _ => (0 : Fin 1)) u a b ∧
        ∀ t, S.wave m (fieldFlight x t (v i)) =ᵐ[volume] lateGroupMode (fun _ => (0 : Fin 1)) u t) →
      ∀ A : Finset (Fin n), A.card = k →
        LateColourFlight S k a b δ η
          (fun t => fieldProduct S r (fun i => fieldFlight x t (v i)) A) (C*D^k) := by
  classical
  induction k with
  | zero =>
    refine ⟨lateFieldProduct_vacPrice S, lateFieldProduct_vacPrice_nonneg S, ?_⟩
    intro a b δ η D hD v hv hp A hA
    rw [Finset.card_eq_zero.mp hA]
    simpa only [fieldProduct_empty, pow_zero, mul_one] using lateFieldProduct_vac S a b δ η
  | succ k ih =>
    obtain ⟨C, hC, hProduct⟩ := ih
    obtain ⟨L, hL, hJoin⟩ := late_field_join S (r*k) r k
    refine ⟨L*C, mul_nonneg hL hC, ?_⟩
    intro a b δ η D hD v hv hp A hA
    have hPos : 0 < A.card := by rw [hA]; exact Nat.succ_pos k
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hPos
    have hCard : (A.erase i).card = k := by rw [Finset.card_erase_of_mem hi, hA, Nat.succ_sub_one]
    have hSmall := hProduct (a := a) (b := b) (δ := δ) (η := η) hD v hv hp (A.erase i) hCard
    have hJoined := hJoin (mul_nonneg hC (pow_nonneg hD _)) hD hSmall (hp i)
    have hValue (t : ℝ) : fieldProduct S r (fun j => fieldFlight x t (v j)) A =
        fieldJoin S (r*k) r (orderedPure
          (fieldProduct S r (fun j => fieldFlight x t (v j)) (A.erase i)) (fieldFlight x t (v i))) := by
      simpa only [Finset.insert_erase hi, hCard] using
        fieldProduct_insert S r (fun j => fieldFlight_low S hF t (hv j)) (Finset.notMem_erase i A)
    rw [show L*(C*D^k)*D = (L*C)*D^(k+1) by rw [pow_succ]; ring] at hJoined
    simpa only [← hValue] using hJoined

/-- The normalized product admits a common budget in every occupation, with
one power of the input profile bound for each selected field. -/
theorem late_field_normalized {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (r n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b δ η D : ℝ}, 0 ≤ D → ∀ (v : Fin n → x.H.E),
      (∀ i, v i ∈ orderedLow S r) →
      (∀ i m, ∃ u : Sector m, LateTreeProfile u δ D ∧ LateGroupBand (fun _ => (0 : Fin 1)) u a b ∧
        ∀ t, S.wave m (fieldFlight x t (v i)) =ᵐ[volume] lateGroupMode (fun _ => (0 : Fin 1)) u t) →
      LateColourFlight S n a b δ η (fieldNormalized (x := x) S r v) (C*D^n) := by
  obtain ⟨L, hL, hProduct⟩ := late_field_product S hF r n n
  let α := (Real.sqrt (n.factorial : ℝ))⁻¹
  refine ⟨‖(α : ℂ)‖*L, mul_nonneg (norm_nonneg _) hL, ?_⟩
  intro a b δ η D hD v hv hp
  have h := hProduct (a := a) (b := b) (δ := δ) (η := η) hD v hv hp Finset.univ (by simp)
  have hNormalized (t : ℝ) : fieldNormalized (x := x) S r v t =
      (α : ℂ) • fieldProduct S r (fun i => fieldFlight x t (v i)) Finset.univ :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) α _
  simpa only [← hNormalized, mul_assoc] using h.smul (α : ℂ)

end QG.Scalar.Scattering
