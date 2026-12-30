import QG.Scalar.Scattering.DatedPackets.DatedLegFloor
import QG.Scalar.Scattering.Products.FieldGroupSupport
import QG.Scalar.Scattering.Products.FieldGroupUniform

/-! Support and bounded-set estimates for normalized dated products. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private fieldJoinSupport_join fieldJoinSupport_flight
  from QG.Scalar.Scattering.DatedPackets.FieldJoinSupport
open private floor_wave from QG.Scalar.Scattering.DatedPackets.DatedLegFloor
open private fieldProductList from QG.Scalar.Scattering.Products.FieldProduct
open private fieldProductList_bound from QG.Scalar.Scattering.Products.FieldGroupUniform

/-- Dating and joining the factors adds their energy ceilings and
preserves the common strict leg floor. The finite join also bounds the
occupation by the sum of the count cutoffs. -/
theorem late_group_floor {c : Constants} {x : Realized c} {n : ℕ}
    (p : Packets x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (r : ℕ)
    {δ E : ℝ} (v : Fin n → x.H.E) (hv : ∀ i, datedLegFloor S δ (v i) = v i)
    (he : ∀ i, boundedEnergy x E (v i)) (t : ℝ) :
    let u := fieldNormalized (x := x) S r v t
    u ∈ orderedLow S (r*n) ∧ boundedEnergy x ((n : ℝ)*E) u ∧ datedLegFloor S δ u = u := by
  classical
  intro u
  let P := datedLegFloor S δ
  let A (m : ℕ) (k : Shell m) : Prop := ∀ i, δ < ‖k i‖
  have hWave (m : ℕ) (y : x.H.E) : ∀ᵐ k ∂volume, S.wave m (P y) k =
      @ite _ (A m k) (Classical.propDecidable _) (S.wave m y k) 0 := by
    filter_upwards [floor_wave S δ m y] with k hk
    exact hk.trans (congrArg (fun d => @ite _ (A m k) d (S.wave m y k) 0)
      (Subsingleton.elim _ _))
  have hJoin (a b : ℕ) {y z : x.H.E} (hy : P y = y) (hz : P z = z) :
      P (fieldJoin S a b (orderedPure y z)) = fieldJoin S a b (orderedPure y z) := by
    refine fieldJoinSupport_join S P P P A A A hWave hWave hWave ?_ ?_ a b hy hz
    · intro i j k hi hj l
      cases l using Fin.addCases with
      | left l => exact hi l
      | right l => exact hj l
    · intro m σ k
      exact (σ.surjective.forall (p := fun i => δ < ‖k i‖)).symm
  let w : Fin n → x.H.E := fun i => fieldFlight x t (v i)
  have hw (i : Fin n) : P (w i) = w i :=
    fieldJoinSupport_flight S hF P A hWave t (hv i)
  have hList (L : List (Fin n)) : P (fieldProductList S r w L) = fieldProductList S r w L := by
    induction L with
    | nil => exact (datedLegFloor_projection p S hF δ).2.2.1
    | cons i L ih => exact hJoin (r*L.length) r ih (hw i)
  have hFloor : datedLegFloor S δ (fieldGroup (x := x) S r v t) =
      fieldGroup (x := x) S r v t :=
    hList ((Finset.univ : Finset (Fin n)).sort (· ≤ ·))
  have hLow : fieldGroup (x := x) S r v t ∈ orderedLow S (r*n) := by
    simpa only [fieldGroup, Finset.card_univ, Fintype.card_fin] using
      fieldProduct_low S r w Finset.univ
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [u, fieldNormalized]
    rw [← Complex.coe_smul]
    exact (orderedLow S (r*n)).smul_mem _ hLow
  · dsimp only [u, fieldNormalized, boundedEnergy]
    rw [ContinuousLinearMap.map_smul_of_tower, fieldGroup_energy_fixed S hF r v t he]
  · dsimp only [u, fieldNormalized]
    rw [ContinuousLinearMap.map_smul_of_tower, hFloor]

/-- On bounded tuples, one constant bounds both the normalized group
and its change per unit input change, uniformly in the flight date. -/
theorem late_group_bound {c : Constants} {x : Realized c}
    (S : Sectors x.H) (r n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ v : Fin n → x.H.E, (∀ i, ‖v i‖ ≤ K) → ∀ t,
      ‖fieldNormalized (x := x) S r v t‖ ≤ C ∧
      ∀ w : Fin n → x.H.E, (∀ i, ‖w i‖ ≤ K) → ∀ e ≥ (0 : ℝ),
        (∀ i, ‖v i - w i‖ ≤ e) →
        ‖fieldNormalized (x := x) S r v t - fieldNormalized (x := x) S r w t‖ ≤ C*e := by
  let L := (Finset.univ : Finset (Fin n)).sort (· ≤ ·)
  let a := (Real.sqrt (n.factorial : ℝ))⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  obtain ⟨C, hC, hBound, hDiff⟩ := fieldProductList_bound S r hK L
  refine ⟨a*C, mul_nonneg ha hC, ?_⟩
  intro v hv t
  let fly (y : Fin n → x.H.E) (i : Fin n) := fieldFlight x t (y i)
  have hFly (y : Fin n → x.H.E) (hy : ∀ i, ‖y i‖ ≤ K) (i : Fin n) :
      ‖fly y i‖ ≤ K := (fieldFlight_norm_le x t _).trans (hy i)
  constructor
  · change ‖a • fieldProductList S r (fly v) L‖ ≤ a*C
    rw [norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hBound _ (hFly v hv)) ha
  · intro w hw e he hVW
    have hFlyDiff (i : Fin n) : ‖fly v i - fly w i‖ ≤ e := by
      dsimp only [fly]
      rw [← map_sub]
      exact (fieldFlight_norm_le x t _).trans (hVW i)
    change ‖a • fieldProductList S r (fly v) L - a • fieldProductList S r (fly w) L‖ ≤ (a*C)*e
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hDiff _ _ (hFly v hv) (hFly w hw) e he hFlyDiff) ha

end QG.Scalar.Scattering
