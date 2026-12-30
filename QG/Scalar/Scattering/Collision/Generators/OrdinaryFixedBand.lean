import QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree
import QG.Scalar.Scattering.Collision.Generators.OrdinaryDegreeTail
import QG.Scalar.Scattering.Collision.Generators.OrdinaryBandSum

/-! The exact fixed-degree price passes to the installed bounded energy-band operator. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel FullCollisionCoreBounds

/-- For each fixed degree the absolute Fock sum keeps the full valence-minus-two power. -/
theorem exists_ordinary_exact_band_sum (c : Constants) (d : ℕ) (hd : 5 ≤ d) :
    ∃ J : ℝ, 0 ≤ J ∧
      ∀ {x : Realized c} (p : Packets x) (A : CollisionData) (N : ℕ)
        (D : ℝ) (u v : x.H.E), 0 < D → c.vertex * D ≤ 1 →
        boundedEnergy x D u → boundedEnergy x D v →
        ‖liftElement p (higherOrdinaryBlock A c {d}) N u v‖ ≤
          J * ((c.vertex * D)^(d-2) * (1 + |Real.log (c.vertex * D)|)^((d-2)*d+d)) *
            ‖u‖ * ‖v‖ := by
  choose K hK hLift using fun a b (he : 5 ≤ 2+a+(2+b)) =>
    exists_ordinary_lifted_exact_degree c a b he
  let k (a b : ℕ) := if h : 5 ≤ 2+a+(2+b) then K a b h else 0
  have hk (a b : ℕ) : 0 ≤ k a b := by
    unfold k
    split
    · exact hK _ _ _
    · exact le_rfl
  let T := ∑ a ∈ Finset.range (d+1), ∑ b ∈ Finset.range (d+1), k a b
  have hT : 0 ≤ T := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hk a b
  let J := ((d : ℝ)+1) * T
  refine ⟨J, by unfold J; positivity, ?_⟩
  intro x p A N D u v hD hU hu hv
  let U := c.vertex * D
  let Z := U^(d-2) * (1 + |Real.log U|)^((d-2)*d+d)
  have hZ : 0 ≤ Z := by unfold Z U; positivity [vertex_pos c,hD]
  let F (m : ℕ) := if m = d then J*Z else 0
  have hF (m : ℕ) : 0 ≤ F m := by unfold F; split <;> positivity
  have hsum : HasSum F (J*Z) := hasSum_ite_eq d (J*Z)
  let C (j : ℕ × ℕ) := F (j.1+j.2) / ((j.1+j.2 : ℕ)+1 : ℝ)
  have hC (j : ℕ × ℕ) : 0 ≤ C j := div_nonneg (hF _) (by positivity)
  have ⟨hCs, htsum⟩ := arity_tsum_of_degree F hF hsum.summable
  have hentry (r s n : ℕ) :
      ‖lifted p (higherOrdinaryBlock A c {d}) r s n u v‖ ≤
        C (r,s) * ‖x.F.number.P {((r+n : ℕ) : ℝ)} u‖ *
          ‖x.F.number.P {((s+n : ℕ) : ℝ)} v‖ := by
    by_cases ha : 2 ≤ r ∧ 2 ≤ s
    · by_cases he : r+s = d
      · have hr : 2+(r-2) = r := by omega
        have hs : 2+(s-2) = s := by omega
        have hj : 5 ≤ 2+(r-2)+(2+(s-2)) := by rwa [hr, hs, he]
        have hest := hLift (r-2) (s-2) hj p A n D u v hD hU hu hv
        rw [hr, hs, he] at hest
        have hblock : higherOrdinaryBlock A c {d} r s = ordinaryBlock A c := by
          simp [higherOrdinaryBlock, he, hd]
        have hcoef : C (r,s) = T * Z := by
          unfold C F
          simp only [he, ite_true, J]
          field_simp
        rw [show lifted p (higherOrdinaryBlock A c {d}) r s n u v =
          lifted p (fun _ _ => ordinaryBlock A c) r s n u v by simp only [lifted, hblock],
          hcoef]
        refine hest.trans ?_
        have hKle : K (r-2) (s-2) hj ≤ T := by
          rw [← show k (r-2) (s-2) = K (r-2) (s-2) hj by unfold k; rw [dite_eq_left hj]]
          have hm (a : ℕ) (ha : a ≤ d) : a ∈ Finset.range (d+1) :=
            Finset.mem_range.mpr (by omega)
          exact (Finset.single_le_sum (fun j _ => hk _ j) (hm (s-2) (by omega))).trans
            (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun l _ => hk j l)
              (hm (r-2) (by omega)))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hKle hZ) (norm_nonneg _)) (norm_nonneg _)
      · rw [lifted_zero_block p _ _ _ _ u v (by simp [higherOrdinaryBlock, he]), norm_zero]
        positivity
    · rw [lifted, ite_eq_right ha, norm_zero]
      positivity
  have hb := norm_liftElement_le_of_arity_bound p (higherOrdinaryBlock A c {d}) N u v C hC hCs hentry
  change (∑' j, C j) = ∑' m, F m at htsum
  rwa [htsum, hsum.tsum_eq] at hb

open private collisionBandLinear collisionBandLinear_bound
  from QG.Scalar.Scattering.Collision.Generators.CollisionBandPerturbation
open private higherOrdinaryBlock_liftIntegrable_of_univ
  from QG.Scalar.Scattering.Collision.Generators.OrdinaryDegreeTail
open private OrdinaryBandReserve.countBound from QG.Scalar.Scattering.Collision.Generators.OrdinaryDegreeTail

/-- The exact fixed-arity estimates bound the existing selected operator,
including every spectator occupation. -/
theorem FullCollisionCoreBounds.exists_selectedOrdinaryBand_exact_degree
    {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A) (d : ℕ) (hd : 5 ≤ d) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ D : ℝ, 0 < D → c.vertex * D ≤ 1 →
      ‖h.selectedOrdinaryBandOperator hreserve {d} D‖ ≤
        J * ((c.vertex * D)^(d-2) * (1 + |Real.log (c.vertex * D)|)^((d-2)*d+d)) := by
  obtain ⟨J, hJ, hband⟩ := exists_ordinary_exact_band_sum c d hd
  refine ⟨J, hJ, fun D hD hU => ?_⟩
  let B := J * ((c.vertex * D)^(d-2) * (1 + |Real.log (c.vertex * D)|)^((d-2)*d+d))
  have hB : 0 ≤ B := by unfold B; positivity [vertex_pos c, hD]
  have hB' : CollisionLiftBandBound p (higherOrdinaryBlock A c {d}) D B := by
    intro u v hu hv
    exact higherOrdinaryBlock_collisionCoreElement_le p A
      (fun N u v => hband p A N D u v hD hU) u v hu hv
  unfold selectedOrdinaryBandOperator collisionBandOperator
  exact LinearMap.opNorm_extendOfNorm_le (dense_collisionCore x).denseRange_val hB
    (collisionBandLinear_bound (symmetric_higherOrdinaryBlock A c {d})
      (higherOrdinaryBlock_liftIntegrable_of_univ h.integrable_ordinary {d})
      (OrdinaryBandReserve.countBound hreserve {d}) hB hB')


end QG.Scalar.Scattering
