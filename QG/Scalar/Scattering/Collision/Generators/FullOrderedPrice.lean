import QG.Scalar.Scattering.Collision.Generators.FullOrderedCore
import QG.Scalar.Scattering.Collision.Generators.FullDegreePrice

/-! The energy prices of successive physical collisions multiply on the same energy band. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)

private theorem orderedEndProduct_comp {J L R : Type*} [Monoid R] (T : L → R) (f : J → L)
    {k : ℕ} (w : Fin k → J) :
    orderedEndProduct (fun j => T (f j)) w = orderedEndProduct T (fun i => f (w i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [orderedEndProduct]
    rw [ih]

private theorem orderedDegreeCore_price (hm : CubicMarkedCountBound p A)
    (N R : ℕ) {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, w i ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ᶠ D in 𝓝[>] (0 : ℝ), ∀ u : collisionCoreSubmodule x,
      boundedEnergy x D u → finiteCount x N u →
      ‖(orderedEndProduct (h.fixedDegreeCoreStep hreserve) w u : x.H.E)‖ ≤
        C * (D^(∑ i, (w i-2)) * (1+|Real.log D|)^b) * ‖u‖ := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, 0, Eventually.of_forall fun _ u _ _ => ?_⟩
    simp [orderedEndProduct]
  | succ k ih =>
    let w' (i : Fin k) := w i.castSucc
    obtain ⟨C, hC, b, hCbound⟩ := ih w' (fun i => hw i.castSucc)
    obtain ⟨δ, hδ, K, hK, j, hKbound⟩ :=
      h.exists_fixedDegreeCoreStep_small_price hreserve hm (w (Fin.last k))
    let L : ℝ := ((N+k*R : ℕ) : ℝ)+1
    refine ⟨K*L*C, by unfold L; positivity, j+b, ?_⟩
    filter_upwards [hCbound, Ioc_mem_nhdsGT hδ] with D hD hBand u hu hN
    let y := orderedEndProduct (h.fixedDegreeCoreStep hreserve) w' u
    let W := 1+|Real.log D|
    have hY := h.orderedDegreeCore_energy hreserve D u hu w'
    have hcount := h.orderedDegreeCore_count hreserve N R u hN w' (fun i => hw i.castSucc)
    have hstep := hKbound D hBand (N+k*R) y hY hcount
    rw [orderedEndProduct, Module.End.mul_apply]
    calc
      _ ≤ K * (D^(w (Fin.last k)-2) * W^j) * L * ‖y‖ := hstep
      _ ≤ K * (D^(w (Fin.last k)-2) * W^j) * L *
          (C * (D^(∑ i, (w' i-2)) * W^b) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (hD u hu hN)
          (by unfold L W; positivity [hBand.1])
      _ = _ := by
        rw [Fin.sum_univ_castSucc, pow_add D, pow_add (1+|Real.log D|)]
        dsimp only [w', W]
        ring

private theorem nat_degree_price_ge {k d : ℕ} (w : Fin k → ℕ)
    (hw : (d : ℤ) ≤ ∑ i, ((w i : ℤ)-2)) : d ≤ ∑ i, (w i-2) := by
  have hs : (∑ i : Fin k, ((w i : ℤ)-2)) ≤ ∑ i, ((w i-2 : ℕ) : ℤ) :=
    Finset.sum_le_sum fun i _ => by omega
  exact_mod_cast (hw.trans (hs.trans_eq (Nat.cast_sum _ _).symm))

/-- Every retained Taylor power of order at least two has the hard external energy
order after inserting the two fixed sector supports. The constants are uniform
over their vectors, compact input supports, and any hard regions containing them. -/
theorem exists_truncatedCoreStep_hard_pairing_price (hm : CubicMarkedCountBound p A)
    {r s k : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ,
      ∀ᶠ D in 𝓝[>] (0 : ℝ), ∀ {P Q : ∀ n, Set (Shell n)}
        {U : Set (Shell r)} {V : Set (Shell s)},
      Hard U V → (∀ n, IsCompact (P n)) → (∀ n ≠ r, P n = ∅) →
      (∀ n ≠ s, Q n = ∅) → (∀ a ∈ P r, c.hbar • a ∈ U) → (∀ a ∈ Q s, c.hbar • a ∈ V) →
      ∀ (u : collisionCoreSubmodule x) (v : x.H.E),
      CollisionWaveSupported x P u → CollisionWaveSupported x Q v →
      boundedEnergy x D u → finiteCount x r u →
      ‖⟪v, ((h.truncatedCoreStep hreserve (r+s) ^ k) u : x.H.E)⟫_ℂ‖ ≤
        C * (D^(r+s) * (1+|Real.log D|)^b) * ‖u‖ * ‖v‖ := by
  let R := r+s+2
  let J := Fin k → Fin (r+s+3)
  have hw (w : J) (i : Fin k) : (w i : ℕ) ≤ R := by
    have h' := (w i).isLt
    dsimp only [R]
    omega
  choose C hC b hbound using fun w : J =>
    h.orderedDegreeCore_price hreserve hm r R (fun i => (w i : ℕ)) (hw w)
  have hbound' := eventually_all.mpr hbound
  refine ⟨∑ w : J, C w, Finset.sum_nonneg fun w _ => hC w, ∑ w : J, b w, ?_⟩
  filter_upwards [hbound', Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with D hD hBand P Q U V hUV hP hP' hQ hU hV u v hu hv huD huN
  let W := 1+|Real.log D|
  have hW : 1 ≤ W := le_add_of_nonneg_right (abs_nonneg _)
  have hz (n : ℕ) (hn : r < n) : P n = ∅ := hP' n (ne_of_gt hn)
  have hterm (w : J) :
      ‖⟪v, (orderedEndProduct (h.fixedDegreeCoreStep hreserve) (fun i => (w i : ℕ)) u : x.H.E)⟫_ℂ‖ ≤
        C w * (D^(r+s) * W^(∑ t : J, b t)) * ‖u‖ * ‖v‖ := by
    by_cases hl : (∑ i : Fin k, ((w i : ℤ)-2)) < (r : ℤ)+s
    · rw [h.hard_orderedDegreeCore_eq_zero hreserve (fun i => (w i : ℕ)) (hw w)
        hk hr hs hUV hP hz hP' hQ hU hV hl u hu hv, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hC w) (by unfold W; positivity [hBand.1]))
        (norm_nonneg _)) (norm_nonneg _)
    · have he : r+s ≤ ∑ i, ((w i : ℕ)-2) :=
        nat_degree_price_ge (fun i => (w i : ℕ)) (by exact_mod_cast le_of_not_gt hl)
      have hPow := pow_le_pow_of_le_one hBand.1.le hBand.2 he
      have hlog : b w ≤ ∑ t : J, b t :=
        Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
      calc
        _ ≤ ‖v‖ * ‖(orderedEndProduct (h.fixedDegreeCoreStep hreserve) (fun i => (w i : ℕ)) u : x.H.E)‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (C w * (D^(∑ i, ((w i : ℕ)-2)) * W^(b w)) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (hD w u huD huN) (norm_nonneg _)
        _ ≤ ‖v‖ * (C w * (D^(r+s) * W^(∑ t : J, b t)) * ‖u‖) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hPow (pow_le_pow_right₀ hW hlog) (by unfold W; positivity) (by positivity [hBand.1]))
            (hC w)) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
  rw [h.truncatedCoreStep_pow_ordered hreserve (r+s) k (by omega)]
  change ‖⟪v, ((∑ w : J, orderedEndProduct
    (fun j : Fin (r+s+3) => h.fixedDegreeCoreStep hreserve j) w) u : x.H.E)⟫_ℂ‖ ≤ _
  simp only [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, inner_sum, orderedEndProduct_comp]
  calc
    _ ≤ ∑ w : J, ‖⟪v, (orderedEndProduct (h.fixedDegreeCoreStep hreserve)
      (fun i => (w i : ℕ)) u : x.H.E)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ w : J, C w * (D^(r+s) * W^(∑ t : J, b t)) * ‖u‖ * ‖v‖ :=
      Finset.sum_le_sum fun w _ => hterm w
    _ = _ := by rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]


end FullCollisionCoreBounds
end QG.Scalar.Scattering
