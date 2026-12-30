import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkFixedBound
import QG.Scalar.Scattering.Collision.Generators.LiftCoreClosure

/-! The upper-count bound for the original marked transition and its adjoint. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

/-- The original reference marks in both orientations, with every other block zero. -/
def originalMarkBlock (A : CollisionData) (c : Constants) : BlockLaw := fun r s =>
  if h : (r, s) = (2, 3) then
    cast (congrArg (fun d : ℕ × ℕ => KernelRS d.1 d.2) h.symm) (marked A c false)
  else if h' : (r, s) = (3, 2) then
    cast (congrArg (fun d : ℕ × ℕ => KernelRS d.1 d.2) h'.symm)
      (fun (q : Shell 3) (p : Shell 2) j i => conj (marked A c false p q i j))
  else 0

@[simp] theorem originalMarkBlock_two_three (A : CollisionData) (c : Constants) :
    originalMarkBlock A c 2 3 = marked A c false := by simp [originalMarkBlock]

@[simp] theorem originalMarkBlock_three_two (A : CollisionData) (c : Constants) :
    originalMarkBlock A c 3 2 = fun q p j i => conj (marked A c false p q i j) := by
  simp [originalMarkBlock]

theorem symmetric_originalMarkBlock (A : CollisionData) (c : Constants) :
    SymmetricBlocks (originalMarkBlock A c) := by
  intro r s p q i j _
  by_cases h : (r, s) = (2, 3)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    simp
  by_cases h' : (r, s) = (3, 2)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h'
    simp
  have hs : (s, r) ≠ (2, 3) := fun h₁ => h' (congrArg Prod.swap h₁)
  have hs' : (s, r) ≠ (3, 2) := fun h₁ => h (congrArg Prod.swap h₁)
  simp [originalMarkBlock, h, h', hs, hs']

private theorem number_sector_norm_sq_hasSum (u : x.H.E) :
    HasSum (fun n : ℕ => ‖x.F.number.P {((n : ℕ) : ℝ)} u‖^2) (‖u‖^2) := by
  have h := Complex.reCLM.hasSum (x.F.inner u u)
  change HasSum (fun n => (sectorInner (x.F.wave n u) (x.F.wave n u)).re) (Complex.re ⟪u, u⟫_ℂ) at h
  simp only [sectorInner_projected] at h
  have hnorm : Complex.re ⟪u, u⟫_ℂ = ‖u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  rw [hnorm] at h
  exact h

private theorem sum_adjacent_sector_norms_le (u v : x.H.E) (L : ℕ) :
    (∑ a ∈ Finset.range L,
        ‖x.F.number.P {(a : ℝ)} u‖ * ‖x.F.number.P {((a+1 : ℕ) : ℝ)} v‖) ≤ ‖u‖ * ‖v‖ := by
  let U (a : ℕ) := ‖x.F.number.P {(a : ℝ)} u‖
  let V (a : ℕ) := ‖x.F.number.P {(a : ℝ)} v‖
  have hU : (∑ a ∈ Finset.range L, U a ^ 2) ≤ ‖u‖^2 := by
    rw [← (number_sector_norm_sq_hasSum u).tsum_eq]
    exact (number_sector_norm_sq_hasSum u).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  have hV : (∑ a ∈ Finset.range L, V (a+1) ^ 2) ≤ ‖v‖^2 := by
    rw [← (number_sector_norm_sq_hasSum v).tsum_eq,
      ← Finset.sum_image (f := fun a : ℕ => V a ^ 2) (g := Nat.succ) Nat.succ_injective.injOn]
    exact (number_sector_norm_sq_hasSum v).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc
    _ ≤ (∑ a ∈ Finset.range L, U a ^ 2) * (∑ a ∈ Finset.range L, V (a+1) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ U (fun a => V (a+1))
    _ ≤ ‖u‖^2 * ‖v‖^2 := mul_le_mul hU hV (by unfold V; positivity) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

private theorem sum_adjacent_pair_bound (u v : x.H.E) (L : ℕ) (W : ℝ) (hW : 0 ≤ W) :
    (∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
      (if b = a+1 then
        W * ‖x.F.number.P {(a : ℝ)} u‖ * ‖x.F.number.P {(b : ℝ)} v‖ else 0)) ≤
      W * ‖u‖ * ‖v‖ := by
  rw [mul_assoc]
  calc
    _ ≤ ∑ a ∈ Finset.range L,
          W * ‖x.F.number.P {(a : ℝ)} u‖ * ‖x.F.number.P {((a+1 : ℕ) : ℝ)} v‖ := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : a+1 ∈ Finset.range L
      · rw [Finset.sum_eq_single_of_mem (a+1) ha]
        · simp
        · intro b _ hb
          simp [hb]
      · have hz (b : ℕ) (hb : b ∈ Finset.range L) : b ≠ a+1 := by
          intro h
          exact ha (h ▸ hb)
        simp [Finset.sum_eq_zero fun b hb => ite_eq_right (hz b hb)]
        positivity
    _ = W * ∑ a ∈ Finset.range L,
        ‖x.F.number.P {(a : ℝ)} u‖ * ‖x.F.number.P {((a+1 : ℕ) : ℝ)} v‖ := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_adjacent_sector_norms_le u v L) hW

private theorem sum_adjacent_spectator (a b : ℕ) (X : ℝ) :
    (∑ n ∈ Finset.range (min a b + 1),
      ((if b = a+1 ∧ n = a-2 then X else 0) + (if a = b+1 ∧ n = b-2 then X else 0))) =
      (if b = a+1 then X else 0) + (if a = b+1 then X else 0) := by
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases h : b = a+1
    · have hn : a-2 ∈ Finset.range (min a b+1) := Finset.mem_range.mpr (by omega)
      simp only [h, eq_self, true_and, ite_eq_left]
      rw [Finset.sum_eq_single_of_mem (a-2) (by simpa only [h] using hn)]
      · simp
      · intro n _ hn'
        simp [hn']
    · simp [h]
  · by_cases h : a = b+1
    · have hn : b-2 ∈ Finset.range (min a b+1) := Finset.mem_range.mpr (by omega)
      simp only [h, eq_self, true_and, ite_eq_left]
      rw [Finset.sum_eq_single_of_mem (b-2) (by simpa only [h] using hn)]
      · simp
      · intro n _ hn'
        simp [hn']
    · simp [h]

set_option maxHeartbeats 800000 in
/-- A bound on one marked orientation at a fixed energy, with the square
root of the spectator count, controls both orientations on each upper-count cut. -/
theorem markedAdjoint_count_bound_at (p : Packets x) (M : BlockLaw)
    (hsym : SymmetricBlocks M)
    (hzero : ∀ r s, (r, s) ≠ (2, 3) → (r, s) ≠ (3, 2) → M r s = 0)
    {D B : ℝ} (hB : 0 ≤ B)
    (hfixed : ∀ (n : ℕ) (u v : x.H.E),
      boundedEnergy x (max D 0) u → boundedEnergy x (max D 0) v →
      ‖lifted p M 2 3 n u v‖ ≤ B * Real.sqrt ((n+1 : ℕ) : ℝ) *
        ‖x.F.number.P {((2+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((3+n : ℕ) : ℝ)} v‖) :
    CollisionLiftBoundAt p M D (2 * B) := by
  let E := max D 0
  intro N u v hu hv huN
  let W := B * ((N : ℝ) + 1)
  have hW : 0 ≤ W := by unfold W; positivity
  have hU : boundedEnergy x E u := (boundedEnergy_iff E (u : x.H.E)).mpr fun n =>
    ((boundedEnergy_iff D (u : x.H.E)).mp hu n).mono fun _ h hE => h ((le_max_left D 0).trans_lt hE)
  have hV : boundedEnergy x E v := (boundedEnergy_iff E (v : x.H.E)).mpr fun n =>
    ((boundedEnergy_iff D (v : x.H.E)).mp hv n).mono fun _ h hE => h ((le_max_left D 0).trans_lt hE)
  let L := max N v.property.choose
  have huL : finiteCount x L u := (finiteCount_iff L (u : x.H.E)).mpr fun n hn =>
    (finiteCount_iff N (u : x.H.E)).mp huN n ((le_max_left _ _).trans_lt hn)
  have hvL : finiteCount x L v := (finiteCount_iff L (v : x.H.E)).mpr fun n hn =>
    (finiteCount_iff v.property.choose (v : x.H.E)).mp v.property.choose_spec.choose_spec.2 n
      ((le_max_right _ _).trans_lt hn)
  rw [collisionCoreElement_eq p M u v huL hvL]
  let U (a : ℕ) := ‖x.F.number.P {(a : ℝ)} (u : x.H.E)‖
  let V (b : ℕ) := ‖x.F.number.P {(b : ℝ)} (v : x.H.E)‖
  have hterm (a b n : ℕ) (hn : n ∈ Finset.range (min a b + 1)) :
      ‖lifted p M (a-n) (b-n) n u v‖ ≤
        (if b = a+1 ∧ n = a-2 then W * U a * V b else 0) +
        (if a = b+1 ∧ n = b-2 then W * U a * V b else 0) := by
    have hnn := Finset.mem_range.mp hn
    have hnA : a-n+n = a := by omega
    have hnB : b-n+n = b := by omega
    have rhs₀ : 0 ≤ W * U a * V b := by unfold U V; positivity
    have rhs_nonneg : 0 ≤
        (if b = a+1 ∧ n = a-2 then W * U a * V b else 0) +
        (if a = b+1 ∧ n = b-2 then W * U a * V b else 0) := by
      exact add_nonneg (by split <;> positivity) (by split <;> positivity)
    by_cases haN : a ≤ N
    · have hbnd (h : n+1 ≤ a) : Real.sqrt ((n+1 : ℕ) : ℝ) ≤ (N : ℝ)+1 := by
        have hh : (((n+1 : ℕ) : ℝ)) ≤ (N : ℝ)+1 := by exact_mod_cast (show n+1 ≤ N+1 by omega)
        have hh' : 1 ≤ (N : ℝ)+1 := by
          linarith only [Nat.cast_nonneg (α := ℝ) N]
        rw [← Real.sqrt_sq (show 0 ≤ (N : ℝ)+1 by positivity)]
        exact Real.sqrt_le_sqrt (hh.trans (by nlinarith only [hh', sq_nonneg ((N : ℝ)+1-1)]))
      by_cases h23 : (a-n, b-n) = (2,3)
      · obtain ⟨h2, h3⟩ := Prod.ext_iff.mp h23
        change a-n = 2 at h2
        change b-n = 3 at h3
        have h : b = a+1 ∧ n = a-2 := by omega
        have h' : ¬(a = b+1 ∧ n = b-2) := by omega
        rw [ite_eq_left h, ite_eq_right h', add_zero, h2, h3]
        have hf := hfixed n u v hU hV
        have he₂ : 2+n = a := by omega
        have he₃ : 3+n = b := by omega
        rw [he₂, he₃] at hf
        refine hf.trans ?_
        unfold W
        gcongr
        exact hbnd (by omega)
      · by_cases h32 : (a-n, b-n) = (3,2)
        · obtain ⟨h3, h2⟩ := Prod.ext_iff.mp h32
          change a-n = 3 at h3
          change b-n = 2 at h2
          have h : a = b+1 ∧ n = b-2 := by omega
          have h' : ¬(b = a+1 ∧ n = a-2) := by omega
          rw [ite_eq_left h, ite_eq_right h', zero_add, h2, h3,
            lifted_adjoint p hsym 2 3 n (v : x.H.E) (u : x.H.E),
            Complex.norm_conj]
          have hf := hfixed n v u hV hU
          have he₂ : 2+n = b := by omega
          have he₃ : 3+n = a := by omega
          rw [he₂, he₃] at hf
          refine hf.trans ?_
          change B * √↑(n + 1) * V b * U a ≤ W * U a * V b
          rw [mul_right_comm (B * √↑(n + 1))]
          unfold W
          gcongr
          exact hbnd (by omega)
        · have hz : M (a-n) (b-n) = 0 := hzero _ _ h23 h32
          rw [lifted_zero_block p M _ _ _ _ _ hz, norm_zero]
          exact rhs_nonneg
    · have hz : lifted p M (a-n) (b-n) n u v = 0 :=
        lifted_zero_wave (r := a-n) (s := b-n) (n := n) p M u v (.inl (by
          rw [hnA]
          exact (finiteCount_iff N (u : x.H.E)).mp huN a (lt_of_not_ge haN)))
      rw [hz, norm_zero]
      exact rhs_nonneg
  change ‖liftElement p M L u v‖ ≤ (2 * B) * ((N : ℝ) + 1) * ‖u‖ * ‖v‖
  unfold liftElement
  calc
    _ ≤ ∑ a ∈ Finset.range (L+1), ∑ b ∈ Finset.range (L+1), ∑ n ∈ Finset.range (min a b + 1),
        ‖lifted p M (a-n) (b-n) n u v‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_sum_le _ _)
    _ ≤ ∑ a ∈ Finset.range (L+1), ∑ b ∈ Finset.range (L+1),
        ((if b = a+1 then W * U a * V b else 0) + (if a = b+1 then W * U a * V b else 0)) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      rw [← sum_adjacent_spectator]
      exact Finset.sum_le_sum fun n hn => hterm a b n hn
    _ ≤ W * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖ + W * ‖(v : x.H.E)‖ * ‖(u : x.H.E)‖ := by
      simp only [Finset.sum_add_distrib]
      have hup : (∑ a ∈ Finset.range (L+1), ∑ b ∈ Finset.range (L+1),
          if b = a+1 then W * U a * V b else 0) ≤ W * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖ :=
        sum_adjacent_pair_bound (x := x) (u : x.H.E) (v : x.H.E) (L+1) W hW
      refine add_le_add hup ?_
      rw [Finset.sum_comm]
      have hswap :
          (∑ b ∈ Finset.range (L+1), ∑ a ∈ Finset.range (L+1),
            if a = b+1 then W * U a * V b else 0) =
          ∑ b ∈ Finset.range (L+1), ∑ a ∈ Finset.range (L+1),
            if a = b+1 then W * V b * U a else 0 := by
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
          rw [mul_right_comm W (U a) (V b)]
      rw [hswap]
      exact sum_adjacent_pair_bound (x := x) (v : x.H.E) (u : x.H.E) (L+1) W hW
    _ = _ := by unfold W; change _ = (2 * B) * ((N : ℝ)+1) * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖; ring

/-- The original marked form has a single quadratic energy bound
on all finite lab-energy cuts. -/
theorem originalMarkBlock_count_bound_quadratic (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D, CollisionLiftBoundAt p (originalMarkBlock A c) D (K * (max D 0)^2) := by
  obtain ⟨K, hK, hfixed⟩ := exists_originalMark_fixed_spectator_bound p A hA
  refine ⟨2 * K, by positivity, fun D => ?_⟩
  have hzero (r s : ℕ) (h23 : (r, s) ≠ (2, 3)) (h32 : (r, s) ≠ (3, 2)) :
      originalMarkBlock A c r s = 0 := by simp [originalMarkBlock, h23, h32]
  have h := markedAdjoint_count_bound_at p (originalMarkBlock A c)
    (symmetric_originalMarkBlock A c) hzero (D := D) (B := K * (max D 0)^2)
    (by positivity) (fun n u v => hfixed _ (originalMarkBlock_two_three A c) n u v _
      (le_max_right _ _))
  simpa only [mul_assoc] using h

/-- The canonical core form of the original marked block has a fixed-energy
upper-count bound in the normalization of the given lift. -/
theorem originalMarkBlock_count_bound (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio) :
    CollisionLiftCountBound p (originalMarkBlock A c) := by
  obtain ⟨K, hK, h⟩ := originalMarkBlock_count_bound_quadratic p A hA
  exact fun D => ⟨K * (max D 0)^2, by positivity, h D⟩

end QG.Scalar.Scattering
