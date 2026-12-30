import QG.Scalar.Scattering.Collision.Occupation.PairEnergyFixedBound
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkCountBound
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

/-- The block law supported on the two-body diagonal. -/
def pairOnlyBlock (M : KernelRS 2 2) : BlockLaw := fun r s =>
  if h : (r, s) = (2, 2) then cast (congrArg (fun d : ℕ × ℕ => KernelRS d.1 d.2) h.symm) M
  else 0

@[simp] theorem pairOnlyBlock_two_two (M : KernelRS 2 2) : pairOnlyBlock M 2 2 = M := by
  simp [pairOnlyBlock]

private theorem number_sector_norm_sq_hasSum (u : x.H.E) :
    HasSum (fun n : ℕ => ‖x.F.number.P {((n : ℕ) : ℝ)} u‖^2) (‖u‖^2) := by
  have h := Complex.reCLM.hasSum (x.F.inner u u)
  change HasSum (fun n => (sectorInner (x.F.wave n u) (x.F.wave n u)).re) (Complex.re ⟪u, u⟫_ℂ) at h
  simp only [sectorInner_projected] at h
  have hnorm : Complex.re ⟪u, u⟫_ℂ = ‖u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  rw [hnorm] at h
  exact h


private theorem sum_diagonal_sector_norms_le (u v : x.H.E) (L : ℕ) :
    (∑ a ∈ Finset.range L, ‖x.F.number.P {(a : ℝ)} u‖ * ‖x.F.number.P {(a : ℝ)} v‖) ≤
      ‖u‖ * ‖v‖ := by
  let U (w : x.H.E) (a : ℕ) := ‖x.F.number.P {(a : ℝ)} w‖
  have hU (w : x.H.E) : (∑ a ∈ Finset.range L, U w a ^ 2) ≤ ‖w‖^2 := by
    rw [← (number_sector_norm_sq_hasSum w).tsum_eq]
    exact (number_sector_norm_sq_hasSum w).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc
    _ ≤ (∑ a ∈ Finset.range L, U u a ^ 2) * (∑ a ∈ Finset.range L, U v a ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ (U u) (U v)
    _ ≤ ‖u‖^2 * ‖v‖^2 := mul_le_mul (hU u) (hU v) (by unfold U; positivity) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

private theorem sum_diagonal_spectator (a b : ℕ) (X : ℝ) :
    (∑ n ∈ Finset.range (min a b + 1), if a = b ∧ n = a-2 then X else 0) =
      if a = b then X else 0 := by
  by_cases h : a = b
  · have hn : a-2 ∈ Finset.range (min a b+1) := Finset.mem_range.mpr (by omega)
    simp only [h, eq_self, true_and, ite_eq_left]
    rw [Finset.sum_eq_single_of_mem (b-2) (by simpa only [h] using hn)]
    · simp
    · intro n _ hn'
      simp [hn']
  · simp [h]

set_option maxHeartbeats 800000 in
/-- The canonical pair core bound at one energy cut, retaining the
explicit constant from the fixed-spectator estimates. -/
theorem pairOnlyBlock_count_bound_at (p : Packets x) (M : KernelRS 2 2)
    (D : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hfixed : ∀ (N : BlockLaw), N 2 2 = M →
      ∀ n (u v : x.H.E), boundedEnergy x (max D 0) u → boundedEnergy x (max D 0) v →
        ‖lifted p N 2 2 n u v‖ ≤ K * max D 0 * ((n+1 : ℕ) : ℝ) *
          ‖x.F.number.P {((2+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((2+n : ℕ) : ℝ)} v‖) :
    CollisionLiftBoundAt p (pairOnlyBlock M) D (K * max D 0) := by
  let E := max D 0
  have hE : 0 ≤ E := le_max_right _ _
  intro N u v hu hv huN
  let P := pairOnlyBlock M
  let W := K * E * ((N : ℝ) + 1)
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
  rw [collisionCoreElement_eq p P u v huL hvL]
  let U (a : ℕ) := ‖x.F.number.P {(a : ℝ)} (u : x.H.E)‖
  let V (b : ℕ) := ‖x.F.number.P {(b : ℝ)} (v : x.H.E)‖
  have hterm (a b n : ℕ) (hn : n ∈ Finset.range (min a b + 1)) :
      ‖lifted p P (a-n) (b-n) n u v‖ ≤ if a = b ∧ n = a-2 then W * U a * V b else 0 := by
    have hnn := Finset.mem_range.mp hn
    have hnA : a-n+n = a := by omega
    have hnB : b-n+n = b := by omega
    have rhs₀ : 0 ≤ W * U a * V b := by unfold U V; positivity
    have rhs_nonneg : 0 ≤ (if a = b ∧ n = a-2 then W * U a * V b else 0) := by
      split <;> positivity
    by_cases haN : a ≤ N
    · by_cases h22 : (a-n, b-n) = (2,2)
      · obtain ⟨h2a, h2b⟩ := Prod.ext_iff.mp h22
        change a-n = 2 at h2a
        change b-n = 2 at h2b
        have h : a = b ∧ n = a-2 := by omega
        rw [ite_eq_left h, h2a, h2b]
        have hf := hfixed P (pairOnlyBlock_two_two M) n u v hU hV
        have hea : 2+n = a := by omega
        have heb : 2+n = b := by omega
        have hf' : ‖lifted p P 2 2 n u v‖ ≤ K * E * ((n+1 : ℕ) : ℝ) * U a * V b := by
          simpa only [U, V, ← hea, ← heb] using hf
        refine hf'.trans ?_
        unfold W
        gcongr
        exact_mod_cast (show n+1 ≤ N+1 by omega)
      · rw [lifted_zero_block p P _ _ _ _ _ (by simp [P, pairOnlyBlock, h22]), norm_zero]
        exact rhs_nonneg
    · have hz : lifted p P (a-n) (b-n) n u v = 0 :=
        lifted_zero_wave (r := a-n) (s := b-n) (n := n) p P u v (.inl (by
          rw [hnA]
          exact (finiteCount_iff N (u : x.H.E)).mp huN a (lt_of_not_ge haN)))
      rw [hz, norm_zero]
      exact rhs_nonneg
  change ‖liftElement p P L u v‖ ≤ W * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖
  unfold liftElement
  calc
    _ ≤ ∑ a ∈ Finset.range (L+1), ∑ b ∈ Finset.range (L+1), ∑ n ∈ Finset.range (min a b + 1),
        ‖lifted p P (a-n) (b-n) n u v‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_sum_le _ _)
    _ ≤ ∑ a ∈ Finset.range (L+1), ∑ b ∈ Finset.range (L+1),
          if a = b then W * U a * V b else 0 := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      rw [← sum_diagonal_spectator]
      exact Finset.sum_le_sum fun n hn => hterm a b n hn
    _ = W * ∑ a ∈ Finset.range (L+1), U a * V a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_eq_single_of_mem a ha]
      · simp only [ite_true, mul_assoc]
      · intro b _ hab
        exact ite_eq_right (Ne.symm hab)
    _ ≤ _ := by
      rw [mul_assoc W ‖(u : x.H.E)‖ ‖(v : x.H.E)‖]
      exact mul_le_mul_of_nonneg_left
        (sum_diagonal_sector_norms_le (x := x) (u : x.H.E) (v : x.H.E) (L+1)) hW

/-- Normalized two-body Schur bounds on every finite lab-energy band imply
the canonical upper-count estimate for the isolated pair block. -/
theorem pairOnlyBlock_count_bound (p : Packets x) (M : KernelRS 2 2)
    (hm : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => M z.1 z.2 i j))
    (hSchur : ∀ D, PairFibreSchurBound (pairEnergyNormalizedKernel M) D) :
    CollisionLiftCountBound p (pairOnlyBlock M) := by
  intro D
  let E := max D 0
  have hE : 0 ≤ E := le_max_right _ _
  obtain ⟨K, hK, hfixed⟩ := exists_pair_energy_fixed_spectator_bound p M hm hE (hSchur E)
  exact ⟨K * E, by positivity, pairOnlyBlock_count_bound_at p M D hK hfixed⟩

private theorem lifted_eq_of_eq_block (p : Packets x) (M N : BlockLaw) (r s n : ℕ)
    (u v : x.H.E) (h : M r s = N r s) :
    lifted p M r s n u v = lifted p N r s n u v := by simp [lifted, h]

private theorem lifted_signed_split (p : Packets x) (A : CollisionData) (r s n : ℕ) (u v : x.H.E) :
    lifted p (prescribedBlock A c false) r s n u v =
      lifted p (pairOnlyBlock (pairKernel A c false)) r s n u v +
        lifted p (originalMarkBlock A c) r s n u v := by
  by_cases h22 : (r,s) = (2,2)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h22
    rw [lifted_zero_block p (originalMarkBlock A c) _ _ _ _ _ (by simp [originalMarkBlock]), add_zero]
    exact lifted_eq_of_eq_block p _ _ 2 2 n u v (by simp [prescribedBlock])
  by_cases h23 : (r,s) = (2,3)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h23
    rw [lifted_zero_block p (pairOnlyBlock (pairKernel A c false)) _ _ _ _ _ (by simp [pairOnlyBlock]), zero_add]
    exact lifted_eq_of_eq_block p _ _ 2 3 n u v (by simp [prescribedBlock])
  by_cases h32 : (r,s) = (3,2)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h32
    rw [lifted_zero_block p (pairOnlyBlock (pairKernel A c false)) _ _ _ _ _ (by simp [pairOnlyBlock]), zero_add]
    exact lifted_eq_of_eq_block p _ _ 3 2 n u v (by simp [prescribedBlock])
  have hp : prescribedBlock A c false r s = 0 := by
    unfold prescribedBlock
    split <;> simp_all
  rw [lifted_zero_block p _ _ _ _ _ _ hp,
      lifted_zero_block p (pairOnlyBlock (pairKernel A c false)) _ _ _ _ _ (by simp [pairOnlyBlock, h22]),
      lifted_zero_block p (originalMarkBlock A c) _ _ _ _ _ (by simp [originalMarkBlock, h23, h32]),
      add_zero]

theorem signed_count_bound_add (p : Packets x) (A : CollisionData) {D K L : ℝ}
    (hpair : CollisionLiftBoundAt p (pairOnlyBlock (pairKernel A c false)) D K)
    (hmark : CollisionLiftBoundAt p (originalMarkBlock A c) D L) :
    CollisionLiftBoundAt p (prescribedBlock A c false) D (K+L) := by
  intro N u v hu hv huN
  have hsplit :
      collisionCoreElement p (prescribedBlock A c false) u v =
        collisionCoreElement p (pairOnlyBlock (pairKernel A c false)) u v +
          collisionCoreElement p (originalMarkBlock A c) u v := by
    simp only [collisionCoreElement, liftElement, lifted_signed_split, Finset.sum_add_distrib]
  rw [hsplit]
  calc
    _ ≤ ‖collisionCoreElement p (pairOnlyBlock (pairKernel A c false)) u v‖ +
        ‖collisionCoreElement p (originalMarkBlock A c) u v‖ := norm_add_le _ _
    _ ≤ K * ((N : ℝ) + 1) * ‖u‖ * ‖v‖ + L * ((N : ℝ) + 1) * ‖u‖ * ‖v‖ :=
      add_le_add (hpair N u v hu hv huN) (hmark N u v hu hv huN)
    _ = _ := by ring

/-- The auxiliary pair-and-original-mark prescription satisfies the count
bound when the normalized pair kernel has the stated Schur bounds. -/
theorem signed_count_bound_of_pair_energy_schur (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio)
    (hSchur : ∀ D, PairFibreSchurBound (pairEnergyNormalizedKernel (pairKernel A c false)) D) :
    CollisionLiftCountBound p (prescribedBlock A c false) := by
  intro D
  obtain ⟨K, hK, hpair⟩ := pairOnlyBlock_count_bound p _ (measurable_pairKernel A c false) hSchur D
  obtain ⟨L, hL, hmark⟩ := originalMarkBlock_count_bound p A hA D
  exact ⟨K+L, add_nonneg hK hL, signed_count_bound_add p A hpair hmark⟩

end QG.Scalar.Scattering
