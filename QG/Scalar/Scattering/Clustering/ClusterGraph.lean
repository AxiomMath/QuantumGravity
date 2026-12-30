import QG.Scalar.Scattering.Clustering.ClusterEntire
import QG.Scalar.Scattering.Clustering.ClusterPropagation
import QG.Scalar.Scattering.Collision.Generators.CollisionCharge

/-! The actual full collision generator preserves count-entire vectors on a fixed energy band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Spectral

open private propSlice propSlice_hasSum propSlice_idem propagation_graph_inner
  from QG.Scalar.Scattering.Clustering.ClusterPropagation
open private exists_summable_number_distance from QG.Scalar.Scattering.Clustering.ClusterBarrier

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem clusterGraph_energy (g : GeneratorLaw p A true) {D : ℝ}
    {u y : x.H.E} (hu : boundedEnergy x D u) (hy : Graph x.K.operator u y) :
    boundedEnergy x D y := by
  have h := generator_charge g (measurable_fst (t := Iic D) measurableSet_Iic) hy
  rw [← x.F.totalEnergy _ measurableSet_Iic, hu] at h
  exact graphUnique h hy

private theorem clusterGraph_slice_support {D : ℝ} {v : x.H.E}
    (hv : boundedEnergy x D v) (i : ℕ) :
    boundedEnergy x D (propSlice x i v) ∧ finiteCount x i (propSlice x i v) := by
  simpa only [propSlice, radialNumber_singleton] using radialNumber_singleton_support x i hv

private theorem clusterGraph_weight {B : ℝ} (hB : 1 ≤ B) (i j : ℕ) :
    B^i * Real.exp (-(Real.log B + 1) * |(i : ℝ)-j|) ≤
      B^j * Real.exp (-|(j : ℝ)-i|) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hlog := Real.log_nonneg hB
  have hδ := mul_le_mul_of_nonneg_left (le_abs_self ((i : ℝ)-j)) hlog
  rw [abs_sub_comm (j : ℝ) (i : ℝ)]
  have hpow (k : ℕ) : Real.exp ((k : ℝ) * Real.log B) = B^k := by
    rw [Real.exp_nat_mul, Real.exp_log hB₀]
  rw [← hpow i, ← hpow j, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith only [hδ])

private theorem clusterGraph_count_le (j : ℕ) : (j : ℝ) + 1 ≤ (2 : ℝ)^j := by
  have h := Nat.choose_succ_le_two_pow j 1
  rw [Nat.choose_one_right] at h
  exact_mod_cast h

private theorem clusterGraph_columns (h : FullCollisionCoreBounds p A)
    (g : GeneratorLaw p A true) (hreserve : OrdinaryBandReserve p A)
    {D B : ℝ} (hD : 0 ≤ D) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : x.H.E) (j : ℕ) (z : x.H.E),
      boundedEnergy x D u → Graph x.K.operator (propSlice x j u) z →
      Summable (fun i : ℕ => B^i * ‖propSlice x i z‖) ∧
        (∑' i : ℕ, B^i * ‖propSlice x i z‖) ≤ C * ((2*B)^j * ‖propSlice x j u‖) := by
  let θ := Real.log B + 1
  have hθ : 0 ≤ θ := add_nonneg (Real.log_nonneg hB) zero_le_one
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨J, hJ, hJump⟩ := exists_collision_number_jump_bound h g hreserve hD hθ
  obtain ⟨L, hL, hDiag⟩ := prescribedBlock_true_count_bound p A h.ratio_eq h.mark_radius
    h.integrable_ordinary h.ordinary_bound D
  obtain ⟨K, hK, hDist⟩ := exists_summable_number_distance
  refine ⟨(L+J)*K, by positivity, ?_⟩
  intro u j z hu hz
  let v := propSlice x j u
  have hv := clusterGraph_slice_support hu j
  have hzE := clusterGraph_energy g hv.1 hz
  let price (i : ℕ) := (L+J) * ((2*B)^j * ‖v‖) * Real.exp (-|(j : ℝ)-i|)
  have hprice : Summable price := (hDist j).1.mul_left _
  have hbound (i : ℕ) : B^i * ‖propSlice x i z‖ ≤ price i := by
    let w := propSlice x i z
    have hw := clusterGraph_slice_support hzE i
    have hself : ⟪w,z⟫_ℂ = ⟪w,w⟫_ℂ := by
      have hMove := ContinuousLinearMap.adjoint_inner_right (propSlice x i) w z
      rw [(x.F.number.symm _ (measurableSet_singleton _)).adjoint_eq] at hMove
      rw [show propSlice x i w = w from propSlice_idem i z] at hMove
      exact hMove.symm
    have hnorm : ‖⟪w,z⟫_ℂ‖ = ‖w‖ * ‖w‖ := by
      rw [hself, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.ofReal_eq_complex_ofReal,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), pow_two]
    have hEntry : ‖⟪w,z⟫_ℂ‖ ≤
        ((L+J) * ((j : ℝ)+1) * Real.exp (-θ * |(j : ℝ)-i|) * ‖v‖) * ‖w‖ := by
      by_cases hij : i = j
      · subst i
        let a : collisionCoreSubmodule x := ⟨v, j, D, hv.1, hv.2⟩
        let b : collisionCoreSubmodule x := ⟨w, j, D, hw.1, hw.2⟩
        rw [g.2.1 j D v w z hv.1 hw.1 hv.2 hw.2 hz,
          ← collisionCoreElement_eq p _ a b hv.2 hw.2]
        refine (hDiag j a b hv.1 hw.1 hv.2).trans ?_
        change L * ((j : ℝ)+1) * ‖v‖ * ‖w‖ ≤ _
        simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one]
        gcongr
        exact le_add_of_nonneg_right hJ
      · -- Symmetry puts the square-root occupation factor on the input slice.
        have hd := g.1 ⟨i, D, hw.1, hw.2⟩
        let t := x.K.operator ⟨w,hd⟩
        have ht : Graph x.K.operator w t := ⟨hd,rfl⟩
        have heq : ‖⟪w,z⟫_ℂ‖ = ‖⟪v,t⟫_ℂ‖ := by
          calc
            _ = ‖conj ⟪z,w⟫_ℂ‖ := by rw [inner_conj_symm]
            _ = ‖⟪z,w⟫_ℂ‖ := Complex.norm_conj _
            _ = _ := by rw [propagation_graph_inner hz ht]
        rw [heq]
        refine (hJump j i (Ne.symm hij) v w t hv.1 hw.1
          (propSlice_idem j u) (propSlice_idem i z) ht).trans ?_
        gcongr
        · exact le_add_of_nonneg_left hL
        · exact Real.sqrt_le_self_iff.mpr (Or.inr
            (le_add_of_nonneg_left (Nat.cast_nonneg j)))
    rw [hnorm] at hEntry
    have hwbound : ‖w‖ ≤ (L+J) * ((j : ℝ)+1) * Real.exp (-θ * |(j : ℝ)-i|) * ‖v‖ := by
      by_cases hzero : ‖w‖ = 0
      · rw [hzero]
        positivity
      · exact le_of_mul_le_mul_right hEntry (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))
    calc
      B^i * ‖w‖ ≤ B^i * ((L+J) * ((j : ℝ)+1) * Real.exp (-θ * |(j : ℝ)-i|) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hwbound (pow_nonneg hB₀ _)
      _ = (L+J) * ((j : ℝ)+1) * (B^i * Real.exp (-θ * |(j : ℝ)-i|)) * ‖v‖ := by ring
      _ ≤ (L+J) * (2 : ℝ)^j * (B^j * Real.exp (-|(j : ℝ)-i|)) * ‖v‖ := by
        have hWeight : B^i * Real.exp (-θ * |(j : ℝ)-i|) ≤
            B^j * Real.exp (-|(j : ℝ)-i|) := by
          simpa only [θ, abs_sub_comm (j : ℝ) (i : ℝ)] using clusterGraph_weight hB i j
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left (clusterGraph_count_le j) (add_nonneg hL hJ)) hWeight
          (by positivity) (by positivity)) (norm_nonneg _)
      _ = price i := by dsimp [price]; rw [mul_pow]; ring
  have hs := hprice.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg hB₀ i) (norm_nonneg _)) hbound
  refine ⟨hs, (hs.tsum_le_tsum hbound hprice).trans ?_⟩
  dsimp [price]
  rw [tsum_mul_left]
  calc
    _ ≤ (L+J) * ((2*B)^j * ‖v‖) * K :=
      mul_le_mul_of_nonneg_left (hDist j).2 (by positivity)
    _ = _ := by ring

private theorem clusterGraph_sum_bound (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {B C : ℝ} (hB : 1 ≤ B) {u : x.H.E} (hu : CountEntire S u)
    (z : ℕ → x.H.E) (hz : Summable z)
    (hcol : ∀ j : ℕ, Summable (fun i : ℕ => B^i * ‖propSlice x i (z j)‖) ∧
      (∑' i : ℕ, B^i * ‖propSlice x i (z j)‖) ≤ C * ((2*B)^j * ‖propSlice x j u‖)) :
    Summable (fun i : ℕ => B^i * ‖orderedCount S i (∑' j, z j)‖) ∧
      countMass S B (∑' j, z j) ≤ C * countMass S (2*B) u := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hSlice (i : ℕ) : propSlice x i = orderedCount S i := by
    simp only [propSlice, hF, orderedCount, Sectors.fock]
  let F (j i : ℕ) := B^i * ‖propSlice x i (z j)‖
  have hF₀ (j i : ℕ) : 0 ≤ F j i := mul_nonneg (pow_nonneg hB₀.le _) (norm_nonneg _)
  let a (j : ℕ) := (2*B)^j * ‖propSlice x j u‖
  have ha : Summable a := by
    simpa only [a, hSlice] using hu (2*B) (by linarith)
  have hOuter : Summable (fun j => ∑' i, F j i) :=
    (ha.mul_left C).of_nonneg_of_le (fun j => tsum_nonneg (hF₀ j)) (fun j => (hcol j).2)
  have hProd : Summable (Function.uncurry F) :=
    (summable_prod_of_nonneg (fun ij => hF₀ ij.1 ij.2)).mpr ⟨fun j => (hcol j).1, hOuter⟩
  have hSwap : Summable (fun ij : ℕ × ℕ => F ij.2 ij.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hProd
  obtain ⟨hRow, hRows⟩ := (summable_prod_of_nonneg (fun ij : ℕ × ℕ => hF₀ ij.2 ij.1)).mp hSwap
  have hTerm (i : ℕ) : B^i * ‖orderedCount S i (∑' j, z j)‖ ≤ ∑' j, F j i := by
    rw [← hSlice, (propSlice x i).map_tsum hz]
    have hNorm : Summable (fun j => ‖propSlice x i (z j)‖) := by
      simpa only [F, ← mul_assoc, inv_mul_cancel₀ (pow_pos hB₀ i).ne', one_mul] using
        (hRow i).mul_left ((B^i)⁻¹)
    calc
      _ ≤ B^i * ∑' j, ‖propSlice x i (z j)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hNorm) (pow_nonneg hB₀.le _)
      _ = _ := by rw [tsum_mul_left]
  have hOut := hRows.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg hB₀.le i) (norm_nonneg _)) hTerm
  refine ⟨hOut, (hOut.tsum_le_tsum hTerm hRows).trans ?_⟩
  calc
    (∑' i, ∑' j, F j i) = ∑' j, ∑' i, F j i := hProd.tsum_comm
    _ ≤ ∑' j, C * a j := hOuter.tsum_le_tsum (fun j => (hcol j).2) (ha.mul_left C)
    _ = C * countMass S (2*B) u := by simp only [tsum_mul_left, a, hSlice, countMass]

/-- At fixed energy the full physical generator maps count-entire inputs to
count-entire outputs and loses at most a factor of two in the count weight. -/
theorem exists_collision_countMass_graph_bound (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hreserve : OrdinaryBandReserve p A) {D B : ℝ} (hD : 0 ≤ D) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : x.H.E), boundedEnergy x D u → CountEntire S u →
      ∃ y : x.H.E, Graph x.K.operator u y ∧ boundedEnergy x D y ∧ CountEntire S y ∧
        countMass S B y ≤ C * countMass S (2*B) u := by
  obtain ⟨C, hC, hCol⟩ := clusterGraph_columns h g hreserve hD hB
  obtain ⟨C₁, hC₁, hCol₁⟩ := clusterGraph_columns h g hreserve hD (B := 1) le_rfl
  refine ⟨C, hC, ?_⟩
  intro u huE hu
  let v (j : ℕ) := propSlice x j u
  have hcore (j : ℕ) : v j ∈ collisionCore x :=
    ⟨j, D, (clusterGraph_slice_support huE j).1, (clusterGraph_slice_support huE j).2⟩
  let z (j : ℕ) := x.K.operator ⟨v j, g.1 (hcore j)⟩
  have hz (j : ℕ) : Graph x.K.operator (v j) (z j) := ⟨g.1 (hcore j), rfl⟩
  have hSlice (j : ℕ) : propSlice x j = orderedCount S j := by
    simp only [propSlice, hF, orderedCount, Sectors.fock]
  have hz₁ (j : ℕ) : Summable (fun i : ℕ => ‖propSlice x i (z j)‖) ∧
      (∑' i : ℕ, ‖propSlice x i (z j)‖) ≤ C₁ * ((2 : ℝ)^j * ‖v j‖) := by
    simpa only [one_pow, one_mul, mul_one] using hCol₁ u j (z j) huE (hz j)
  have hznorm : Summable (fun j => ‖z j‖) := by
    have hu₂ : Summable (fun j : ℕ => (2 : ℝ)^j * ‖v j‖) := by
      simpa only [v, hSlice] using hu 2 (by norm_num)
    refine (hu₂.mul_left C₁).of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
    calc
      ‖z j‖ = ‖∑' i, propSlice x i (z j)‖ := by rw [(propSlice_hasSum (z j)).tsum_eq]
      _ ≤ ∑' i, ‖propSlice x i (z j)‖ := norm_tsum_le_tsum_norm (hz₁ j).1
      _ ≤ C₁ * ((2 : ℝ)^j * ‖v j‖) := (hz₁ j).2
  let y := ∑' j, z j
  have hy : Graph x.K.operator u y := by
    -- The finite column sums lie in the graph above the collision core.
    apply (g.2.2.1 u y).mpr
    refine isClosed_closure.mem_of_tendsto
      ((propSlice_hasSum u).prodMk_nhds hznorm.of_norm.hasSum) (Eventually.of_forall fun s => ?_)
    refine subset_closure ⟨?_, ?_⟩
    · exact (collisionCoreSubmodule x).sum_mem fun j _ => hcore j
    · apply graphMem.mpr
      have hh := x.K.operator.graph.sum_mem (t := s) (fun j _ => graphMem.mp (hz j))
      have he : (∑ j ∈ s, (v j, z j)) = (∑ j ∈ s, v j, ∑ j ∈ s, z j) := by
        ext <;> simp only [Prod.fst_sum, Prod.snd_sum]
      rw [he] at hh
      exact hh
  refine ⟨y, hy, clusterGraph_energy g huE hy, ?_, ?_⟩
  · intro R hR
    obtain ⟨C', _, hCol'⟩ := clusterGraph_columns h g hreserve hD hR
    exact (clusterGraph_sum_bound S hF hR hu z hznorm.of_norm
      (fun j => hCol' u j (z j) huE (hz j))).1
  · exact (clusterGraph_sum_bound S hF hB hu z hznorm.of_norm
      (fun j => hCol u j (z j) huE (hz j))).2

end QG.Scalar.Scattering
