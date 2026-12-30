import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionRemovalShift

/-! Paired graph bounds for the two terms of the recentered physical row. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionDisplacedRemovalPrice
open ScalarModel Boson Boson.Removal Recognition QG.Spectral QG.Scalar.Fields
open PhysicalCorrectionCappedRemoval PhysicalCorrectionLabelProduct PhysicalCorrectionWeightedLabel
open PhysicalCorrectionSpectatorNumber PhysicalCorrectionRemovalShift PhysicalEnergyWindow
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private invAt from QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionRemovalShift

variable {H : Hilbert}

theorem uncut_hasShift (S : Sectors H) (h : ℝ) {w : Space3 → ℝ}
    {R : H.E →L[ℂ] RemovalSpace}
    (hR : ∀ v n, (R v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      weightedWave S w (graphInverse (S.fock h).number 1 v) n) :
    HasShift S 1 R := by
  intro n a v u he
  let I := graphInverse (S.fock h).number 1
  have hWave : S.wave (1+n) (I v) =ᵐ[volume] a • S.wave (1+n) (I u) := by
    filter_upwards [he, inputInverse_wave S h 1 (1+n) v, inputInverse_wave S h 1 (1+n) u] with p hp hv hu
    simp only [Pi.smul_apply] at hp hv hu ⊢
    rw [hv, hu, hp, smul_comm (invAt 1 (1+n)) a]
  apply Lp.ext
  filter_upwards [hR v n, hR u n, ae_join (d := 1) hWave, Lp.coeFn_smul a (R u n)] with p hv hu hp hs
  rw [hv, hs]
  change _ = a * (R u n : Modes 1 × Modes n → ℂ) p
  rw [hu]
  change weightedWave S w (I v) n p = a * weightedWave S w (I u) n p
  simp only [weightedWave, Removal.raw, hp, Pi.smul_apply, smul_eq_mul]
  ring

theorem insertion_hasShift (S : Sectors H) (h : ℝ) (x : OneParticleLabel) :
    HasShift S 0 ((insertLabel S x).comp (graphInverse (S.fock h).number 1)) := by
  intro n a v u he
  let I := graphInverse (S.fock h).number 1
  have transfer (k : ℕ) (hk : k = n)
      (hp : S.wave k v =ᵐ[volume] a • S.wave k u) :
      S.wave n v =ᵐ[volume] a • S.wave n u := by
    subst k
    exact hp
  have he' := transfer (0+n) (Nat.zero_add n) he
  have hWave : S.wave n (I v) =ᵐ[volume] a • S.wave n (I u) := by
    filter_upwards [he', inputInverse_wave S h 1 n v, inputInverse_wave S h 1 n u] with p hp hv hu
    simp only [Pi.smul_apply] at hp hv hu ⊢
    rw [hv, hu, hp, smul_comm (invAt 1 n) a]
  have hpWave := (Measure.quasiMeasurePreserving_snd (μ := dm 1) (ν := dm n)).ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell n)))
      (ν := Measure.count (α := Spins n))).ae hWave)
  change pure S x (I v) n = a • pure S x (I u) n
  apply Lp.ext
  filter_upwards [pure_ae S x (I v) n, pure_ae S x (I u) n, hpWave,
    Lp.coeFn_smul a (pure S x (I u) n)] with p hv hu hp hs
  rw [hv, hs]
  change _ = a * (pure S x (I u) n : Modes 1 × Modes n → ℂ) p
  rw [hu, congrFun hp p.2.2]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The physical adjoint relation on the first number domain is exactly
the first graph of the bounded adjoint of the regularized row. -/
theorem row_adjoint_iff (S : Sectors H) (h : ℝ) (R : H.E →L[ℂ] RemovalSpace)
    (x : RemovalSpace) (y : H.E) :
    Graph ((S.fock h).number.power 1) (R.adjoint x) y ↔
     ∀ u z, Graph ((S.fock h).number.power 1) u z → ⟪x, R z⟫_ℂ = ⟪y,u⟫_ℂ := by
  let A := (S.fock h).number
  have hA := number_nonnegative (S.fock h)
  let I := graphInverse A 1
  have hGraph (u z : H.E) : Graph (A.power 1) u z ↔ u = I z := by
    simpa only [Nat.cast_one] using graphInverse_iff hA 1 u z
  have hSelf := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (graphInverse_self hA 1)
  constructor
  · intro hy u z hu
    rw [← ContinuousLinearMap.adjoint_inner_left,
      (hGraph _ _).mp hy, (hGraph _ _).mp hu]
    exact hSelf y z
  · intro hy
    apply (hGraph _ _).mpr
    apply ext_inner_right ℂ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (hy _ _ ((hGraph _ _).mpr rfl)).trans (hSelf y z).symm

set_option maxHeartbeats 600000 in
/-- The recentered weighted row and its actual Hilbert adjoint each lose
one order, with separate lower- and raise-shift coefficients. -/
theorem displaced_removal_paired_graph (S : Sectors H) (h : ℝ) {w : Space3 → ℝ}
    (hw : Measurable w) (hw₀ : ∀ k, 0 ≤ w k) {W : ℝ}
    (hwW : ∀ k, w k ≤ W) {f : Amp} (hf : Amplitude f)
    (R : H.E →L[ℂ] RemovalSpace) (hNorm : ‖R‖ ≤ Real.sqrt W)
    (hR : ∀ v n, (R v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      weightedWave S w (graphInverse (S.fock h).number 1 v) n) :
    let A := (S.fock h).number
    let J := R + (insertLabel S (weightedLabel hw hwW hf)).comp (graphInverse A 1)
    let M := Real.sqrt (additiveCentreMean w f)
    ∀ m : ℕ,
    (∀ u z, Graph (A.power (m+1 : ℕ)) u z →
      number.graphBound m (J (graphInverse A m z)) ((Real.sqrt W + M) * ‖z‖)) ∧
    (∀ x z, Graph (number.power (m+1 : ℕ)) x z →
      ∃ y q, Graph (A.power 1) (J.adjoint x) y ∧ Graph (A.power m) y q ∧
       ‖q‖ ≤ ((2 : ℝ)^(m+1) * Real.sqrt W + M) * ‖z‖) := by
  intro A J M m
  let I := graphInverse A 1
  let x := weightedLabel hw hwW hf
  let B := (insertLabel S x).comp I
  have hX : ‖x‖ = M := by
    exact (Real.sqrt_sq (norm_nonneg x)).symm.trans (congrArg Real.sqrt (weightedLabel_norm_sq hw hw₀ hwW hf))
  have hB : ‖B‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro u
    change ‖pure S x (I u)‖ ≤ _
    rw [pure_norm, hX]
    exact mul_le_mul_of_nonneg_left
      (powerExpansive (number_nonnegative (S.fock h)) (by positivity : (0 : ℝ) ≤ 1)
        (by simpa only [Nat.cast_one] using (graphInverse_iff (number_nonnegative (S.fock h)) 1 (I u) u).mpr rfl))
      (Real.sqrt_nonneg _)
  obtain ⟨hR₁, hR₂⟩ := shifted_row_paired_graph S h 1 m (uncut_hasShift S h hR)
  obtain ⟨hB₁, hB₂⟩ := shifted_row_paired_graph S h 0 m (insertion_hasShift S h x)
  constructor
  · intro u z hu
    obtain ⟨q₁, hq₁, hNorm₁⟩ := hR₁ u z hu
    obtain ⟨q₂, hq₂, hNorm₂⟩ := hB₁ u z hu
    refine ⟨q₁+q₂, graphMem.mpr ((number.power m).graph.add_mem (graphMem.mp hq₁) (graphMem.mp hq₂)),
      (norm_add_le _ _).trans ((add_le_add hNorm₁ hNorm₂).trans ?_)⟩
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  · intro v z hz
    obtain ⟨y₁, q₁, hy₁, hq₁, hNorm₁⟩ := hR₂ v z hz
    obtain ⟨y₂, q₂, hy₂, hq₂, hNorm₂⟩ := hB₂ v z hz
    refine ⟨y₁+y₂, q₁+q₂, ?_, graphMem.mpr ((A.power m).graph.add_mem (graphMem.mp hq₁) (graphMem.mp hq₂)),
      (norm_add_le _ _).trans ((add_le_add hNorm₁ hNorm₂).trans ?_)⟩
    · have hy := graphMem.mpr ((A.power 1).graph.add_mem (graphMem.mp hy₁) (graphMem.mp hy₂))
      simpa only [J, B, map_add, add_apply] using hy
    · simp only [Nat.cast_one, Nat.cast_zero, add_zero, one_pow, one_mul,
        show (1 + 1 : ℝ) = 2 by norm_num]
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm (by positivity)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

end QG.Scalar.Geometry.PhysicalCorrectionDisplacedRemovalPrice
