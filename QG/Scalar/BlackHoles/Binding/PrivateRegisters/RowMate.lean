import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedRowProjections
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry

/-! Conjugate reflection preserves the actual marker rows and their
ordinary price events. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (rowSpan scale)
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Binding.RowMate

variable {c : Constants} {b : Radius} (p : Body.Calibration b) (x : Realized c)

private theorem frequency_neg (k : Space3) : frequency c (-k) = frequency c k := by
  simp only [frequency, norm_neg]

private theorem bandSum_neg {n : ℕ} (a : Set ℝ) (k : Shell n) :
    Body.bandSum c (-k) a = Body.bandSum c k a := by
  simp only [Body.bandSum, Pi.neg_apply, frequency_neg]

private theorem num_neg {n : ℕ} (a : Set ℝ) (k : Shell n) :
    Body.num c (-k) a = Body.num c k a := by
  simp only [Body.num, Pi.neg_apply, frequency_neg]

theorem price_neg {n : ℕ} (a : ℝ) (hard : Bool) (k : Shell n) :
    Body.price p c a hard (-k) = Body.price p c a hard k := by
  simp only [Body.price, bandSum_neg]

theorem row_neg {n : ℕ} (a : ℝ) (copy hard : Bool) (q : Space3)
    (k : Shell n) (σ : Spins n) : Body.row p c a copy hard (-q) (-k) σ ↔
      Body.row p c a copy hard q k σ := by
  simp only [Body.row, bandSum_neg, num_neg, price_neg, Pi.neg_apply, frequency_neg,
    Finset.sum_neg_distrib, smul_neg, ← neg_add, norm_neg]

private def residualMate {n : ℕ} (g : Space3 → Sector n) : Space3 → Sector n :=
  fun q k σ => conj (g (-q) (-k) σ)

/-- The same marker kernels appear after conjugate reflection, with only the
free residual coefficient changed. -/
theorem sectionWave_mate {n : ℕ} (a : ℝ) (copy hard : Bool) (U : Set ℝ)
    (g : Space3 → Sector n) :
    QG.Boson.mateSector (Body.sectionWave p x a copy hard U g) =
      Body.sectionWave p x a copy hard U (residualMate g) := by
  ext k σ
  unfold QG.Boson.mateSector Body.sectionWave
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro τ _
  dsimp only
  have hq : c.length • (∑ i : Fin 3, (-k) (τ (Fin.natAdd n i))) =
      -(c.length • ∑ i : Fin 3, k (τ (Fin.natAdd n i))) := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]
  have hk : (-k) ∘ (fun i : Fin n => τ (Fin.castAdd 3 i)) =
      -(k ∘ (fun i : Fin n => τ (Fin.castAdd 3 i))) := rfl
  rw [hq, hk, row_neg p, price_neg p]
  simp only [Pi.neg_apply, frequency_neg]
  split_ifs
  · simp only [map_mul, Complex.conj_ofReal, residualMate]
  · exact map_zero _

private def mateLinear {H : Hilbert} {hbar : ℝ} {F : Fock H hbar} (T : Symmetries F) :
    H.E →ₛₗ[starRingEnd ℂ] H.E where
  toFun := T.mate
  map_add' v w := by
    apply ext_inner_left ℂ
    intro u
    have ha := T.anti (T.mate u) (v + w)
    have hb := T.anti (T.mate u) v
    have hc := T.anti (T.mate u) w
    rw [T.involutive] at ha hb hc
    rw [inner_add_right, map_add, ← hb, ← hc] at ha
    simpa only [inner_add_right] using ha
  map_smul' a v := by
    apply ext_inner_left ℂ
    intro u
    have ha := T.anti (T.mate u) (a • v)
    have hb := T.anti (T.mate u) v
    rw [T.involutive, inner_smul_right, map_mul, ← hb, T.involutive] at ha
    simpa only [inner_smul_right] using ha

private theorem mateLinear_continuous {H : Hilbert} {hbar : ℝ} {F : Fock H hbar}
    (T : Symmetries F) : Continuous (mateLinear T) := by
  have hnorm (v : H.E) : ‖mateLinear T v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := congrArg Complex.re (T.anti v v)
    change ‖T.mate v‖ ^ 2 = ‖v‖ ^ 2
    simpa only [Complex.conj_re, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using h
  apply (Isometry.of_dist_eq (f := mateLinear T) fun v w => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, hnorm]

/-- The actual Fock mate preserves each canonical closed price-filtered row. -/
theorem rowSpan_mapsTo (m : ℕ) (copy : Bool) (U : Set ℝ) :
    MapsTo x.θ.boundary.symmetry.mate (rowSpan x p m copy U) (rowSpan x p m copy U) := by
  let T := x.θ.boundary.symmetry
  let L := RowTableSpectrum.rowSubmodule p x m copy U
  rw [← RowTableSpectrum.rowSubmodule_coe p x m copy U]
  change L ≤ L.comap (mateLinear T)
  apply Submodule.topologicalClosure_minimal _ _
    ((Submodule.isClosed_topologicalClosure _).preimage (mateLinear_continuous T))
  apply Submodule.span_le.mpr
  rintro v ⟨n, g, hard, hzero, hw⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨n, residualMate g, hard, fun j hj => ?_, ?_⟩
  · have h := (vacancyFock_wave_mate x.F T v j).trans
      (QG.Boson.mateSector_congr (hzero j hj))
    have hm : QG.Boson.mateSector (0 : Sector j) = 0 := by
      funext k σ
      exact map_zero _
    change x.F.wave j (T.mate v) =ᵐ[volume] 0
    exact hm ▸ h
  · exact (vacancyFock_wave_mate x.F T v (n+3)).trans
      ((QG.Boson.mateSector_congr hw).trans (EventuallyEq.of_eq (sectionWave_mate p x _ _ _ _ _)))


/-- The concrete Fock mate as a bounded conjugate-linear operator. -/
def mateOp {H : Hilbert} {hbar : ℝ} {F : Fock H hbar} (T : Symmetries F) :
    H.E →SL[starRingEnd ℂ] H.E :=
  { toLinearMap := mateLinear T
    cont := mateLinear_continuous T }

@[simp] theorem mateOp_apply {H : Hilbert} {hbar : ℝ} {F : Fock H hbar}
    (T : Symmetries F) (u : H.E) : mateOp T u = T.mate u := rfl

/-- A real mate preserving the range of an orthogonal projection preserves
the orthogonal complement as well. -/
theorem projection_commutes {H : Hilbert} {hbar : ℝ} {F : Fock H hbar}
    (T : Symmetries F) (Q : Op H) (hQ : IsStarProjection Q)
    (h : MapsTo T.mate (Set.range Q) (Set.range Q)) :
    Function.Commute Q T.mate := by
  have hs : Q.adjoint = Q := hQ.isSelfAdjoint.star_eq
  have hfix (u : H.E) : Q (T.mate (Q u)) = T.mate (Q u) := by
    obtain ⟨w, hw⟩ := h (show Q u ∈ Set.range Q from ⟨u, rfl⟩)
    rw [← hw]
    exact congrArg (fun A : Op H => A w) hQ.isIdempotentElem
  intro v
  apply ext_inner_left ℂ
  intro u
  calc
    ⟪u, Q (T.mate v)⟫_ℂ = ⟪Q u, T.mate v⟫_ℂ := by
      rw [← Q.adjoint_inner_left, hs]
    _ = conj ⟪T.mate (Q u), v⟫_ℂ := by
      simpa only [T.involutive (Q u)] using T.anti (T.mate (Q u)) v
    _ = conj ⟪T.mate (Q u), Q v⟫_ℂ := by
      rw [← Q.adjoint_inner_left, hs, hfix u]
    _ = ⟪Q u, T.mate (Q v)⟫_ℂ := by
      simpa only [T.involutive (Q u)] using (T.anti (T.mate (Q u)) (Q v)).symm
    _ = ⟪u, Q (T.mate (Q v))⟫_ℂ := by rw [← Q.adjoint_inner_left, hs]
    _ = ⟪u, T.mate (Q v)⟫_ℂ := by rw [hfix v]

theorem row_commutes (first m : ℕ) (copy : Bool) :
    Function.Commute (RowProjections.row x p first m copy) x.θ.boundary.symmetry.mate := by
  let Q := RowProjections.row x p first m copy
  have hQ := RowProjections.rowProjection x p first m copy
  by_cases hm : first ≤ m
  · apply projection_commutes x.θ.boundary.symmetry Q ⟨hQ.2, hQ.1⟩
    rw [RowProjections.rowRange x p first m hm copy]
    exact rowSpan_mapsTo p x m copy univ
  · rw [RowProjections.rowBeforeStart x p first m (Nat.lt_of_not_ge hm) copy]
    intro v
    change (0 : x.H.E) = x.θ.boundary.symmetry.mate 0
    exact (map_zero (mateOp x.θ.boundary.symmetry)).symm

/-- The fixed row is real whenever the canonical moving projection is real. -/
theorem fixedRow_commutes (first m : ℕ) (moving : Op x.H)
    (hmoving : Function.Commute moving x.θ.boundary.symmetry.mate) :
    Function.Commute (FixedRowProjections.fixed p x first moving m)
      x.θ.boundary.symmetry.mate := by
  let J := mateOp x.θ.boundary.symmetry
  let L := RowProjections.row x p first m false
  let R := RowProjections.row x p first m true
  have hL : Function.Commute L J := row_commutes p x first m false
  have hR : Function.Commute R J := row_commutes p x first m true
  have hM : Function.Commute moving J := hmoving
  intro v
  change L (J v) + (R (J v) - R (moving (J v))) = J (L v + (R v - R (moving v)))
  rw [hL v, hR v, hM v, hR, map_add, map_sub]

end QG.Scalar.Binding.RowMate
