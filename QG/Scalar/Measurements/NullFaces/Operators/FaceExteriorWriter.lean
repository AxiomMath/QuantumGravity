import QG.Scalar.Measurements.NullFaces.Operators.FaceDamping
import Mathlib.Analysis.Normed.Operator.Extend

/-! The isometric intertwiner on the exterior vacuum subspace. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Integration

variable {H : Hilbert}

/-- The actual density columns, placed in a single idle vector. -/
def faceDensityVector (ρ : State H) : Idle H ℕ :=
  ⟨ρ.vec, memℓp_gen (by simpa using ρ.trace_one.summable)⟩

private theorem faceWriter_amplified_mass (ρ : State H) (A : Op H) :
    promisedStockEnergy ρ A = ‖amplify ℕ A (faceDensityVector ρ)‖ ^ 2 :=
  (idleSquare (amplify ℕ A (faceDensityVector ρ))).tsum_eq

private theorem faceWriter_norm_sq (ρ : State H) (A : Op H) :
    ‖amplify ℕ A (faceDensityVector ρ)‖ ^ 2 = (ρ.read (A.adjoint * A)).re := by
  rw [← faceWriter_amplified_mass]
  exact promisedStockEnergy_eq_read ρ A

private def faceWriter_cyclicEval (B : StarSubalgebra ℂ (Op H)) (o : H.E) : B →ₗ[ℂ] H.E where
  toFun A := (A : Op H) o
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def faceWriter_idleEval (B : StarSubalgebra ℂ (Op H)) (ρ : State H) : B →ₗ[ℂ] Idle H ℕ where
  toFun A := amplify ℕ (A : Op H) (faceDensityVector ρ)
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)

private theorem faceWriter_norm_match (B : StarSubalgebra ℂ (Op H)) (o : H.E) (ρ : State H)
    (hρ : ∀ A ∈ B, ρ.read A = ev o A) (A : B) :
    ‖faceWriter_idleEval B ρ A‖ = ‖faceWriter_cyclicEval B o A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖amplify ℕ (A : Op H) (faceDensityVector ρ)‖ ^ 2 = ‖(A : Op H) o‖ ^ 2
  have hStar : (A : Op H).adjoint ∈ B := (star A).property
  have hA : (A : Op H).adjoint * A ∈ B := B.mul_mem hStar A.property
  rw [faceWriter_norm_sq, hρ _ hA, ev, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem faceWriter_projection_commutes {P : Submodule ℂ H.E} [P.HasOrthogonalProjection]
    (A : Op H) (hA : ∀ x ∈ P, A x ∈ P) (hAdj : ∀ x ∈ P, A.adjoint x ∈ P) (v : H.E) :
    (P.orthogonalProjectionOnto (A v) : H.E) = A (P.orthogonalProjectionOnto v) := by
  have hdiff : v - (P.orthogonalProjectionOnto v : H.E) ∈ Pᗮ :=
    P.sub_starProjection_mem_orthogonal v
  have hzero : A (v - (P.orthogonalProjectionOnto v : H.E)) ∈ Pᗮ := by
    apply (P.mem_orthogonal _).mpr
    intro u hu
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (P.mem_orthogonal _).mp hdiff _ (hAdj u hu)
  have h₀ := P.orthogonalProjectionOnto_eq_zero_iff.mpr hzero
  rw [map_sub, map_sub, sub_eq_zero] at h₀
  rw [h₀, P.orthogonalProjectionOnto_mem_subspace_eq_self
    (⟨_, hA _ (P.orthogonalProjectionOnto v).property⟩ : P)]

/-- Equality with the vacuum on the exterior algebra realizes every
column of the given density through a single contractive writer. -/
theorem faceExterior_writer (B : StarSubalgebra ℂ (Op H)) (o : H.E) (ρ : State H)
    (hρ : ∀ A ∈ B, ρ.read A = ev o A) :
    ∃ V : H.E →L[ℂ] Idle H ℕ, ‖V‖ ≤ 1 ∧ V o = faceDensityVector ρ ∧
      ∀ A ∈ B, ∀ v, V (A v) = amplify ℕ A (V v) := by
  let E := faceWriter_cyclicEval B o
  let F := faceWriter_idleEval B ρ
  let R := LinearMap.range E
  let P := R.topologicalClosure
  let p : B →ₗ[ℂ] P := E.codRestrict P (fun A => R.le_topologicalClosure (LinearMap.mem_range_self E A))
  have hSurj : Function.Surjective E.rangeRestrict := by
    rintro ⟨v, A, rfl⟩
    exact ⟨A, rfl⟩
  have hp : DenseRange p := by
    change DenseRange (Set.inclusion (s := (R : Set H.E)) (t := (P : Set H.E))
      R.le_topologicalClosure ∘ E.rangeRestrict)
    exact ((denseRange_inclusion_iff R.le_topologicalClosure).2 Set.Subset.rfl).comp
      hSurj.denseRange (by fun_prop)
  have hNorm (A : B) : ‖F A‖ = ‖p A‖ := faceWriter_norm_match B o ρ hρ A
  let U := F.extendOfIsometry hp hNorm
  have hU (A : B) : U (p A) = F A := LinearMap.extendOfIsometry_eq F hp hNorm A
  let _ : CompleteSpace P := R.isClosed_topologicalClosure.completeSpace_coe
  let V := U.toContinuousLinearMap.comp P.orthogonalProjectionOnto
  have hProj (A : B) : P.orthogonalProjectionOnto (E A) = p A :=
    P.orthogonalProjectionOnto_mem_subspace_eq_self (p A)
  have hV (A : B) : V (E A) = F A := by
    change U (P.orthogonalProjectionOnto (E A)) = F A
    rw [hProj, hU]
  have hPres (A : B) : ∀ y ∈ P, (A : Op H) y ∈ P := by
    intro y hy
    apply (R.isClosed_topologicalClosure.preimage (ContinuousLinearMap.continuous (A : Op H))).closure_subset_iff.mpr ?_ hy
    rintro _ ⟨Q, rfl⟩
    exact R.le_topologicalClosure (LinearMap.mem_range_self E (A * Q))
  refine ⟨V, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖U (P.orthogonalProjectionOnto v)‖ ≤ 1 * ‖v‖
    rw [U.norm_map, one_mul]
    exact P.norm_orthogonalProjectionOnto_apply_le v
  · have h : V o = amplify ℕ (1 : Op H) (faceDensityVector ρ) := hV 1
    refine h.trans (lp.ext (funext fun j => ?_))
    exact one_apply_eq_self _
  · intro A hA v
    let a : B := ⟨A, hA⟩
    have hComm (y : P) : V (A y) = amplify ℕ A (V y) := by
      refine hp.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun Q => ?_
      change V (E (a * Q)) = amplify ℕ A (V (E Q))
      rw [hV, hV]
      exact lp.ext (funext fun _ => rfl)
    have hAdj : ∀ y ∈ P, A.adjoint y ∈ P := hPres (star a)
    have hAP := faceWriter_projection_commutes A (hPres a) hAdj v
    have hh : P.orthogonalProjectionOnto (A v) =
        P.orthogonalProjectionOnto (A (P.orthogonalProjectionOnto v)) := by
      apply Subtype.ext
      rw [hAP, P.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_, hPres a _
        (P.orthogonalProjectionOnto v).property⟩ : P)]
    calc
      V (A v) = V (A (P.orthogonalProjectionOnto v)) := congrArg U hh
      _ = amplify ℕ A (V (P.orthogonalProjectionOnto v)) := hComm _
      _ = amplify ℕ A (V v) := by
        congr 1
        change U (P.orthogonalProjectionOnto (P.orthogonalProjectionOnto v)) =
          U (P.orthogonalProjectionOnto v)
        rw [P.orthogonalProjectionOnto_mem_subspace_eq_self]

private theorem faceTripleCommutant (S : Algebra H) :
    commutant (commutant (commutant S)) = commutant S := by
  ext T
  constructor
  · intro hT A hA
    exact hT A (fun Q hQ => (hQ A hA).symm)
  · intro hT A hA
    exact (hA T hT).symm

private theorem faceExteriorAlgebra_eq (S : Algebra H) :
    (StarSubalgebra.centralizer ℂ S : Set (Op H)) = commutant (S ∪ (fun T => T.adjoint) '' S) := by
  ext T
  rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h A hA
    rcases hA with hA | ⟨A, hA, rfl⟩
    · exact (h A hA).1.symm
    · exact (h A hA).2.symm
  · intro h A hA
    exact ⟨(h A (Or.inl hA)).eq.symm, (h A.adjoint (Or.inr ⟨A, hA, rfl⟩)).eq.symm⟩

abbrev faceWriterEntry (V : H.E →L[ℂ] Idle H ℕ) (j : ℕ) : Op H :=
  (lp.evalCLM ℂ (fun _ : ℕ => H.E) (2 : ℝ≥0∞) j).comp V

/-- The exterior condition for the canonical generated algebra gives a
writer with every entry in that exact algebra. -/
theorem faceExterior_writer_generated (S : Algebra H) (o : H.E) (ρ : State H)
    (hρ : ∀ A ∈ commutant (generated S), ρ.read A = ev o A) :
    ∃ V : H.E →L[ℂ] Idle H ℕ, ‖V‖ ≤ 1 ∧ V o = faceDensityVector ρ ∧
      ∀ j, faceWriterEntry V j ∈ generated S := by
  let B := StarSubalgebra.centralizer ℂ S
  have hB : (B : Set (Op H)) = commutant (generated S) := by
    rw [faceExteriorAlgebra_eq, generated, faceTripleCommutant]
  obtain ⟨V, hNorm, hVac, hV⟩ := faceExterior_writer B o ρ (fun A hA => hρ A (hB ▸ hA))
  refine ⟨V, hNorm, hVac, fun j => ?_⟩
  have he : commutant (B : Set (Op H)) = generated S := by
    rw [faceExteriorAlgebra_eq]
    rfl
  rw [← he]
  intro A hA
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun p : Idle H ℕ => p j) (hV A hA v)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}
  {H₀ : QG.ScalarModel.Null.Harmonics} {positive : Bool}

open QG.Canonical.Null

/-- The exterior clause of the original promise leaves the full density
vector available to the localization tests. -/
theorem facePromise_writer (w : Field x) (J : Inverse H₀ D positive C)
    {L W : ℝ} {ρ : State x.H} (hρ : ρ ∈ Promise w J L W) :
    ∃ V : x.H.E →L[ℂ] Idle x.H ℕ, ‖V‖ ≤ 1 ∧ V x.o = faceDensityVector ρ ∧
      ∀ j, faceWriterEntry V j ∈ whole w J L :=
  faceExterior_writer_generated _ x.o ρ hρ.2

/-- A localization estimate on genuine contractive writers gives the
same uniform tail for the entire original promise. -/
theorem faceInputTightness_of_writer_damping (w : Field x) (J : Inverse H₀ D positive C)
    (W : ℝ)
    (hLoc : ∀ η > (0 : ℝ), ∃ s > (0 : ℝ), s * (c.hbar * W / b) ≤ η ∧
      ∃ (n : ℕ) (_ : Nonempty (Fin n)) (I : Iso (Dits n) x.H), ∀ᶠ L in atTop,
        ∀ (ρ : State x.H) (V : x.H.E →L[ℂ] Idle x.H ℕ),
          MeanBound ρ x.F.energy (c.hbar * W / b) → ‖V‖ ≤ 1 → V x.o = faceDensityVector ρ →
          (∀ j, faceWriterEntry V j ∈ whole w J L) →
          ‖amplify ℕ ((1 - projector I) * faceDamping x.F.energy s) (V x.o)‖ ^ 2 ≤ η) :
    FaceInputTightness w J W := by
  apply faceInputTightness_of_damped_localization w J W
  intro η hη
  obtain ⟨s, hs, hsmall, n, hn, I, hI⟩ := hLoc η hη
  refine ⟨s, hs, hsmall, n, hn, I, ?_⟩
  filter_upwards [hI] with L hL ρ hρ
  obtain ⟨V, hV, hVec, hMem⟩ := facePromise_writer w J hρ
  rw [faceWriter_amplified_mass, ← hVec]
  exact hL ρ V hρ.1 hV hVec hMem

/-- A bound on every finite subcolumn with the same constant bounds the
entire writer column. No compactness of the purifying register is needed. -/
theorem faceWriter_mass_le_of_finite (V : H.E →L[ℂ] Idle H ℕ) (o : H.E) (T : Op H) {η : ℝ}
    (h : ∀ F : Finset ℕ, ∑ j ∈ F, ‖T (faceWriterEntry V j o)‖ ^ 2 ≤ η) :
    ‖amplify ℕ T (V o)‖ ^ 2 ≤ η := by
  apply le_of_tendsto (idleSquare (amplify ℕ T (V o)))
  exact Eventually.of_forall h

/-- The hard-cut form of the criterion only needs uniform bounds on
finite parts of the contractive writer on the entire native algebra. -/
theorem faceInputTightness_of_finite_cut_writers (w : Field x) (J : Inverse H₀ D positive C)
    (W : ℝ)
    (hLoc : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), (c.hbar * W / b) / R ≤ η ∧
      ∃ (n : ℕ) (_ : Nonempty (Fin n)) (I : Iso (Dits n) x.H), ∀ᶠ L in atTop,
        ∀ (ρ : State x.H) (V : x.H.E →L[ℂ] Idle x.H ℕ),
          MeanBound ρ x.F.energy (c.hbar * W / b) → ‖V‖ ≤ 1 → V x.o = faceDensityVector ρ →
          (∀ j, faceWriterEntry V j ∈ whole w J L) → ∀ F : Finset ℕ,
          ∑ j ∈ F, ‖((1 - projector I) * x.F.energy.P (Set.Iic R)) (faceWriterEntry V j x.o)‖ ^ 2 ≤ η) :
    FaceInputTightness w J W := by
  apply faceInputTightness_of_energy_cut_localization w J W
  intro η hη
  obtain ⟨R, hR, hsmall, n, hn, I, hI⟩ := hLoc η hη
  refine ⟨R, hR, hsmall, n, hn, I, ?_⟩
  filter_upwards [hI] with L hL ρ hρ
  obtain ⟨V, hV, hVec, hMem⟩ := facePromise_writer w J hρ
  rw [faceWriter_amplified_mass, ← hVec]
  exact faceWriter_mass_le_of_finite V x.o _ (hL ρ V hρ.1 hV hVec hMem)

end QG.Scalar.Laboratory
