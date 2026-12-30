import QG.Scalar.BlackHoles.Binding.Receipts.TrainJointRead
import QG.Scalar.BlackHoles.Records.Memory.Algebra
import QG.Scalar.BlackHoles.Records.Memory.ProductEntropy
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateDomination
import QG.Witness.Squares

/-! Compatible finite reference channels for the original extraction and field dyads. -/

noncomputable section
open Filter
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory.ReferenceCompression

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open QG.Scalar.Binding.TrainJointRead (product product_pull)

variable {H A R F L E L' E' K : Hilbert}

private def identityChannel (H : Hilbert) : Channel H H :=
  inclusionChannel (LinearIsometry.id : Iso H H)

private theorem identity_pull (B : Op H) : (identityChannel H).pull B = B := by
  simp only [identityChannel, inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
  apply ContinuousLinearMap.ext
  intro x
  change (LinearIsometry.id : Iso H H).toContinuousLinearMap.adjoint (B x) = B x
  exact adjointIso _ _

private theorem left_mul (J : Split H R L) (P Q : Op H) :
    J.left.pull (P * Q) = J.left.pull P * J.left.pull Q := by
  apply onTotal (pairTotal J)
  rintro ⟨x,y⟩
  simp only [mul_apply_eq_comp, J.first]

private theorem sum_right_projections (J : Split H F L') {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ F.E) :
    (∑ i, J.right.pull (outer (b i) (b i))) = 1 := by
  rw [← map_sum]
  have h : (∑ i, outer (b i) (b i) : Op F) = 1 := by
    ext x
    simpa only [sum_apply, outer, InnerProductSpace.rankOne_apply,
      one_apply_eq_self] using b.sum_repr' x
  rw [h, J.right.total]

/-- All bounded tests on a split with a finite reference are finite sums
of first-leg operators times second-leg matrix units. -/
theorem finite_test_expansion (J : Split H F L') {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ F.E) (B : Op L') :
    B = ∑ i, ∑ j, J.left.pull ((pairWith J (b i)).adjoint.comp
      (B.comp (pairWith J (b j)))) * J.right.pull (outer (b i) (b j)) := by
  let U := fun i => J.right.pull (outer (b i) (b i))
  have h (i j : ι) :
      U i * B * U j =
        J.left.pull ((pairWith J (b i)).adjoint.comp (B.comp (pairWith J (b j)))) *
          J.right.pull (outer (b i) (b j)) := by
    apply onTotal (pairTotal J)
    rintro ⟨x,y⟩
    rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, J.second, J.second,
      J.first]
    change J.right.pull (outer (b i) (b i)) _ = _
    rw [right_outer]
    simp only [outer, InnerProductSpace.rankOne_apply, ContinuousLinearMap.comp_apply]
    let c := ⟪b j,y⟫_ℂ
    let v := (pairWith J (b i)).adjoint (B (pairWith J (b j) x))
    have hy : J.pair x (c • b j) = c • pairWith J (b j) x :=
      map_smul (pairWith (swapLegs J) x) c (b j)
    rw [hy, map_smul, map_smul, map_smul]
    exact (map_smul (pairWith (swapLegs J) v) c (b i)).symm
  calc
    B = (∑ i, U i) * B * (∑ j, U j) := by
      rw [sum_right_projections J b, one_mul, mul_one]
    _ = ∑ i, ∑ j, U i * B * U j := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j

/-- Agreement on product tests determines linear pulls on the full finite-reference split. -/
theorem finite_test_ext [FiniteDimensional ℂ F.E] (J : Split H F L')
    (f g : Op L' →L[ℂ] Op K)
    (h : ∀ P Q, f (J.left.pull P * J.right.pull Q) = g (J.left.pull P * J.right.pull Q))
    (B : Op L') : f B = g B := by
  rw [finite_test_expansion J (stdOrthonormalBasis ℂ F.E) B]
  simp only [map_sum, h]

/-- Compress only the reference, on the supplied original and finite splits. -/
def compress (J : Split H R L) (J' : Split H F L') (Q : Channel R F) : Channel L L' :=
  product J J' (identityChannel H) Q

/-- Extract the same field channel with the finite reference left idle. -/
def extract (X' : Split H F L') (Y' : Split A F E') (D : Channel H A) : Channel L' E' :=
  product X' Y' D (identityChannel F)

theorem compress_product (J : Split H R L) (J' : Split H F L') (Q : Channel R F)
    (P : Op H) (B : Op F) :
    (compress J J' Q).pull (J'.left.pull P * J'.right.pull B) =
      J.left.pull P * J.right.pull (Q.pull B) := by
  rw [compress, product_pull, identity_pull]

theorem extract_action (X' : Split H F L') (Y' : Split A F E') (D : Channel H A) :
    ProductAction X' Y' D.pull (identityOp F) (extract X' Y' D).pull :=
  ⟨⟨D, fun _ => rfl⟩, ⟨identityChannel F, fun B => (identity_pull B).symm⟩,
    ⟨extract X' Y' D, fun _ => rfl⟩, fun P B => by
      rw [extract, product_pull, identity_pull]
      rfl⟩

theorem compress_left (J : Split H R L) (J' : Split H F L') (Q : Channel R F) (P : Op H) :
    (compress J J' Q).pull (J'.left.pull P) = J.left.pull P := by
  simpa only [J'.right.total, Q.total, J.right.total, mul_one] using
    compress_product J J' Q P 1

theorem compress_right (J : Split H R L) (J' : Split H F L') (Q : Channel R F) (B : Op F) :
    (compress J J' Q).pull (J'.right.pull B) = J.right.pull (Q.pull B) := by
  simpa only [J'.left.total, J.left.total, one_mul] using compress_product J J' Q 1 B

/-- The extraction and compression square commutes on every bounded output test. -/
theorem compress_extract [FiniteDimensional ℂ F.E]
    (X : Split H R L) (Y : Split A R E) (X' : Split H F L') (Y' : Split A F E')
    (D : Channel H A) (Λ : Channel L E) (Q : Channel R F)
    (h : ProductAction X Y D.pull (identityOp R) Λ.pull) (B : Op E') :
    (compress X X' Q).pull ((extract X' Y' D).pull B) =
      Λ.pull ((compress Y Y' Q).pull B) := by
  apply finite_test_ext Y' ((compress X X' Q).pull.comp (extract X' Y' D).pull)
    (Λ.pull.comp (compress Y Y' Q).pull) _ B
  intro P S
  simp only [ContinuousLinearMap.comp_apply, (extract_action X' Y' D).2.2.2,
    compress_product, h.2.2.2, identityOp, id_eq]

/-- Multiplying by a field dyad is exact under compression of the other leg. -/
theorem compress_dyad [FiniteDimensional ℂ F.E]
    (J : Split H R L) (J' : Split H F L') (Q : Channel R F) (P : Op H) (B : Op L') :
    (compress J J' Q).pull ((J'.left.pull P).adjoint * B * J'.left.pull P) =
      (J.left.pull P).adjoint * (compress J J' Q).pull B * J.left.pull P := by
  let m {G : Hilbert} (V : Op G) : Op G →L[ℂ] Op G :=
    ((ContinuousLinearMap.mul ℂ (Op G)).flip V).comp
      (ContinuousLinearMap.mul ℂ (Op G) V.adjoint)
  apply finite_test_ext J' ((compress J J' Q).pull.comp (m (J'.left.pull P)))
    ((m (J.left.pull P)).comp (compress J J' Q).pull) _ B
  intro S T
  change (compress J J' Q).pull
      ((J'.left.pull P).adjoint * (J'.left.pull S * J'.right.pull T) * J'.left.pull P) =
    (J.left.pull P).adjoint *
      (compress J J' Q).pull (J'.left.pull S * J'.right.pull T) * J.left.pull P
  have reorder {R₀ L₀ : Hilbert} (V : Split H R₀ L₀) (U : Op R₀) :
      (V.left.pull P).adjoint * (V.left.pull S * V.right.pull U) * V.left.pull P =
        V.left.pull ((P.adjoint * S) * P) * V.right.pull U := by
    rw [← pullAdjoint, left_mul, left_mul]
    simp only [mul_assoc, ← (split_commute V P U).eq]
  simp only [reorder, compress_product]

/-- Any density presentation of the normal pushforward with the indicated read law. -/
def pushed (C : Channel H K) (ρ : State H) : State K :=
  (channelState C ρ).choose

theorem pushed_reduced (C : Channel H K) (ρ : State H) : Reduced C.pull ρ (pushed C ρ) :=
  fun B => ((channelState C ρ).choose_spec B).symm

theorem pushed_left (J : Split H R L) (J' : Split H F L') (Q : Channel R F)
    {ω : State L} {ρ : State H} (h : Reduced J.left.pull ω ρ) :
    Reduced J'.left.pull (pushed (compress J J' Q) ω) ρ := by
  intro P
  rw [pushed_reduced, compress_left, h]

theorem pushed_right (J : Split H R L) (J' : Split H F L') (Q : Channel R F)
    {ω : State L} {b : State R} (h : Reduced J.right.pull ω b) :
    Reduced J'.right.pull (pushed (compress J J' Q) ω) (pushed Q b) := by
  intro P
  rw [pushed_reduced Q b, pushed_reduced (compress J J' Q) ω, compress_right, h]

theorem pushed_product (J : Split H R L) (J' : Split H F L') (Q : Channel R F)
    {a : State H} {b : State R} {π : State L} (h : productState J a b π) :
    productState J' a (pushed Q b) (pushed (compress J J' Q) π) := by
  intro P B
  rw [pushed_reduced, compress_product, h, pushed_reduced]

theorem pushed_extraction [FiniteDimensional ℂ F.E]
    (X : Split H R L) (Y : Split A R E) (X' : Split H F L') (Y' : Split A F E')
    (D : Channel H A) (Λ : Channel L E) (Q : Channel R F)
    (h : ProductAction X Y D.pull (identityOp R) Λ.pull)
    {ω : State L} {τ : State E} (hτ : Reduced Λ.pull ω τ) :
    Reduced (extract X' Y' D).pull (pushed (compress X X' Q) ω)
      (pushed (compress Y Y' Q) τ) := by
  intro B
  rw [pushed_reduced, pushed_reduced, compress_extract X Y X' Y' D Λ Q h, hτ]

private theorem dyad_read (ρ : State H) (P B : Op H) :
    dyadRead ρ P B = ρ.read (P.adjoint * B * P) := by
  unfold dyadRead Density.read
  apply tsum_congr
  intro i
  rw [ev, mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]

private theorem dyad_read_one (ρ : State H) (P : Op H) :
    dyadRead ρ P 1 = (dyadMass ρ P : ℂ) := by
  rw [dyadRead, dyadMass, Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  simp only [ev, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

theorem pushed_dyad_read [FiniteDimensional ℂ F.E]
    (J : Split H R L) (J' : Split H F L') (Q : Channel R F)
    (ω : State L) (P : Op H) (B : Op L') :
    dyadRead (pushed (compress J J' Q) ω) (J'.left.pull P) B =
      dyadRead ω (J.left.pull P) ((compress J J' Q).pull B) := by
  rw [dyad_read, pushed_reduced, compress_dyad, dyad_read]

theorem pushed_dyad_mass [FiniteDimensional ℂ F.E]
    (J : Split H R L) (J' : Split H F L') (Q : Channel R F) (ω : State L) (P : Op H) :
    dyadMass (pushed (compress J J' Q) ω) (J'.left.pull P) = dyadMass ω (J.left.pull P) := by
  apply Complex.ofReal_injective
  simpa only [dyad_read_one, (compress J J' Q).total] using pushed_dyad_read J J' Q ω P 1

/-- The original normalized joint dyad, its field marginal and its extracted output
push forward together. The weighted identity also holds for zero-mass dyads. -/
theorem pushed_normalized_dyad [FiniteDimensional ℂ F.E]
    (X : Split H R L) (Y : Split A R E) (X' : Split H F L') (Y' : Split A F E')
    (D : Channel H A) (Λ : Channel L E) (Q : Channel R F)
    (h : ProductAction X Y D.pull (identityOp R) Λ.pull)
    (ω ωj : State L) (ρj : State H) (τj : State E) (P : Op H) (mass : ℝ)
    (hωj : ∀ B, dyadRead ω (X.left.pull P) B = (mass : ℂ) * ωj.read B)
    (hρj : Reduced X.left.pull ωj ρj) (hτj : Reduced Λ.pull ωj τj) :
    (∀ B, dyadRead (pushed (compress X X' Q) ω) (X'.left.pull P) B =
      (mass : ℂ) * (pushed (compress X X' Q) ωj).read B) ∧
    Reduced X'.left.pull (pushed (compress X X' Q) ωj) ρj ∧
    Reduced (extract X' Y' D).pull (pushed (compress X X' Q) ωj)
      (pushed (compress Y Y' Q) τj) := by
  refine ⟨fun B => ?_, pushed_left X X' Q hρj,
    pushed_extraction X Y X' Y' D Λ Q h hτj⟩
  rw [pushed_dyad_read, hωj, pushed_reduced]

/-- The compressed relative pair uses the original field state, channel and register
marginal, and the pushed reference marginal. -/
theorem reference_test [FiniteDimensional ℂ F.E]
    (X : Split H R L) (Y : Split (Dits n) R E) (X' : Split H F L') (Y' : Split (Dits n) F E')
    (D : Channel H (Dits n)) (Λ : Channel L E) (Q : Channel R F)
    {M : Algebra H} (hD : Accessible M D.pull)
    (h : ProductAction X Y D.pull (identityOp R) Λ.pull)
    {ρ : State H} {ω : State L} {τ π : State E} {a : State (Dits n)} {b : State R}
    (hρ : Reduced X.left.pull ω ρ) (hτ : Reduced Λ.pull ω τ)
    (ha : Reduced Y.left.pull τ a) (hb : Reduced Y.right.pull τ b) (hπ : productState Y a b π) :
    Comm.referenceTest M ρ
      (relative (pushed (compress Y Y' Q) τ) (pushed (compress Y Y' Q) π)) :=
  ⟨F, L', X', pushed (compress X X' Q) ω, pushed_left X X' Q hρ,
    n, E', Y', D, extract X' Y' D, pushed (compress Y Y' Q) τ,
    hD, extract_action X' Y' D, pushed_extraction X Y X' Y' D Λ Q h hτ,
    a, pushed Q b, pushed (compress Y Y' Q) π, pushed_left Y Y' Q ha,
    pushed_right Y Y' Q hb, pushed_product Y Y' Q hπ, rfl⟩

section Erasure

variable (S : Submodule ℂ R.E) [FiniteDimensional ℂ S]

/-- The retained subspace with one orthogonal erasure flag. -/
abbrev flaggedSpace : Hilbert := .mk (WithLp 2 (S × ℂ))

instance flaggedSpace_finite : FiniteDimensional ℂ (flaggedSpace S).E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ S ℂ).toLinearEquiv.symm.finiteDimensional

/-- Embed the retained subspace orthogonally to the flag. -/
def keepIso : S →ₗᵢ[ℂ] (flaggedSpace S).E where
  toFun x := WithLp.toLp 2 (x, 0)
  map_add' x y := by
    change WithLp.toLp 2 (x + y, (0 : ℂ)) = WithLp.toLp 2 (x + y, 0 + 0)
    rw [zero_add]
  map_smul' c x := by
    change WithLp.toLp 2 (c • x, (0 : ℂ)) = WithLp.toLp 2 (c • x, c • 0)
    rw [smul_zero]
  norm_map' x := WithLp.norm_toLp_fst 2 S ℂ x

def flagVector : (flaggedSpace S).E := WithLp.toLp 2 (0, 1)

theorem flag_norm : ‖flagVector S‖ = 1 := by
  exact (WithLp.norm_toLp_snd 2 S ℂ 1).trans norm_one

theorem flag_orthogonal (x : S) : ⟪flagVector S, keepIso S x⟫_ℂ = 0 := by
  change ⟪WithLp.toLp 2 ((0 : S), (1 : ℂ)), WithLp.toLp 2 (x, (0 : ℂ))⟫_ℂ = 0
  simp [WithLp.prod_inner_apply]

private def keptColumn : Between R (flaggedSpace S) :=
  (keepIso S).toContinuousLinearMap.comp S.orthogonalProjectionOnto

private def column {ι : Type} (b : HilbertBasis ι ℂ R.E) :
    Option ι → Between R (flaggedSpace S)
  | none => keptColumn S
  | some j => (outer (flagVector S) (b j)).comp Sᗮ.starProjection

private theorem option_sum {ι V : Type} [AddCommMonoid V] [TopologicalSpace V]
    [ContinuousAdd V] (f : Option ι → V) {a : V} (h : HasSum (fun j => f (some j)) a) :
    HasSum f (f none + a) := by
  let e : ι ⊕ Unit ≃ Option ι := (Equiv.optionEquivSumPUnit ι).symm
  apply e.hasSum_iff.mp
  rw [add_comm]
  exact h.sum (hasSum_unique (fun _ : Unit => f none))

private theorem column_mass {ι : Type} (b : HilbertBasis ι ℂ R.E) (x : R.E) :
    HasSum (fun j => ‖column S b j x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := option_sum (fun j => ‖column S b j x‖ ^ 2)
    ((basisSquares b (Sᗮ.starProjection x)).congr_fun fun j => by
      simp only [column, ContinuousLinearMap.comp_apply, outer,
        InnerProductSpace.rankOne_apply, norm_smul]
      rw [show ‖flagVector S‖ = 1 from flag_norm S, mul_one])
  change HasSum _ (‖(keepIso S) (S.orthogonalProjectionOnto x)‖ ^ 2 +
    ‖Sᗮ.orthogonalProjectionOnto x‖ ^ 2) at h
  rw [(keepIso S).norm_map, ← S.norm_sq_eq_add_norm_sq_projection x] at h
  exact h

private def erasedStack {ι : Type} (b : HilbertBasis ι ℂ R.E) :
    R.E →L[ℂ] Idle (flaggedSpace S) (Option ι) :=
  stack (column S b) (fun x => (column_mass S b x).summable)
    (fun x => (column_mass S b x).tsum_eq.le)

/-- A normal, trace-preserving finite reference compression with one erasure flag. -/
def erase {ι : Type} (b : HilbertBasis ι ℂ R.E) : Channel R (flaggedSpace S) where
  toOperation := dilation (erasedStack S b) (stackBound _ _ _)
  total := by
    apply operatorDiag
    intro x
    apply (dilatedPair (erasedStack S b) 1 x x).unique
    change HasSum (fun j => ⟪column S b j x, (1 : Op (flaggedSpace S)) (column S b j x)⟫_ℂ)
      ⟪x, (1 : Op R) x⟫_ℂ
    simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    exact Complex.hasSum_ofReal.mpr (column_mass S b x)

/-- The pull has the retained matrix corner and the complement probability
tested against the orthogonal flag. -/
theorem erase_pull {ι : Type} (b : HilbertBasis ι ℂ R.E) (B : Op (flaggedSpace S)) :
    (erase S b).pull B = sandwich (keptColumn S) B +
      ev (flagVector S) B • Sᗮ.starProjection := by
  apply operatorDiag
  intro x
  apply (dilatedPair (erasedStack S b) B x x).unique
  change HasSum (fun j => ⟪column S b j x, B (column S b j x)⟫_ℂ) _
  rw [add_apply, inner_add_right, sandwichEntry, smul_apply, inner_smul_right]
  have hp : ⟪x, Sᗮ.starProjection x⟫_ℂ = (‖Sᗮ.starProjection x‖ ^ 2 : ℝ) := by
    rw [← Sᗮ.inner_starProjection_left_eq_right, Submodule.starProjection_apply,
      ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    rfl
  rw [hp]
  apply option_sum
  apply ((Complex.hasSum_ofReal.mpr (basisSquares b (Sᗮ.starProjection x))).mul_left
    (ev (flagVector S) B)).congr_fun
  intro j
  simp only [column, ContinuousLinearMap.comp_apply, outer, InnerProductSpace.rankOne_apply,
    map_smul, inner_smul_left, inner_smul_right, ev, Complex.ofReal_pow]
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

end Erasure

section Approximation

variable {ι : Type} (b : HilbertBasis ι ℂ R.E)

/-- The finite reference subspaces are directed by the finite subsets of a basis. -/
def referenceHead (s : Finset ι) : Submodule ℂ R.E :=
  Submodule.span ℂ (s.image b : Set R.E)

instance referenceHead_finite (s : Finset ι) : FiniteDimensional ℂ (referenceHead b s) :=
  FiniteDimensional.span_of_finite ℂ (s.image b).finite_toSet

theorem referenceHead_projection (s : Finset ι) :
    (referenceHead b s).starProjection = truncate b s := by
  let c := OrthonormalBasis.span b.orthonormal s
  unfold referenceHead
  rw [c.starProjection_eq_sum_rankOne, truncate, ← Finset.sum_coe_sort s]
  simp only [c, OrthonormalBasis.span_apply]

/-- Each finite reference channel retains a basis head and one orthogonal flag. -/
def headChannel (s : Finset ι) : Channel R (flaggedSpace (referenceHead b s)) :=
  erase (referenceHead b s) b

/-- The lifted retained corners converge strongly on the original joint carrier. -/
theorem joint_head_strong (J : Split A R E) (z : E.E) :
    Tendsto (fun s : Finset ι => J.right.pull (truncate b s) z) atTop (𝓝 z) := by
  let P (s : Finset ι) := J.right.pull (truncate b s)
  have hP (s : Finset ι) : ‖P s‖ ≤ 1 :=
    (pullNorm J.right.toOperation _).trans (truncateBound b s)
  have h (p : A.E × R.E) : Tendsto (fun s => P s (J.pair p.1 p.2))
      atTop (𝓝 (J.pair p.1 p.2)) := by
    simp only [P, J.second]
    exact ((pairWith (swapLegs J) p.1).continuous.tendsto _).comp (truncateStrong b p.2)
  let v : A.E × R.E → E.E := fun p => J.pair p.1 p.2
  have hs (f : (A.E × R.E) →₀ ℂ) :
      Tendsto (fun s => P s (Finsupp.linearCombination ℂ v f)) atTop
        (𝓝 (Finsupp.linearCombination ℂ v f)) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    exact tendsto_finsetSum _ fun p _ => (h p).const_smul (f p)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp (pairTotal J) z (ε / 3) (by positivity)
  let y := Finsupp.linearCombination ℂ v f
  have hz : dist z y < ε / 3 := hf
  filter_upwards [Metric.tendsto_nhds.mp (hs f) (ε / 3) (by positivity)] with s hsy
  have hd : dist (P s z) (P s y) ≤ dist z y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa only [one_mul] using (P s).le_of_opNorm_le (hP s) (z - y)
  have he := dist_triangle4 (P s z) (P s y) y z
  rw [dist_comm y z] at he
  change dist (P s y) y < ε / 3 at hsy
  change dist (P s z) z < ε
  linarith

/-- Normal convergence of original joint state readings on the retained corners. -/
theorem joint_head_reads (J : Split A R E) (τ : State E) (B : Op E) :
    Tendsto (fun s : Finset ι => τ.read (sandwich (J.right.pull (truncate b s)) B))
      atTop (𝓝 (τ.read B)) := by
  let P (s : Finset ι) := J.right.pull (truncate b s)
  have hP (s : Finset ι) : ‖P s‖ ≤ 1 :=
    (pullNorm J.right.toOperation _).trans (truncateBound b s)
  let u := fun i => τ.vec i
  have hu := τ.trace_one.summable.mul_left ‖B‖
  change Tendsto (fun s => ∑' i, ⟪u i, sandwich (P s) B (u i)⟫_ℂ)
    atTop (𝓝 (∑' i, ⟪u i, B (u i)⟫_ℂ))
  apply tendsto_tsum_of_dominated_convergence hu
  · intro i
    simp only [sandwichEntry]
    have h := joint_head_strong b J (u i)
    exact h.inner (𝕜 := ℂ) ((B.continuous.tendsto _).comp h)
  · refine Eventually.of_forall fun s i => ?_
    rw [sandwichEntry]
    refine (diagonalBound (T := B) le_rfl (P s (u i))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    simpa only [one_mul] using (P s).le_of_opNorm_le (hP s) (u i)

/-- The original-carrier corner reads converge in predual norm, as normal
functionals that may carry less than unit mass. -/
theorem joint_head_read_norm (J : Split A R E) (τ : State E) :
    Tendsto (fun s : Finset ι =>
      ‖(readFunctional τ).comp (sandwich (J.right.pull (truncate b s))) -
        readFunctional τ‖) atTop (𝓝 0) := by
  let P (s : Finset ι) := J.right.pull (truncate b s)
  have hP (s : Finset ι) (z : E.E) : ‖P s z‖ ≤ ‖z‖ := by
    have h := (pullNorm J.right.toOperation (truncate b s)).trans (truncateBound b s)
    simpa only [one_mul] using (P s).le_of_opNorm_le h z
  let e (s : Finset ι) (i : ℕ) := 2 * ‖P s (τ.vec i) - τ.vec i‖ * ‖τ.vec i‖
  have he (s : Finset ι) (i : ℕ) : e s i ≤ 4 * ‖τ.vec i‖ ^ 2 := by
    have h := (norm_sub_le (P s (τ.vec i)) (τ.vec i)).trans
      (add_le_add (hP s (τ.vec i)) le_rfl)
    calc
      e s i ≤ 2 * (‖τ.vec i‖ + ‖τ.vec i‖) * ‖τ.vec i‖ := by
        unfold e
        gcongr
      _ = 4 * ‖τ.vec i‖ ^ 2 := by ring
  have hs (s : Finset ι) : Summable (e s) :=
    Summable.of_nonneg_of_le (fun _ => by unfold e; positivity) (he s)
      (τ.trace_one.summable.mul_left 4)
  have hlim : Tendsto (fun s => ∑' i, e s i) atTop (𝓝 0) := by
    suffices h : Tendsto (fun s => ∑' i, e s i) atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) by
      simpa using h
    apply tendsto_tsum_of_dominated_convergence (τ.trace_one.summable.mul_left 4)
    · intro i
      have h := (joint_head_strong b J (τ.vec i)).sub
        (tendsto_const_nhds (x := τ.vec i))
      simpa only [e, sub_self, norm_zero, mul_zero, zero_mul] using
        (h.norm.const_mul 2).mul_const ‖τ.vec i‖
    · exact Eventually.of_forall fun s i => by rw [Real.norm_of_nonneg (by unfold e; positivity)]; exact he s i
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro s
  apply ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun _ => by unfold e; positivity)
  intro B
  change ‖τ.read (sandwich (P s) B) - τ.read B‖ ≤ _
  rw [Density.read, Density.read, ← Summable.tsum_sub (readSum τ _).summable (readSum τ _).summable]
  have hd (i : ℕ) :
      ‖⟪τ.vec i, sandwich (P s) B (τ.vec i)⟫_ℂ - ⟪τ.vec i, B (τ.vec i)⟫_ℂ‖ ≤
        (e s i) * ‖B‖ := by
    let z := τ.vec i
    rw [sandwichEntry]
    change ‖⟪P s z, B (P s z)⟫_ℂ - ⟪z, B z⟫_ℂ‖ ≤ _
    have hsplit : ⟪P s z, B (P s z)⟫_ℂ - ⟪z, B z⟫_ℂ =
        ⟪P s z - z, B (P s z)⟫_ℂ + ⟪z, B (P s z - z)⟫_ℂ := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [hsplit]
    calc
      _ ≤ ‖⟪P s z - z, B (P s z)⟫_ℂ‖ + ‖⟪z, B (P s z - z)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖P s z - z‖ * (‖B‖ * ‖z‖) + ‖z‖ * (‖B‖ * ‖P s z - z‖) :=
        add_le_add ((norm_inner_le_norm _ _).trans (by
          gcongr
          exact (B.le_opNorm _).trans (by gcongr; exact hP s z)))
          ((norm_inner_le_norm _ _).trans (by gcongr; exact B.le_opNorm _))
      _ = e s i * ‖B‖ := by unfold e z; ring
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hd ((hs s).mul_right ‖B‖)
  exact (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum hd ((hs s).mul_right ‖B‖)).trans_eq tsum_mul_right)

end Approximation

end QG.Scalar.Laboratory.ReferenceCompression
