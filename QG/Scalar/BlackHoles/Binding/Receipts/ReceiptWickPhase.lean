import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptSwap
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptCubicSquare
import QG.Scalar.Laboratory.Resets.FiniteResetPhase

/-! Wick ordering and the unitary strong limit in the original receipt coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory

namespace QG.Scalar.Binding.ReceiptWickPhase

open private cubic_expansion wickCubic_sub from QG.Scalar.Laboratory.Resets.FiniteResetPolynomial

set_option maxHeartbeats 900000

variable {c : Constants} {n : ℕ}

private def center (A : Shear c) (u : Fin n → realFrameSpace) (x : Fin n → ℝ) : ℝ :=
  let v := ∑ j, x j • u j
  A.A v v v - ∑ j, (A.A (v + u j) (v + u j) (v + u j) +
    A.A (v - u j) (v - u j) (v - u j) - 2 * A.A v v v) / 2

private theorem center_eq_wick (A : Shear c) (u : Fin n → realFrameSpace) (x : Fin n → ℝ) :
    center A u x = wickCubic (fun i j k => A.A (u i) (u j) (u k)) x := by
  let v := ∑ j, x j • u j
  have hSquare (j : Fin n) :
      (A.A (v + u j) (v + u j) (v + u j) + A.A (v - u j) (v - u j) (v - u j) -
        2 * A.A v v v) / 2 = 3 * A.A v (u j) (u j) := by
    rw [A.even v (u j)]
    ring
  have hCubic : A.A v v v =
      ∑ i, ∑ j, ∑ k, A.A (u i) (u j) (u k) * (x i * x j * x k) := by
    simp only [v, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [A.swap₁ (u k) (u j) (u i), A.swap₂ (u j) (u k) (u i), A.swap₁ (u j) (u i) (u k)]
    ring
  have hTrace : (∑ j, 3 * A.A v (u j) (u j)) =
      3 * ∑ i, ∑ j, A.A (u i) (u j) (u j) * x i := by
    simp only [v, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold center
  simp_rw [← show v = ∑ j, x j • u j from rfl, hSquare]
  rw [hCubic, hTrace]
  exact (cubic_expansion (fun i j k => A.A (u i) (u j) (u k)) x
    (fun i j k => A.swap₁ (u i) (u j) (u k)) (fun i j k => A.swap₂ (u i) (u j) (u k))).symm

private theorem trace_difference (a b : ℝ) (u v w y : Fin n → ℝ) :
    a - b - ∑ j, (u j - v j + (w j - y j) - 2 * (a - b)) / 2 =
      (a - ∑ j, (u j + w j - 2 * a) / 2) - (b - ∑ j, (v j + y j - 2 * b) / 2) := by
  have h (j : Fin n) : (u j - v j + (w j - y j) - 2 * (a - b)) / 2 =
      (u j + w j - 2 * a) / 2 - (v j + y j - 2 * b) / 2 := by ring
  simp only [h, Finset.sum_sub_distrib]
  ring

private theorem cylinder_cauchy {H : Hilbert} (S : Sectors H) (b : WhiteBasis)
    (C : ℕ → ℕ → ℕ → ℝ) {w : Lp ℝ 2 Gaussian.law} (hw : Tendsto (wickCubicVector C) atTop (𝓝 w))
    (t : ℝ) (u : realFrameSpace) :
    CauchySeq fun n => S.cylinder b (wickCubic_measurable (fun i j k : Fin n =>
      C i.val j.val k.val)) t (S.M u S.vac) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hw.cauchySeq
    (ε / Real.sqrt (t ^ 2 + 1)) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  let p := wickCubicPrefix C m
  let q := wickCubicPrefix C N
  have hp : Measurable p := wickCubic_measurable _
  have hq : Measurable q := wickCubic_measurable _
  have hpq : MemLp (fun a => p a - q (initial hm a)) 2 (gaussLaw 0) :=
    (wickCubic_memLp _).sub ((wickCubic_memLp _).comp_measurePreserving (initial_preserving hm))
  have hi := (memLp_two_iff_integrable_sq hpq.aestronglyMeasurable).mp hpq
  have hBound := S.cylinder_dist b hp (hq.comp (initial_preserving hm).measurable) hi t
  have hDist : 0 ≤ dist (wickCubicVector C m) (wickCubicVector C N) := dist_nonneg
  have hSmall := (sq_lt_sq₀ hDist (by positivity)).mpr (hN m hm)
  rw [dist_eq_norm, wickCubicVector_sub_norm_sq_eq_integral C hm] at hSmall
  rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + 1)] at hSmall
  have hFinal : t ^ 2 * (∫ x, (p x - q (initial hm x)) ^ 2 ∂gaussLaw 0) < ε ^ 2 := by
    have hPos : 0 < t ^ 2 + 1 := by positivity
    have hh := (lt_div_iff₀ hPos).mp hSmall
    have hInt : 0 ≤ ∫ x, (p x - q (initial hm x)) ^ 2 ∂gaussLaw 0 :=
      integral_nonneg fun _ => sq_nonneg _
    change (∫ x, (p x - q (initial hm x)) ^ 2 ∂gaussLaw 0) * (t ^ 2 + 1) < ε ^ 2 at hh
    nlinarith only [hh, hInt]
  change dist (S.cylinder b hp t (S.M u S.vac)) (S.cylinder b hq t (S.M u S.vac)) < ε
  rw [S.cylinder_initial b hq hm t, S.cylinder_M, S.cylinder_M, LinearIsometryEquiv.dist_map]
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp (hBound.trans_lt hFinal)

/-- Square summability of the symmetric tensor gives a unitary limit of
the exact ordered prefixes, for every real phase parameter. -/
theorem exists_prefix_phase {H : Hilbert} (S : Sectors H) (b : WhiteBasis)
    (C : ℕ → ℕ → ℕ → ℝ) (hSym : CubicSymmetric C)
    (hSquare : Summable (fun p : ℕ × ℕ × ℕ => (C p.1 p.2.1 p.2.2) ^ 2)) (t : ℝ) :
    ∃ V : Unitary H H, ∀ v, Tendsto (fun n : ℕ => S.cylinder b
      (wickCubic_measurable (fun i j k : Fin n => C i.val j.val k.val)) t v) atTop (𝓝 (V v)) := by
  obtain ⟨w, hw, _⟩ := wickCubicVector_limit C hSym hSquare
  apply unitary_limit S.M_total _ (cylinder_cauchy S b C hw t)
  intro u
  simpa only [S.cylinder_symm] using cylinder_cauchy S b C hw (-t) u

open ReceiptWhiteProjection (project project_rep whiteSpan)
open ReceiptCubicSquare (difference difference_swap₁ difference_swap₂ summable_projectedDifference)

variable {x : Realized c} {F : Barrier} {s : Span F} {R T a₀ a₁ : ℝ}

private abbrev orthogonalCut (L : Catch s R T a₀ a₁) (H : Harmonics) (hR : 0 < R) :=
  (whiteSpan L c H hR).starProjection

private theorem contracted_diagonal (A : Shear c) (L : Catch s R T a₀ a₁)
    (H : Harmonics) (hR : 0 < R) (u : realFrameSpace) (f : Amp) (he : frameRep u =ᵐ[volume] f) :
    contracted c A.cut (project L c H hR) f =
      difference A (orthogonalCut (c := c) L H hR) u u u := by
  have ha : Amplitude f := by
    refine ⟨fun i => (memLp_congr_ae (he.fun_comp fun a => a i)).mp ((frameRep_real u).1.1 i), ?_⟩
    filter_upwards [(frameRep_real u).1.2, he] with k hk heq
    exact heq ▸ hk
  have hf : RealSection f := ⟨ha,
    ((realMate_congr he).symm.trans (frameRep_real u).2).trans he⟩
  have hp := project_rep L c H hR f hf u he
  have hw := white_congr c.hbar he
  have hproj : white c.hbar (frameRep (orthogonalCut (c := c) L H hR u)) =ᵐ[volume]
      white c.hbar (project L c H hR f) := by rw [hp]
  change primitive c A.cut (white c.hbar f) -
    primitive c A.cut (white c.hbar (f - project L c H hR f)) = _
  rw [white_sub, A.diag_of_ae hw, A.diag_sub hw hproj]
  rfl

/-- The finite-difference subtraction in the frozen receipt is exactly the
Wick trace of its projected cubic in the original white basis. -/
theorem wickAction_eq_prefix (A : Shear c) (b : WhiteBasis)
    (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = QG.Boson.frame b)
    (L : Catch s R T a₀ a₁) (H : Harmonics) (hR : 0 < R) (z : Fin n → ℝ) :
    wickAction x (project L c H hR) z = wickCubicPrefix
      (fun i j k => difference A (orthogonalCut (c := c) L H hR) (b i) (b j) (b k)) n z := by
  let P := orthogonalCut (c := c) L H hR
  let Q := fun u : realFrameSpace => u - P u
  let v := QG.Boson.assemble b z
  have hAdd (u w : realFrameSpace) : Q (u + w) = Q u + Q w := by
    simp only [Q, map_add]
    abel
  have hSub (u w : realFrameSpace) : Q (u - w) = Q u - Q w := by
    simp only [Q, map_sub]
    abel
  have hSum : Q v = ∑ j : Fin n, z j • Q (b j.val) := by
    have hScalar (j : Fin n) : P (z j • b j.val) = z j • P (b j.val) := P.map_smulₛₗ _ _
    simp only [v, Q, QG.Boson.assemble, map_sum, hScalar, ← Finset.sum_sub_distrib, smul_sub]
  have h := contracted_diagonal A L H hR v _ (frameRep_assemble b z)
  have hp (j : Fin n) := contracted_diagonal A L H hR (v + b j.val)
    (combination (QG.Boson.frame b) z + QG.Boson.frame b j.val)
    ((frameRep_add v (b j.val)).trans ((frameRep_assemble b z).add EventuallyEq.rfl))
  have hm (j : Fin n) := contracted_diagonal A L H hR (v - b j.val)
    (combination (QG.Boson.frame b) z - QG.Boson.frame b j.val)
    ((frameRep_sub v (b j.val)).trans ((frameRep_assemble b z).sub EventuallyEq.rfl))
  have hc (u : realFrameSpace) : difference A P u u u = A.A u u u - A.A (Q u) (Q u) (Q u) := rfl
  dsimp only [wickAction]
  rw [hCut, hBasis, h]
  simp_rw [hp, hm]
  change difference A P v v v - ∑ j : Fin n, (difference A P (v + b j.val) (v + b j.val)
    (v + b j.val) + difference A P (v - b j.val) (v - b j.val) (v - b j.val) -
    2 * difference A P v v v) / 2 = _
  calc
    _ = center A (fun j : Fin n => b j.val) z - center A (fun j : Fin n => Q (b j.val)) z := by
      simp only [hc, hAdd, hSub, center, ← hSum, ← show v = ∑ j : Fin n, z j • b j.val from rfl]
      apply trace_difference
    _ = _ := by
      rw [center_eq_wick A (fun j : Fin n => b j.val) z,
        center_eq_wick A (fun j : Fin n => Q (b j.val)) z, wickCubic_sub]
      rfl

open QG.Recognition (wave)

/-- The receipt's own Wick multipliers converge strongly, with their prescribed
sign and the same installed conjugation on every vector. -/
theorem exists_wick_phase (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = QG.Boson.frame b)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint b n)
    (L : Catch s R T a₀ a₁) (H : Harmonics) (hR : 0 < R) :
    ∃ phase : Unitary x.H x.H, ∀ v,
      Tendsto (fun n : ℕ => x.J ((x.θ.boundary.cut.joint n).bounded
        (fun z => forward c.hbar 1 (wickAction x (project L c H hR) z)) (ordinary x v)))
        atTop (𝓝 (phase v)) := by
  let P := orthogonalCut (c := c) L H hR
  let C := fun i j k => difference A P (b i) (b j) (b k)
  have hSym : CubicSymmetric C :=
    ⟨fun i j k => difference_swap₁ A P (b i) (b j) (b k),
      fun i j k => difference_swap₂ A P (b i) (b j) (b k)⟩
  have hSquare : Summable (fun p : ℕ × ℕ × ℕ => (C p.1 p.2.1 p.2.2) ^ 2) :=
    summable_projectedDifference A b (whiteSpan L c H hR)
  obtain ⟨V, hV⟩ := exists_prefix_phase S b C hSym hSquare (-1 / c.hbar)
  refine ⟨(x.J.symm.trans V).trans x.J, fun v => ?_⟩
  apply ((x.J.continuous.tendsto (V (ordinary x v))).comp (hV (ordinary x v))).congr
  intro n
  rw [Function.comp_apply, S.cylinder_apply, hJoint n]
  have hFun : wave (-1 / c.hbar) ∘ wickCubicPrefix C n =
      (fun z => forward c.hbar 1 (wickAction x (project L c H hR) z)) := by
    funext z
    rw [wickAction_eq_prefix A b hCut hBasis]
    change wave (-1 / c.hbar) (wickCubicPrefix C n z) = forward c.hbar 1 (wickCubicPrefix C n z)
    simp only [wave, forward, one_mul]
    congr 1
    push_cast
    ring
  exact congrArg (fun f => x.J ((S.joint b n).bounded f (ordinary x v))) hFun

/-- The common spectral coordinates suffice to construct the full canonical
swap and its Wick phase for every dated receipt catch. -/
theorem exists_physical_swap (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = QG.Boson.frame b)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint b n)
    (L : Catch s R T a₀ a₁) (H : Harmonics) (hR : 0 < R) {K : Hilbert}
    (J : Split x.H (ReceiptApparatus.Memory L.count) K) :
    ∃ W : Swap x H L, W.kit = ReceiptApparatus.kit L hR J ∧ W.P = project L c H hR := by
  obtain ⟨phase, hPhase⟩ := exists_wick_phase A S b hCut hBasis hJoint L H hR
  obtain ⟨W, hKit, hP, _⟩ := ReceiptSwap.exists_swap L H hR J phase hPhase
  exact ⟨W, hKit, hP⟩

end QG.Scalar.Binding.ReceiptWickPhase
