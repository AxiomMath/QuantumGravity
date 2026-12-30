import QG.Scalar.BlackHoles.Records.Outgoing.PostdriveBodyContact
import QG.Scalar.BlackHoles.Records.Outgoing.AutonomousConstruction
import QG.Scalar.BlackHoles.Records.OpticalTransport.MountedFlightArmTick
import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

/-! The coherent partial emit stays on the literal finite price block. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Spectral Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven

open private installedContactUnitary installedContactUnitary_apply
  from QG.Scalar.BlackHoles.Records.Outgoing.PostdriveBodyContact
open private initialClockProfile_support from QG.Scalar.BlackHoles.Records.Outgoing.InitialClockPacket
open private EmitActive EmitActive.mk emitDimension activeLevel activeTag emitTag emitColumn
  emitColumn_gram emitColumn_apply sampledContactMatrix write_at write_twice write_current
  from QG.Scalar.BlackHoles.Records.Outgoing.SampledContactGate

set_option backward.isDefEq.respectTransparency false

variable {K : Hilbert}

private theorem positiveLog_forward_commutes (U : Unitary K K) (P : Op K)
    (h₁ : Commute P (unitaryOp U)) (h₂ : Commute P (unitaryOp U).adjoint)
    (s : ℝ) (v : K.E) :
    P ((positiveUnitaryLog U).bounded (forward 1 s) v) =
      (positiveUnitaryLog U).bounded (forward 1 s) (P v) := by
  let S := positiveUnitaryLog U
  let WAIT (t : ℝ) := spectralWait S (-t)
  have hW : Stone S WAIT := stoneOfGroup S fun t w => by
    change S.bounded (forward 1 (-t)) w = S.bounded (wave t) w
    rw [forwardWave, neg_neg, div_one]
  let A : Algebra K := {unitaryOp U}
  have hL : logValue S ∈ generated A :=
    positiveUnitaryLog_mem_generated U (Set.mem_singleton _)
  have hPL : Commute P (logValue S) := by
    apply (hL P ?_).symm
    rintro T (hT | ⟨V, hV, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hT]
      exact h₁
    · rw [Set.mem_singleton_iff.mp hV]
      exact h₂
  have hp (v w : K.E) (hv : Graph S.operator v w) :
      Graph S.operator (P v) ((1 : ℝ) • P w) := by
    rw [one_smul, graphUnique hv (positiveUnitaryLog_graph U v)]
    have he := DFunLike.congr_fun hPL.eq v
    change P (logValue S v) = logValue S (P v) at he
    rw [he]
    exact positiveUnitaryLog_graph U (P v)
  have h := QG.Scalar.Scattering.stone_group_intertwines hW hW P 1 hp (-s) v
  rw [one_mul] at h
  change P (S.bounded (forward 1 (-(-s))) v) = S.bounded (forward 1 (-(-s))) (P v) at h
  rwa [neg_neg] at h

private theorem forward_mem_finite_span {ι : Type} [Fintype ι] (U : Unitary K K)
    (row : ι → K.E) (hU : ∀ i, U (row i) ∈ Submodule.span ℂ (Set.range row))
    {v : K.E} (hv : v ∈ Submodule.span ℂ (Set.range row)) (s : ℝ) :
    (positiveUnitaryLog U).bounded (forward 1 s) v ∈ Submodule.span ℂ (Set.range row) := by
  let S := Submodule.span ℂ (Set.range row)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range row)
  let : CompleteSpace S := FiniteDimensional.complete ℂ S
  have hm (w : K.E) (hw : w ∈ S) : U w ∈ S := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
    rw [map_sum]
    simp only [map_smul]
    exact S.sum_mem fun i _ => S.smul_mem (a i) (hU i)
  let T : S →ₗ[ℂ] S := ((unitaryOp U).toLinearMap).restrict (fun w hw => hm w hw)
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp
    (fun a b h => Subtype.ext (U.injective (congrArg Subtype.val h)))
  have horth (w : K.E) (hw : w ∈ Sᗮ) : U w ∈ Sᗮ := by
    refine (S.mem_orthogonal' (U w)).mpr ?_
    intro u hu
    obtain ⟨a, ha⟩ := hsurj ⟨u, hu⟩
    have he : U (a : K.E) = u := congrArg Subtype.val ha
    rw [← he, U.inner_map_map]
    exact (S.mem_orthogonal' w).mp hw a a.property
  let P := S.starProjection
  have hcomm : Commute P (unitaryOp U) := by
    apply ContinuousLinearMap.ext
    intro w
    change P (U w) = U (P w)
    apply S.eq_starProjection_of_mem_orthogonal
    · exact hm _ (S.orthogonalProjectionOnto w).property
    · rw [← map_sub]
      exact horth _ (S.sub_starProjection_mem_orthogonal w)
  have hinv : Commute P (unitaryOp U).adjoint := by
    rw [show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
    apply ContinuousLinearMap.ext
    intro w
    change P (U.symm w) = U.symm (P w)
    apply U.injective
    rw [U.apply_symm_apply]
    have h := DFunLike.congr_fun hcomm.eq (U.symm w)
    change P (U (U.symm w)) = U (P (U.symm w)) at h
    rw [U.apply_symm_apply] at h
    exact h.symm
  apply S.starProjection_eq_self_iff.mp
  rw [positiveLog_forward_commutes U P hcomm hinv, S.starProjection_eq_self_iff.mpr hv]

private def coherentCoefficient (e v : K.E) : ℂ := ⟪e, v⟫_ℂ / ((‖e‖ ^ 2 : ℝ) : ℂ)

private theorem coherentCoefficient_norm_le (e v : K.E) (h : ‖v‖ ≤ ‖e‖) :
    ‖coherentCoefficient e v‖ ≤ 1 := by
  by_cases he : e = 0
  · simp [coherentCoefficient, he]
  rw [coherentCoefficient, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  apply (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr he))).mpr
  rw [one_mul, pow_two]
  exact (norm_inner_le_norm e v).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

private theorem sum_coherentCoefficient_of_mem_span {ι : Type} [Fintype ι]
    (row : ι → K.E) (horth : ∀ i k, i ≠ k → ⟪row i, row k⟫_ℂ = 0)
    {v : K.E} (hv : v ∈ Submodule.span ℂ (Set.range row)) :
    ∑ i, coherentCoefficient (row i) v • row i = v := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : row i = 0
  · simp [hi]
  have he : ⟪row i, ∑ k, a k • row k⟫_ℂ = a i * ((‖row i‖ ^ 2 : ℝ) : ℂ) := by
    change (innerSL ℂ (row i)) (∑ k, a k • row k) = _
    rw [map_sum, Finset.sum_eq_single i]
    · change ⟪row i, a i • row i⟫_ℂ = _
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    · intro k _ hk
      change ⟪row i, a k • row k⟫_ℂ = 0
      simp only [inner_smul_right, horth i k hk.symm, mul_zero]
    · simp
  rw [coherentCoefficient, he, mul_div_cancel_right₀]
  exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)

variable {c : Constants} {x : Realized c} {F : Barrier}
variable {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C δ : ℝ} {G : Housing M d R s₀ C δ} {T : Ports E t}
variable {H : HousingTensor G} {P : PortBank T}

/-- Retained rows of the installed active contact with the input spectators. -/
def bodyContactRow (u : t.Port) (j : JointColumn H P) (q : LevelIndex d R s₀)
    (ha : q.1.val + t.freq u * j.number u 0 ≤ s₀)
    (k : Fin (stored d R (q.1.val + t.freq u * j.number u 0) (t.freq u) q.2.val + 1)) :
    JointColumn H P :=
  {j with
    number := j.number.write u 0 k.val
    level := some (contactRowLevel u ha
      (contact_input_occupation (m := j.number u 0) (contact_freq_pos t u) q.2.isLt).1 k)}

/-- Every physical partial rotation of the chosen emit stays in its
literal equal-price block. The coefficients are continuous in both
variables and have modulus at most one, also for zero spectator input. -/
theorem bodyContactOrdinary_finite_block (hR : 0 < R) (u : t.Port) (z : Draw t)
    (j : JointColumn H P) (q : LevelIndex d R s₀) (hq : j.level = some q)
    (hj : j.armed = true) (ha : q.1.val + t.freq u * j.number u 0 ≤ s₀) :
    let row := bodyContactRow u j q ha
    ∃ a : _ → ℝ × ℝ → ℂ,
      (∀ k, ContDiff ℝ 1 (a k)) ∧
      (∀ k w, ‖a k w‖ ≤ 1) ∧
      (∀ w, bodyContactOrdinary hR u z j w = ∑ k, a k w • (row k).vector) ∧
      (∀ k, columnGridPrice (row k) = columnGridPrice j) ∧
      (∀ i k, i ≠ k → ⟪(row i).vector, (row k).vector⟫_ℂ = 0) := by
  dsimp only
  let n := q.1.val + t.freq u * j.number u 0
  have h := contact_input_occupation (m := j.number u 0) (contact_freq_pos t u) q.2.isLt
  let B : EmitActive u :=
    EmitActive.mk ⟨n, Nat.lt_succ_of_le ha⟩ q.2.val h.1 (j.number.write u 0 0) (write_at j.number u 0)
  let m : Fin (emitDimension (.inl B)) := ⟨j.number u 0, Nat.lt_succ_of_le h.2⟩
  let row := bodyContactRow u j q ha
  let v (k : Fin (emitDimension (.inl B))) := (row k).vector
  have hrow (k : Fin (emitDimension (.inl B))) :
      emitColumn (H := H) (P := P) ⟨.inl B, k⟩ (j.soft, j.rest, j.rotor) = row k := by
    change ({j with
      level := some (activeLevel B k)
      armed := true
      number := (j.number.write u 0 0).write u 0 k.val} : JointColumn H P) = row k
    rw [write_twice, ← hj]
    cases j
    rfl
  have hin : row m = j := by
    have hs : (activeLevel B m).1 = q.1 := by
      apply Fin.ext
      exact Nat.add_sub_cancel_right _ _
    have hlev : activeLevel B m = q := by
      obtain ⟨mass, label⟩ := q
      apply Sigma.ext hs
      exact (Fin.heq_ext_iff (congrArg (fun s : Fin (s₀ + 1) => D d R s.val) hs)).mpr rfl
    change ({j with
      level := some (activeLevel B m)
      number := j.number.write u 0 (j.number u 0)} : JointColumn H P) = j
    rw [hlev, ← hq, write_current]
  let U := installedContactUnitary (H := H) (P := P) hR u z
  have hU (i : Fin (emitDimension (.inl B))) : U (v i) ∈ Submodule.span ℂ (Set.range v) := by
    rw [show U (v i) = (row i).emitted u z from installedContactUnitary_apply hR u z (row i),
      ← hrow, ← emitColumn_apply]
    change (∑ k, sampledContactMatrix u z (.inl B) k i • _) ∈ _
    simp_rw [hrow]
    exact Submodule.sum_mem _ (fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k)))
  have hGram (i k : Fin (emitDimension (.inl B))) :
      ⟪v i, v k⟫_ℂ = if i = k then ⟪v m, v m⟫_ℂ else 0 := by
    rw [show v i = (emitColumn (H := H) (P := P) ⟨.inl B, i⟩
      (j.soft, j.rest, j.rotor)).vector from congrArg JointColumn.vector (hrow i).symm,
      show v k = (emitColumn (H := H) (P := P) ⟨.inl B, k⟩
        (j.soft, j.rest, j.rotor)).vector from congrArg JointColumn.vector (hrow k).symm,
      show v m = (emitColumn (H := H) (P := P) ⟨.inl B, m⟩
        (j.soft, j.rest, j.rotor)).vector from congrArg JointColumn.vector (hrow m).symm]
    simp only [emitColumn_gram, Sigma.mk.inj_iff, heq_eq_eq, true_and, ite_true]
  have horth (i k : Fin (emitDimension (.inl B))) (hne : i ≠ k) :
      ⟪v i, v k⟫_ℂ = 0 := by rw [hGram, ite_eq_right hne]
  have hnorm (i : Fin (emitDimension (.inl B))) : ‖v i‖ = ‖j.vector‖ := by
    have he := hGram i i
    rw [ite_eq_left rfl, show v m = j.vector from congrArg JointColumn.vector hin,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact_mod_cast he
  let walk := bodyContactOrdinary hR u z j
  refine ⟨fun i w => coherentCoefficient (v i) (walk w), ?_, ?_, ?_,
    fun k => contactRow_gridPrice u j q hq ha k, horth⟩
  · intro i
    exact (((innerSL ℂ (v i)).restrictScalars ℝ).contDiff.comp
      (bodyContactOrdinary_contDiff hR u z j)).div_const _
  · intro i w
    apply coherentCoefficient_norm_le
    rw [hnorm i]
    unfold walk bodyContactOrdinary positivePulseOrbit
    rw [norm_smul, forwardNorm, one_mul]
    exact le_of_eq ((spectralWait (positiveUnitaryLog U) _).norm_map _)
  · intro w
    symm
    apply sum_coherentCoefficient_of_mem_span v horth
    apply Submodule.smul_mem
    apply forward_mem_finite_span U v hU
    exact (congrArg JointColumn.vector hin) ▸ Submodule.subset_span (Set.mem_range_self m)

private theorem graph_finset_sum_smul {ι : Type} [Fintype ι] {L : PartialOp K}
    {v w : ι → K.E} (a : ι → ℂ) (h : ∀ i, Graph L (v i) (w i)) :
    Graph L (∑ i, a i • v i) (∑ i, a i • w i) := by
  apply graphMem.mpr
  have he : (∑ i, a i • (v i, w i)) = (∑ i, a i • v i, ∑ i, a i • w i) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
  rw [← he]
  exact L.graph.sum_mem fun i _ => L.graph.smul_mem _ (graphMem.mp (h i))

private theorem bare_pair_of_kit_derivative (Y : Engine E) {v w : E.kit.H.E}
    (h : HasDerivAt (fun s : ℝ => E.kit.free (c.length * s) v) (-Complex.I • w) 0)
    (a : Y.dial.H.E) :
    Graph Y.base.operator (Y.parts.pair v a) (Y.parts.pair w a) := by
  apply (spectral_forward_hasDerivAt_zero_iff Y.base _ _).mp
  simp_rw [Y.sum]
  exact ((pairWith Y.parts a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h |>.congr_deriv
    ((pairWith Y.parts a).map_smul (-Complex.I) w)

/-- The mounted bare graph of a finite set of matter rows lifts to any
whole-line clock column with those pointwise matter values. The scalar
clock coefficients may vary with the physical clock position. -/
theorem contactGraph_of_finite_rows {ι : Type} [Fintype ι] (Y : Engine E)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hF : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
      fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    (row : ι → E.kit.H.E) (L : Op E.kit.H)
    (hrow : ∀ k a, Graph Y.base.operator (Y.parts.pair (row k) a) (Y.parts.pair (L (row k)) a))
    (φ : (ClockL2 E.kit.H).E)
    (hφ : ∀ᵐ q ∂volume, φ q ∈ Submodule.span ℂ (Set.range row)) :
    Graph Y.base.operator (U.toContinuousLinearMap.adjoint φ)
      (U.toContinuousLinearMap.adjoint (L.compLp φ)) := by
  let S := Submodule.span ℂ (Set.range row)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range row)
  let : CompleteSpace S := FiniteDimensional.complete ℂ S
  let P := S.starProjection
  let A := U.toContinuousLinearMap.adjoint
  have hp : P.compLp φ = φ := by
    apply Lp.ext
    filter_upwards [P.coeFn_compLp' φ, hφ] with q hq hs
    exact hq.trans (S.starProjection_eq_self_iff.mpr hs)
  have hm (v : E.kit.H.E) (hv : v ∈ S) (a : Y.dial.H.E) :
      Graph Y.base.operator (Y.parts.pair v a) (Y.parts.pair (L v) a) := by
    obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
    change Graph Y.base.operator ((pairWith Y.parts a) (∑ k, α k • row k))
      ((pairWith Y.parts a) (L (∑ k, α k • row k)))
    simp only [map_sum, map_smul]
    exact graph_finset_sum_smul α (fun k => hrow k a)
  let v (i : Fin (dimension R Y.dial.T)) :=
    schmidtSlice (swapLegs Y.parts) (A φ) (ket i)
  have hv : A φ = ∑ i, Y.parts.pair (v i) (ket i) :=
    schmidtSlice_reconstruct (swapLegs Y.parts) (EuclideanSpace.basisFun _ ℂ) (A φ)
  have hsplit : A φ = ∑ i, Y.parts.pair (P (v i)) (ket i) := calc
    _ = Y.parts.left.pull P (A φ) := by
      rw [← fourierAdjoint_kit_map Y U hF, hp]
    _ = _ := by rw [hv, map_sum]; simp only [Y.parts.first]
  change Graph Y.base.operator (A φ) (A (L.compLp φ))
  rw [fourierAdjoint_kit_map Y U hF, hsplit, map_sum]
  simp only [Y.parts.first]
  have hmem (i : Fin (dimension R Y.dial.T)) : P (v i) ∈ S :=
    (S.orthogonalProjectionOnto (v i)).property
  simpa only [one_smul] using
    graph_finset_sum_smul (fun _ => (1 : ℂ))
      (fun i => hm _ (hmem i) (ket i))

private theorem exists_bare_row_extension {ι : Type} [Fintype ι]
    (row image : ι → K.E) (horth : ∀ i j, i ≠ j → ⟪row i, row j⟫_ℂ = 0)
    (hzero : ∀ i, row i = 0 → image i = 0) :
    ∃ L : Op K, ∀ i, L (row i) = image i := by
  let L : Op K := ∑ k,
    ((((‖row k‖ ^ 2 : ℝ) : ℂ)⁻¹) • innerSL ℂ (row k)).smulRight (image k)
  refine ⟨L, fun i => ?_⟩
  by_cases hi : row i = 0
  · rw [hi, hzero i hi, map_zero]
  simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · have hn : ((‖row i‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
    change ((((‖row i‖ ^ 2 : ℝ) : ℂ)⁻¹) * ⟪row i, row i⟫_ℂ) • image i = image i
    rw [show ⟪row i, row i⟫_ℂ = ((‖row i‖ ^ 2 : ℝ) : ℂ) by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl, inv_mul_cancel₀ hn, one_smul]
  · intro k _ hk
    change ((((‖row k‖ ^ 2 : ℝ) : ℂ)⁻¹) * ⟪row k, row i⟫_ℂ) • image k = 0
    rw [horth k i hk, mul_zero, zero_smul]
  · simp

private theorem translated_initialClockPacket (ξ : Dial R) (hR : 0 < R) (s : ℝ) :
    ∃ χ : (ClockL2 (.mk ℂ)).E,
      ‖χ‖ = 1 ∧ (χ : ℝ → ℂ) =ᵐ[volume] fun q => initialClockProfile ξ (q - s) := by
  let m : MeasurePreserving (fun q : ℝ => q + -s) volume volume :=
    measurePreserving_add_right volume (-s)
  let χ := Lp.compMeasurePreserving _ m (initialClockPacket ξ hR)
  refine ⟨χ, (Lp.norm_compMeasurePreserving _ m).trans (initialClockPacket_norm ξ hR), ?_⟩
  exact (Lp.coeFn_compMeasurePreserving _ m).trans
    (by simpa only [Function.comp_def, sub_eq_add_neg] using
      m.quasiMeasurePreserving.ae_eq_comp (initialClockPacket_ae ξ hR))

/-- On an active contact, graph and grid-price defects on each retained
row give the physical comparison defect of the same partial rotation.
The clock estimates are in whole-line Lebesgue L². -/
theorem bodyContactOrdinary_residual_of_rows (Y : Engine E) (hR : 1 ≤ R)
    {B a b' : ℝ} (hab : a ≤ b') (hB : ∀ q, ‖Y.schedule q‖ ≤ B)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hF : ∀ a w, (U (Y.parts.pair w a) : ℝ → E.kit.H.E) =ᵐ[volume]
      fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • w)
    (u : t.Port) (z : Draw t) (j : JointColumn H P) (q : LevelIndex d R s₀)
    (hq : j.level = some q) (hj : j.armed = true)
    (ha : q.1.val + t.freq u * j.number u 0 ≤ s₀) :
    let hr := zero_lt_one.trans_le hR
    let hv := bodyContactOrdinary_contDiff hr u z j
    let row := bodyContactRow u j q ha
    let e := columnGridPrice j
    let g := installedContactPulse (H := H) (P := P) hr u z
    let A := U.toContinuousLinearMap.adjoint
    let φ := postdriveClockVector Y.dial hr hv
    let D s := postdriveClockVectorDerivative Y.dial hr hv s (1, 0)
    let tick s := (-Complex.I) • postdriveClockVectorDerivative Y.dial hr hv s (0, 1)
    let K := clockMultiply Y.schedule Y.positive.2.1 hB
    ∀ (bareRow : _ → E.kit.H.E) (ε : _ → ℝ), (∀ k, 0 ≤ ε k) →
      (∀ k, HasDerivAt (fun s : ℝ => E.kit.free (c.length * s) (row k).vector)
        (-Complex.I • bareRow k) 0) →
      (∀ k r, r ∈ Icc (a - width R) (b' + width R) →
        ‖bareRow k + Y.schedule r (row k).vector -
          (e • (row k).vector + g.op r (row k).vector)‖ ≤ ε k) →
      ∃ bare : ℝ → (ClockL2 E.kit.H).E,
        (∀ s, Graph Y.base.operator (A (φ s)) (A (bare s))) ∧
        let defect s := bare s + K (φ s) - (Complex.I • D s - tick s)
        IntervalIntegrable defect volume a b' ∧
        (∀ s ∈ Icc a b', ‖defect s‖ ≤ ∑ k, ε k) ∧
        (∫ s in a..b', ‖defect s‖) ≤ (b' - a) * ∑ k, ε k := by
  dsimp only
  intro bareRow ε hε hbare hbudget
  let hr := zero_lt_one.trans_le hR
  let hv := bodyContactOrdinary_contDiff hr u z j
  let v k := (bodyContactRow u j q ha k).vector
  let e := columnGridPrice j
  let g := installedContactPulse (H := H) (P := P) hr u z
  let A := U.toContinuousLinearMap.adjoint
  let φ := postdriveClockVector Y.dial hr hv
  let D s := postdriveClockVectorDerivative Y.dial hr hv s (1, 0)
  let tick s := (-Complex.I) • postdriveClockVectorDerivative Y.dial hr hv s (0, 1)
  let K := clockMultiply Y.schedule Y.positive.2.1 hB
  obtain ⟨α, _, hα, hexp, _, horth⟩ := bodyContactOrdinary_finite_block hr u z j q hq hj ha
  have hzero k (h : v k = 0) : bareRow k = 0 := by
    have hb := hbare k
    change HasDerivAt (fun s : ℝ => E.kit.free (c.length * s) (v k))
      (-Complex.I • bareRow k) 0 at hb
    simp only [h, map_zero] at hb
    have hz := hb.unique (hasDerivAt_const (0 : ℝ) (0 : E.kit.H.E))
    exact (smul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  obtain ⟨L, hL⟩ := exists_bare_row_extension v bareRow horth hzero
  let bare s := L.compLp (φ s)
  let defect s := bare s + K (φ s) - (Complex.I • D s - tick s)
  refine ⟨bare, fun s => contactGraph_of_finite_rows Y U hF v L ?_ (φ s) ?_, ?_⟩
  · intro k a
    rw [hL]
    exact bare_pair_of_kit_derivative Y (hbare k) a
  · filter_upwards [postdriveClockVector_ae Y.dial hr hv s] with r hr'
    rw [hr']
    change initialClockProfile Y.dial (r - s) • bodyContactOrdinary hr u z j (s, r - s) ∈ _
    rw [hexp]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))))
  let action (r : ℝ) : Op E.kit.H := L + Y.schedule r - (e • 1 + g.op r)
  have hg : Continuous g.op := by
    let h := contactMiddle_lt_date t hr u
    exact (positivePulse_op_smooth (installedContactUnitary (H := H) (P := P) hr u z)
      h (contactEnvelope h) (contactEnvelope_smoothDensity h) 0).continuous
  have hshape : HasCompactSupport g.shape :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (g.envelope.2.2.2.trans Ioo_subset_Icc_self)
  obtain ⟨Bg, hBg⟩ := hshape.exists_bound_of_continuous (g.envelope.1 0).continuous
  have hgB (r : ℝ) : ‖g.op r‖ ≤ Bg * (2 * Real.pi) := by
    let h := contactMiddle_lt_date t hr u
    have hgr : g.shape r ≤ Bg := (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hBg r)
    exact (positivePulse_op_norm_le (installedContactUnitary (H := H) (P := P) hr u z)
      h (contactEnvelope h) (contactEnvelope_smoothDensity h) r).trans
      (mul_le_mul_of_nonneg_right hgr (by positivity))
  have hact : Continuous action :=
    (continuous_const.add Y.positive.2.1).sub (continuous_const.add hg)
  have hactB r : ‖action r‖ ≤ (‖L‖ + B) + (‖e • (1 : Op E.kit.H)‖ + Bg * (2 * Real.pi)) :=
    (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add_right (hB r) _))
      ((norm_add_le _ _).trans (add_le_add_right (hgB r) _)))
  let Q := clockMultiply action hact hactB
  have hdef s : defect s = Q (φ s) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (bare s + K (φ s)) (Complex.I • D s - tick s),
      Lp.coeFn_add (bare s) (K (φ s)), L.coeFn_compLp' (φ s),
      clockMultiply_ae Y.schedule Y.positive.2.1 hB (φ s),
      bodyContactClock_grid_emit_ae Y.dial hr u z j s,
      clockMultiply_ae action hact hactB (φ s), postdriveClockVector_ae Y.dial hr hv s]
      with r hsub hadd hbare' hcontrol hgrid hQ hφ
    change defect s r = Q (φ s) r
    rw [show defect s r = _ from hsub, Pi.sub_apply, hadd, Pi.add_apply,
      show bare s r = _ from hbare', hcontrol, hgrid, hQ, hφ]
    let η := initialClockProfile Y.dial (r - s)
    let w := bodyContactOrdinary hr u z j (s, r - s)
    change L (η • w) + Y.schedule r (η • w) - η • (e • w + g.op r w) = action r (η • w)
    simp only [action, sub_apply, add_apply, smul_apply, one_apply_eq_self,
      map_smul, ← smul_add, ← smul_sub]
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun s =>
    (postdriveClockVector_hasDerivAt Y.dial hr hv s).continuousAt
  have hi : IntervalIntegrable defect volume a b' := by
    rw [show defect = fun s => Q (φ s) from funext hdef]
    exact (Q.continuous.comp hcont).intervalIntegrable _ _
  have hbound s (hs : s ∈ Icc a b') : ‖defect s‖ ≤ ∑ k, ε k := by
    obtain ⟨χ, hχnorm, hχ⟩ := translated_initialClockPacket Y.dial hr s
    rw [← mul_one (∑ k, ε k), ← hχnorm, hdef]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [clockMultiply_ae action hact hactB (φ s), hχ,
      postdriveClockVector_ae Y.dial hr hv s] with r hQ hχ' hφ
    rw [hQ, hχ', hφ]
    change ‖action r (initialClockProfile Y.dial (r - s) •
      bodyContactOrdinary hr u z j (s, r - s))‖ ≤ _
    by_cases hq' : r ∈ Icc (a - width R) (b' + width R)
    · have hb k : ‖action r (v k)‖ ≤ ε k := by
        simpa only [action, sub_apply, add_apply, smul_apply, one_apply_eq_self, hL]
          using hbudget k r hq'
      rw [map_smul, norm_smul, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [hexp, map_sum]
      simp only [map_smul]
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun k _ => by
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_left (hb k) (norm_nonneg _)).trans
            ((mul_le_mul_of_nonneg_right (hα k _) (hε k)).trans_eq (one_mul _)))
    · have hsup : r - s ∉ Ioo (-width R) (width R) := by
        intro hm
        exact hq' ⟨by linarith [hs.1, hm.1], by linarith [hs.2, hm.2]⟩
      rw [show initialClockProfile Y.dial (r - s) = 0 from
        Function.notMem_support.mp (fun hmem => hsup
          (initialClockProfile_support Y.dial hr (subset_tsupport _ hmem))),
        zero_smul, map_zero, norm_zero, norm_zero, mul_zero]
  refine ⟨hi, hbound, ?_⟩
  exact (intervalIntegral.integral_mono_on hab hi.norm (intervalIntegrable_const) hbound).trans_eq
    (intervalIntegral.integral_const _)

end QG.Scalar.Records
