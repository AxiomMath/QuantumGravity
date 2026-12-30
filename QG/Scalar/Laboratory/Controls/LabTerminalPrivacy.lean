import QG.Canonical.NativeLab
import QG.Scalar.Laboratory.Controls.LabIdealFlagChannel
import QG.Scalar.Laboratory.Controls.LabTerminalColumnComparison

/-! Local blank reductions and their precontact complete-error consumer. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Recognition Witness QG.Scalar.Records
open private isoFromKet isoFromKet_ket from QG.Scalar.Laboratory.Controls.LabIdealFlagChannel

variable {H K E : Hilbert} {I : Type} [Fintype I]

/-- A local supply has exactly the original stock reading on its commuting
observables. The entire input pullback is scalar, including off-diagonal entries. -/
theorem labSupply_commutant_blank (U : Supply I H K) (J : Split H E K) {M : Algebra H}
    (h : U.localAt J M) {B : Op H} (hB : B ∈ commutant M) :
    U.output.pull (J.left.pull B) = U.stock.read B • 1 := by
  apply op_ext_ket
  intro i j
  rw [U.independent, smul_apply, one_apply_eq_self, inner_smul_right, ket_inner]
  have he : (U.enter i).toContinuousLinearMap.adjoint.comp
      ((J.left.pull B).comp (U.enter j).toContinuousLinearMap) = if i = j then B else 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [comp_apply, comp_apply, adjoint_inner_right]
    change ⟪U.enter i u, J.left.pull B (U.enter j v)⟫_ℂ = _
    rw [← h B hB j v]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, (U.enter i).inner_map_map]
    · rw [ite_eq_right hij, zero_apply, inner_zero_right]
      exact U.distinct i j hij u (B v)
  rw [he]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij, mul_one]
  · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]
    exact map_zero (readFunctional (H := H) U.stock)

private theorem localUnitBlock_apply {R : Type} (i k j : R) (T : Op H) (v : Idle H R) :
    unitBlock k j T v i = if i = k then T (v j) else 0 := by
  rw [unitBlock, comp_apply, comp_apply, idleAxisAdjoint, idleAxis,
    lp.singleContinuousLinearMap_apply, lp.single_apply]
  by_cases h : i = k <;> simp [h]

private theorem localTestOp_norm {n : ℕ} (A : Fin n → Fin n → Op H) (h : matrixBound A) :
    ‖∑ i, ∑ j, unitBlock i j (A i j)‖ ≤ 1 := by
  let B : Op (joint H (Fin n)) := ∑ i, ∑ j, unitBlock i j (A i j)
  change ‖B‖ ≤ 1
  apply opNorm_le_bound _ zero_le_one
  intro v
  have hrow (i : Fin n) : B v i = ∑ j, A i j (v j) := by
    calc
      B v i = (idleAxis H i).adjoint (B v) := (idleAxisAdjoint i _).symm
      _ = ∑ k, ∑ j, (idleAxis H i).adjoint (unitBlock k j (A k j) v) := by
        simp only [B, sum_apply, map_sum]
      _ = ∑ k, ∑ j, if i = k then A k j (v j) else 0 := by
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
          rw [idleAxisAdjoint, localUnitBlock_apply]
          by_cases hik : i = k <;> simp [hik]
      _ = ∑ j, A i j (v j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          exact ite_eq_right hki.symm
        · simp
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← (idleSquare (B v)).tsum_eq, ← (idleSquare v).tsum_eq, tsum_fintype, tsum_fintype]
  simpa only [hrow] using h (fun i => v i)

private theorem localTestOp_read {n : ℕ} (σ : Density (Idle H (Fin n)))
    (A : Fin n → Fin n → Op H) :
    σ.read (∑ i, ∑ j, unitBlock i j (A i j)) = ∑ i, ∑ j, block σ i j (A i j) := by
  change readFunctional (H := joint H (Fin n)) σ (∑ i, ∑ j, unitBlock i j (A i j)) = _
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => readBlock σ i j (A i j)

private theorem localTestBlock_sub {n : ℕ} (ρ : Density (Idle H (Fin n)))
    (i j : Fin n) (S T : Op H) : block ρ i j (S - T) = block ρ i j S - block ρ i j T := by
  simp only [← readBlock]
  change readFunctional (H := joint H (Fin n)) ρ (unitBlock i j (S - T)) =
    readFunctional (H := joint H (Fin n)) ρ (unitBlock i j S) -
      readFunctional (H := joint H (Fin n)) ρ (unitBlock i j T)
  rw [unitBlock, sub_comp, comp_sub, map_sub]
  rfl

/-- A complete-error bound to a channel with the exact blank reduction on
the measured algebra implies its restricted privacy bound with the same error. -/
theorem labRestrictedPrivacy_of_error_to_blank {Φ Ψ : Pull H K} {M : Algebra K}
    {δ : ℝ} {S : Set (State H)} (h : ErrorLE Φ Ψ δ S) (blank : State K)
    (hBlank : ∀ B ∈ M, Ψ B = blank.read B • 1) : RestrictedPrivacy Φ M δ S := by
  obtain ⟨C, D, hp, hδ⟩ := h
  refine ⟨⟨C, fun B => (hp B).1⟩, blank, ?_⟩
  intro n ρ τ hτ hm A hA hn
  obtain ⟨σ, hσ, _⟩ := extendedState C ρ
  obtain ⟨ν, hν, _⟩ := extendedState D ρ
  let B : Op (joint K (Fin n)) := ∑ i, ∑ j, unitBlock i j (A i j)
  have hΦ (i j : Fin n) : block ρ i j (Φ (A i j)) = block σ i j (A i j) := by
    rw [(hp _).1, hσ i j]
  have hΨ (i j : Fin n) : block ρ i j (blank.read (A i j) • 1) = block ν i j (A i j) := by
    rw [← hBlank _ (hA i j), (hp _).2, hν i j]
  simp only [localTestBlock_sub, hΦ, hΨ, Finset.sum_sub_distrib, ← localTestOp_read]
  exact (le_csSup (unitBound σ ν)
    ⟨B, Set.mem_univ _, localTestOp_norm A hn, rfl⟩).trans
    ((le_completeError hτ hm hσ hν).trans hδ)

/-- Apply the native read after tracing out only the stock-column index. -/
def labPrivacyStockRead (P : Channel K H) : Channel (joint K ℕ) H :=
  postChannel (firstChannel (LinearIsometryEquiv.refl ℂ (joint K ℕ).E)) P

omit [Fintype I] in
private theorem holdingCut_entry (blank : State K) (F : I → Op K) (Q : Op K)
    (hF : ∀ i j, (F i).adjoint * F j = if i = j then Q else 0)
    (hQ : ∀ b, Q.adjoint (blank.vec b) = blank.vec b)
    (B : Op K) (i j : I) (hB : Commute B (F j)) (b : ℕ) :
    ⟪F i (blank.vec b), B (F j (blank.vec b))⟫_ℂ =
      if i = j then ⟪blank.vec b, B (blank.vec b)⟫_ℂ else 0 := by
  have hSwap : B (F j (blank.vec b)) = F j (B (blank.vec b)) :=
    DFunLike.congr_fun hB.eq (blank.vec b)
  rw [hSwap, ← adjoint_inner_right, ← mul_apply_eq_comp, hF]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij, ← adjoint_inner_left, hQ]
  · rw [ite_eq_right hij, ite_eq_right hij, zero_apply, inner_zero_right]

/-- At a holding cut, the supplied local matrix units applied to the
original blank produce an isometric input with the exact blank reduction
on every measured observable. This includes the original mixed stock. -/
theorem labHoldingCut_blank (P : Channel K H) (M : Algebra H) (blank : State K)
    (F : I → Op K) (Q : Op K)
    (hF : ∀ i j, (F i).adjoint * F j = if i = j then Q else 0)
    (hQ : ∀ b, Q.adjoint (blank.vec b) = blank.vec b)
    (hM : ∀ B ∈ M, ∀ i, Commute (P.pull B) (F i)) :
    ∃ V : Iso (Register I) (joint K ℕ), ∃ σ : State H,
      (∀ i b, V (ket i) b = F i (blank.vec b)) ∧ Reduced P.pull blank σ ∧
      ∀ B ∈ M, (process (labPrivacyStockRead P) V).pull B = σ.read B • 1 := by
  let z : Idle K ℕ := ⟨blank.vec, memℓp_gen (by simpa using blank.trace_one.summable)⟩
  let v (i : I) : (joint K ℕ).E := amplify ℕ (F i) z
  have hGram (B : Op K) (i j : I) (hB : Commute B (F j)) :
      ⟪v i, amplify ℕ B (v j)⟫_ℂ = if i = j then blank.read B else 0 := by
    rw [← (lp.hasSum_inner (𝕜 := ℂ) (v i) (amplify ℕ B (v j))).tsum_eq]
    change (∑' b, ⟪F i (blank.vec b), B (F j (blank.vec b))⟫_ℂ) = _
    simp_rw [holdingCut_entry blank F Q hF hQ B i j hB]
    by_cases hij : i = j
    · simpa only [ite_eq_left hij] using (readSum blank B).tsum_eq
    · simp [hij]
  have hv : Orthonormal ℂ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have he : amplify ℕ (1 : Op K) (v j) = v j := lp.ext (funext fun b => one_apply_eq_self _)
    simpa only [he, readOne] using hGram 1 i j (Commute.one_left _)
  let V := isoFromKet v hv
  obtain ⟨σ, hσ⟩ := channelState P blank
  refine ⟨V, σ, fun i b => ?_, fun B => (hσ B).symm, fun B hB => ?_⟩
  · rw [isoFromKet_ket]
    rfl
  · apply op_ext_ket
    intro i j
    change ⟪ket i, sandwich V.toContinuousLinearMap ((labPrivacyStockRead P).pull B) (ket j)⟫_ℂ = _
    rw [sandwichEntry]
    have hPull : (labPrivacyStockRead P).pull B = amplify ℕ (P.pull B) := by
      apply ContinuousLinearMap.ext
      intro u
      exact firstChannelApply (LinearIsometryEquiv.refl ℂ (joint K ℕ).E) (P.pull B) u
    rw [hPull]
    change ⟪isoFromKet v hv (ket i), amplify ℕ (P.pull B) (isoFromKet v hv (ket j))⟫_ℂ = _
    rw [isoFromKet_ket, isoFromKet_ket, hGram _ _ _ (hM B hB j), hσ B, smul_apply,
      one_apply_eq_self, inner_smul_right, ket_inner]
    by_cases hij : i = j <;> simp [hij]

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {T : OscFrame w ι}

/-- Exact blank reduction if the back-propagated terminal algebra commutes
with the actual opening algebra. The reduction is the signed wait of the
original opening stock. -/
theorem labLocalOutput_blank_of_commutant (o : Opening T) (dt : ℝ) (M N : Algebra x.H)
    (hOpen : o.supply.localAt o.split N)
    (hWait : ∀ B ∈ M, waitMap x (dt * c.length) B ∈ commutant N) :
    ∃ blank : State x.H, Reduced (waitMap x (dt * c.length)) o.supply.stock blank ∧
      ∀ B ∈ M, o.localOutput dt B = blank.read B • 1 := by
  obtain ⟨blank, hBlank⟩ := channelState (rotation (x.wait (dt * c.length))) o.supply.stock
  have hσ (B : Op x.H) : o.supply.stock.read (waitMap x (dt * c.length) B) = blank.read B := by
    change o.supply.stock.read (pullOp (x.wait (dt * c.length)) B) = blank.read B
    rw [← rotationPull]
    exact hBlank B
  refine ⟨blank, fun B => (hσ B).symm, fun B hB => ?_⟩
  change o.supply.output.pull (o.split.left.pull (waitMap x (dt * c.length) B)) = _
  rw [labSupply_commutant_blank o.supply o.split hOpen (hWait B hB), hσ]

/-- The precontact reader tests the frozen supported-label ball. The
comparison uses the original reached columns, the original blank columns,
and exact holding-cut matrix units in the commutant of the read algebra. -/
theorem labOpening_precontactPrivacy_of_holdingCut (o : Opening T) (s : Program)
    (S : ℝ) (n : ℕ) (dt δ : ℝ) (P : Channel K x.H)
    (V : Iso (Register Lab.Letter) (joint K ℕ))
    (hActual : ∀ B, o.localOutput dt B = (process (labPrivacyStockRead P) V).pull B)
    (blank : State K) (F : Lab.Letter → Op K) (Q : Op K)
    (hF : ∀ i j, (F i).adjoint * F j = if i = j then Q else 0)
    (hQ : ∀ b, Q.adjoint (blank.vec b) = blank.vec b)
    (hM : ∀ B ∈ supportedLabels x (Metric.ball (c.length • readPoint s S)
      (cell S n * c.length)), ∀ i, Commute (P.pull B) (F i))
    (hδ : 2 * Real.sqrt (∑ i : Lab.Letter, ∑' b, ‖V (ket i) b - F i (blank.vec b)‖ ^ 2) ≤ δ) :
    RestrictedPrivacy (o.localOutput dt)
      (supportedLabels x (Metric.ball (c.length • readPoint s S) (cell S n * c.length))) δ allowed := by
  obtain ⟨Y, σ, hY, _, hσ⟩ := labHoldingCut_blank P _ blank F Q
    (fun i j => by by_cases hij : i = j <;> simpa [hij] using hF i j) hQ hM
  refine labRestrictedPrivacy_of_error_to_blank ⟨_, _, fun B => ⟨hActual B, rfl⟩, ?_⟩ σ hσ
  apply (labProcessedDistance_of_columnSquares (labPrivacyStockRead P) V Y allowed).trans
  simpa only [hY] using hδ

end QG.Scalar.Laboratory
