import QG.Witness.Processing
import QG.Scalar.Integration.Operations.PromisedStock
import QG.Scalar.BlackHoles.Records.Memory.ChannelEntries
import QG.Scalar.BlackHoles.Records.Memory.Inverse

/-! Complete error after compression on the incident field alone. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Integration QG.Scalar.Records

variable {H K : Hilbert} {n : ℕ} {R : Type} [Countable R]

/-- The field-column tail in the estimate is exactly the normal reading
of the complementary projection. -/
theorem faceInputTail_eq (V : Iso (Dits n) H) (ρ : State H) :
    promisedStockEnergy ρ (1 - projector V) = (ρ.read (1 - projector V)).re := by
  have h := (projector_star V).one_sub
  rw [promisedStockEnergy_eq_read, h.isSelfAdjoint.adjoint_eq]
  change (ρ.read ((1 - projector V) * (1 - projector V))).re = _
  rw [h.isIdempotentElem.eq]

set_option maxHeartbeats 800000 in
private theorem projected_reading_error (V : Iso (Dits n) H)
    {ρ : Density (Idle H R)} {τ : State H} (hm : HasMarginal ρ τ)
    {T : Op (joint H R)} (hT : ‖T‖ ≤ 1) :
    ‖ρ.read T - output (projector V) ρ T‖ ≤
      2 * Real.sqrt (promisedStockEnergy τ (1 - projector V)) := by
  let P := amplify R (projector V)
  let Q := amplify R (1 - projector V)
  have hP : ‖P‖ ≤ 1 := (amplifyBound R _).trans ((projector_star V).norm_le _)
  have hd (v : Idle H R) : v - P v = Q v :=
    lp.ext (funext fun _ => rfl)
  have hQ : HasSum (fun j => ‖Q (ρ.vec j)‖ ^ 2)
      (promisedStockEnergy τ (1 - projector V)) :=
    amplifiedStockEnergy_hasSum hm (1 - projector V)
  have hProd := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    (f := fun j => ‖ρ.vec j‖) (g := fun j => ‖Q (ρ.vec j)‖)
    Real.HolderConjugate.two_two (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (by simpa only [Real.rpow_two] using ρ.trace_one.summable)
    (by simpa only [Real.rpow_two] using hQ.summable)
  have hcs : (∑' j, ‖ρ.vec j‖ * ‖Q (ρ.vec j)‖) ≤
      Real.sqrt (promisedStockEnergy τ (1 - projector V)) := by
    simpa only [Real.rpow_two, ρ.trace_one.tsum_eq, hQ.tsum_eq, ← Real.sqrt_eq_rpow,
      Real.sqrt_one, one_mul] using hProd.2
  have hTerm (v : Idle H R) :
      ‖⟪v, T v⟫_ℂ - ⟪P v, T (P v)⟫_ℂ‖ ≤ 2 * (‖v‖ * ‖Q v‖) := by
    have hPv : ‖P v‖ ≤ ‖v‖ := (P.le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg v) hP)
    calc
      _ ≤ (‖v‖ + ‖P v‖) * ‖Q v‖ := hd v ▸ diagonalGap hT v (P v)
      _ ≤ _ := by
        rw [← mul_assoc, two_mul]
        exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hPv) (norm_nonneg _)
  have hRead := (readSum ρ T).sub
    (readSum ρ (P.adjoint.comp (T.comp P)))
  have hNorm := hRead.norm_le_of_bounded (hProd.1.hasSum.mul_left 2) fun j => by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      using hTerm (ρ.vec j)
  change ‖ρ.read T - ρ.read (P.adjoint.comp (T.comp P))‖ ≤ _
  exact hNorm.trans (mul_le_mul_of_nonneg_left hcs zero_le_two)

private theorem compressed_diagonal {A B : Channel H K} (V : Iso (Dits n) H)
    {d : ℝ} (h : completeError (process A V) (process B V) Set.univ ≤ d)
    {T : Op (joint K R)} (hT : ‖T‖ ≤ 1) (v : Idle H R) :
    let y := amplify R V.toContinuousLinearMap.adjoint v
    let z := amplify R (projector V) v
    ‖⟪z, (extendChannel R A).pull T z⟫_ℂ -
      ⟪z, (extendChannel R B).pull T z⟫_ℂ‖ ≤ d * ‖y‖ ^ 2 := by
  dsimp only
  let y := amplify R V.toContinuousLinearMap.adjoint v
  let z := amplify R (projector V) v
  change ‖⟪z, (extendChannel R A).pull T z⟫_ℂ -
    ⟪z, (extendChannel R B).pull T z⟫_ℂ‖ ≤ d * ‖y‖ ^ 2
  have hz : z = amplify R V.toContinuousLinearMap y := lp.ext (funext fun _ => rfl)
  by_cases hy : y = 0
  · simp [hz, hy]
  let u := ((‖y‖ : ℂ)⁻¹) • y
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  let ρ := Density.pure u hu
  let σ := includeDensity V ρ
  obtain ⟨m, hm⟩ := marginalExists ρ
  obtain ⟨α, hα, hreadα⟩ := extendedState A σ
  obtain ⟨β, hβ, hreadβ⟩ := extendedState B σ
  have ha : Applies (process A V) ρ α := fun i j T' =>
    (hα i j T').trans (includeBlocks V ρ i j (A.pull T'))
  have hb : Applies (process B V) ρ β := fun i j T' =>
    (hβ i j T').trans (includeBlocks V ρ i j (B.pull T'))
  have htest : ‖α.read T - β.read T‖ ≤ d :=
    (le_csSup (unitBound α β) ⟨T, Set.mem_univ _, hT, rfl⟩).trans
      ((le_completeError (Set.mem_univ m) hm ha hb).trans h)
  rw [hreadα, hreadβ] at htest
  have hσ (D : Op (joint H R)) :
      σ.read D = ⟪amplify R V.toContinuousLinearMap u, D (amplify R V.toContinuousLinearMap u)⟫_ℂ := by
    unfold Density.read
    change (∑' j, ⟪amplify R V.toContinuousLinearMap (if j = 0 then u else 0),
      D (amplify R V.toContinuousLinearMap (if j = 0 then u else 0))⟫_ℂ) = _
    rw [tsum_congr (fun j => show
      ⟪amplify R V.toContinuousLinearMap (if j = 0 then u else 0),
        D (amplify R V.toContinuousLinearMap (if j = 0 then u else 0))⟫_ℂ =
      (if j = 0 then ⟪amplify R V.toContinuousLinearMap u,
        D (amplify R V.toContinuousLinearMap u)⟫_ℂ else 0) from by split_ifs <;> simp)]
    exact tsum_ite_eq _ _
  rw [hσ, hσ] at htest
  have hz' : z = (‖y‖ : ℂ) • amplify R V.toContinuousLinearMap u := by
    rw [hz, ← map_smul]
    congr 1
    rw [show u = ((‖y‖ : ℂ)⁻¹) • y from rfl, smul_smul, mul_inv_cancel₀, one_smul]
    exact_mod_cast hp.ne'
  rw [hz']
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← mul_sub, norm_mul, ← pow_two, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hp.le]
  exact (mul_le_mul_of_nonneg_left htest (sq_nonneg ‖y‖)).trans_eq (mul_comm _ _)

/-- Each matrix coefficient of the read on the retained field controls the
complete error on that field. The complement is charged once per branch on
the original input marginal, regardless of the reference. -/
theorem completeError_le_face_compression [Nonempty (Fin n)]
    (A B : Channel H K) (P : Set (State H)) (V : Iso (Dits n) H) {e τ : ℝ}
    (he : 0 ≤ e)
    (hTail : ∀ σ ∈ P, promisedStockEnergy σ (1 - projector V) ≤ τ)
    (hEntries : ∀ (i j : Fin n) (T : Op K), ‖T‖ ≤ 1 →
      ‖⟪V (ket i), (A.pull T - B.pull T) (V (ket j))⟫_ℂ‖ ≤ e) :
    completeError A B P ≤ (n : ℝ)^2 * e + 4 * Real.sqrt τ := by
  have hfin : completeError (process A V) (process B V) Set.univ ≤ (n : ℝ)^2 * e := by
    have hentry (i j : Fin n) (T : Op K) (hT : ‖T‖ ≤ 1) :
        ‖⟪ket i, ((process A V).pull T - (process B V).pull T) (ket j)⟫_ℂ‖ ≤ e := by
      simp only [sub_apply, inner_sub_right]
      change ‖⟪ket i, sandwich V.toContinuousLinearMap (A.pull T) (ket j)⟫_ℂ -
        ⟪ket i, sandwich V.toContinuousLinearMap (B.pull T) (ket j)⟫_ℂ‖ ≤ e
      rw [sandwichEntry, sandwichEntry]
      simpa only [sub_apply, inner_sub_right, LinearIsometry.coe_toContinuousLinearMap] using hEntries i j T hT
    simpa only [Fintype.card_fin] using completeError_le_entries (process A V) (process B V) hentry
  have hd : 0 ≤ (n : ℝ)^2 * e := mul_nonneg (sq_nonneg _) he
  apply Real.sSup_le _ (by positivity)
  rintro _ ⟨R, hR, ρ, σ, hσ, hm, a, b, ha, hb, rfl⟩
  let : Countable R := hR
  apply csSup_le (Set.nonempty_of_mem (zeroReading a b))
  rintro _ ⟨T, _, hT, rfl⟩
  let X := (extendChannel R A).pull T
  let Y := (extendChannel R B).pull T
  rw [(appliesIffRead A ρ a).mp ha T, (appliesIffRead B ρ b).mp hb T]
  change ‖ρ.read X - ρ.read Y‖ ≤ _
  have hX := projected_reading_error V hm ((pullNorm (extendChannel R A).toOperation T).trans hT)
  have hY := projected_reading_error V hm ((pullNorm (extendChannel R B).toOperation T).trans hT)
  have hmid : ‖output (projector V) ρ X - output (projector V) ρ Y‖ ≤ (n : ℝ)^2 * e := by
    let P := amplify R (projector V)
    change ‖ρ.read (P.adjoint.comp (X.comp P)) - ρ.read (P.adjoint.comp (Y.comp P))‖ ≤ _
    have hs := ρ.trace_one.mul_left ((n : ℝ)^2 * e)
    rw [mul_one] at hs
    refine ((readSum ρ (P.adjoint.comp (X.comp P))).sub
      (readSum ρ (P.adjoint.comp (Y.comp P)))).norm_le_of_bounded hs fun j => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    refine (compressed_diagonal V hfin hT (ρ.vec j)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hd
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    apply ((amplify R V.toContinuousLinearMap.adjoint).le_opNorm _).trans
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (amplifyBound R _).trans (by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact V.norm_toContinuousLinearMap_le)
  calc
    _ ≤ ‖ρ.read X - output (projector V) ρ X‖ +
        (‖output (projector V) ρ X - output (projector V) ρ Y‖ +
          ‖output (projector V) ρ Y - ρ.read Y‖) :=
      (norm_sub_le_norm_sub_add_norm_sub (ρ.read X) (output (projector V) ρ X) (ρ.read Y)).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
    _ ≤ (n : ℝ)^2 * e + 4 * Real.sqrt τ := by
      rw [norm_sub_rev (output (projector V) ρ Y)]
      have ht := Real.sqrt_le_sqrt (hTail σ hσ)
      linarith [hX, hY, hmid, ht]

end QG.Scalar.Laboratory
