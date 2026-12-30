import QG.Scalar.BlackHoles.Records.Memory.Processing
import QG.Scalar.BlackHoles.Records.Memory.Units
import QG.Recognition.Instruments

/-! Pauli averaging gives the unhalved complete-error bound for qubit depolarization. -/

noncomputable section
open Filter
open scoped Classical InnerProductSpace ENNReal Topology
namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition QG.Witness

private def mixedQubitColumn (i : Fin 2) : Qubit.E :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • ket i

private theorem mixedQubitColumn_mass :
    (∑ i : Fin 2, ‖mixedQubitColumn i‖ ^ 2) = 1 := by
  simp only [mixedQubitColumn, norm_smul, ket, OrthonormalBasis.norm_eq_one, mul_one]
  norm_num [Fin.sum_univ_two]

private theorem mixedQubit_exists :
    ∃ σ : State Qubit, ∀ T : Op Qubit,
      σ.read T = ∑ i : Fin 2, ⟪mixedQubitColumn i, T (mixedQubitColumn i)⟫_ℂ := by
  obtain ⟨w, hw, ht⟩ := countSquares (K := Qubit) (v := mixedQubitColumn) (by exact Summable.of_finite)
  rw [tsum_fintype, mixedQubitColumn_mass] at hw
  exact ⟨⟨w, hw⟩, fun T => (ht T).tsum_eq.trans (tsum_fintype _)⟩

/-- The equal mixture of the two qubit basis states. -/
def qubitMixed : State Qubit := mixedQubit_exists.choose

theorem qubitMixed_maximallyMixed : maximallyMixed qubitMixed := by
  intro i j
  rw [qubitMixed, mixedQubit_exists.choose_spec (mu i j)]
  have h (k : Fin 2) :
      ⟪mixedQubitColumn k, mu i j (mixedQubitColumn k)⟫_ℂ =
        (2 : ℂ)⁻¹ * (if k = i ∧ k = j then 1 else 0) := by
    rw [mixedQubitColumn, map_smul, inner_smul_left, inner_smul_right, map_inv₀,
      Complex.conj_ofReal, ← mul_assoc, ← mul_inv_rev, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ)), ketEntry]
    norm_num
  simp only [h, Fintype.card_fin, Nat.cast_ofNat]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]

private def qubitFlip : Unitary Qubit Qubit :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)

private def qubitPhase : Unitary Qubit Qubit :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 2 =>
    if i = 0 then LinearIsometryEquiv.refl ℂ ℂ else LinearIsometryEquiv.neg ℂ)

private theorem qubitFlip_ket (i : Fin 2) :
    qubitFlip (ket i) = ket (Equiv.swap (0 : Fin 2) 1 i) := by
  simp only [qubitFlip, ket, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
    LinearIsometryEquiv.piLpCongrLeft_single]

private theorem qubitPhase_ket (i : Fin 2) :
    qubitPhase (ket i) = (if i = 0 then (1 : ℂ) else -1) • ket i := by
  unfold qubitPhase
  simp only [ket, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
    LinearIsometryEquiv.piLpCongrRight_single]
  split
  · simp
  · rw [neg_smul, one_smul]
    change PiLp.single (β := fun _ : Fin 2 => ℂ) 2 i (-1) = -PiLp.single 2 i 1
    rw [PiLp.single_neg]

private def pauliChannel (i : Fin 3) : Channel Qubit Qubit :=
  inclusionChannel ((![qubitFlip, qubitPhase, qubitPhase.trans qubitFlip] :
    Fin 3 → Unitary Qubit Qubit) i).toLinearIsometry

private theorem conjugation_inner (U : Unitary Qubit Qubit) (T : Op Qubit) (x y : Qubit.E) :
    ⟪x, (inclusionChannel U.toLinearIsometry).pull T y⟫_ℂ = ⟪U x, T (U y)⟫_ℂ := by
  simp only [inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
  exact sandwichEntry (H := Qubit) (K := Qubit) _ _ _ _

/-- Identity channel on the qubit, with all idle systems retained. -/
def qubitIdentityChannel : Channel Qubit Qubit :=
  inclusionChannel (LinearIsometryEquiv.refl ℂ Qubit.E).toLinearIsometry

@[simp] theorem qubitIdentityChannel_pull (T : Op Qubit) : qubitIdentityChannel.pull T = T := by
  apply op_ext_ket
  intro i j
  exact conjugation_inner (LinearIsometryEquiv.refl ℂ Qubit.E) T _ _

private def twirlPull : Op Qubit →L[ℂ] Op Qubit :=
  ContinuousLinearMap.id ℂ _ + ∑ i : Fin 3, (pauliChannel i).pull

private theorem twirl_mu {τ : State Qubit} (hτ : maximallyMixed τ) (i j : Fin 2) :
    twirlPull (mu i j) = (4 : ℂ) • (prepare Qubit τ).pull (mu i j) := by
  apply op_ext_ket
  intro u v
  change ⟪ket u, (mu i j + ∑ k : Fin 3, (pauliChannel k).pull (mu i j)) (ket v)⟫_ℂ = _
  rw [Fin.sum_univ_three]
  simp only [add_apply, inner_add_right, pauliChannel, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [conjugation_inner qubitFlip, conjugation_inner qubitPhase,
    conjugation_inner (qubitPhase.trans qubitFlip)]
  simp only [LinearIsometryEquiv.trans_apply]
  erw [qubitPhase_ket u, qubitPhase_ket v]
  simp only [map_smul]
  erw [qubitFlip_ket u, qubitFlip_ket v]
  have hprep : (prepare Qubit τ).pull (mu i j) = τ.read (mu i j) • (1 : Op Qubit) := rfl
  rw [hprep, hτ i j]
  simp only [smul_apply, inner_smul_left, inner_smul_right, one_apply_eq_self]
  erw [ket_inner u v, ketEntry i j u v,
    ketEntry i j (Equiv.swap (0 : Fin 2) 1 u) (Equiv.swap (0 : Fin 2) 1 v)]
  fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
    norm_num [Equiv.swap_apply_def]

private theorem pauli_twirl {τ : State Qubit} (hτ : maximallyMixed τ) (T : Op Qubit) :
    T + ∑ i : Fin 3, (pauliChannel i).pull T = (4 : ℂ) • (τ.read T • (1 : Op Qubit)) := by
  change twirlPull T = ((4 : ℂ) • (prepare Qubit τ).pull) T
  calc
    _ = twirlPull (∑ i, ∑ j, ⟪ket i, T (ket j)⟫_ℂ • mu i j) :=
      congrArg twirlPull (expand_mu T)
    _ = ((4 : ℂ) • (prepare Qubit τ).pull) (∑ i, ∑ j, ⟪ket i, T (ket j)⟫_ℂ • mu i j) := by
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg (⟪ket i, T (ket j)⟫_ℂ • ·) (twirl_mu hτ i j)
    _ = _ := congrArg ((4 : ℂ) • (prepare Qubit τ).pull) (expand_mu T).symm

private theorem read_pauli_mix {R : Type} [Countable R] (σ σ₀ : Density (Idle Qubit R))
    (υ : Fin 3 → Density (Idle Qubit R)) (a b : ℂ)
    (h : ∀ i j T, block σ i j T = a * block σ₀ i j T + b * ∑ k, block (υ k) i j T)
    (T : Op (joint Qubit R)) :
    σ.read T = a * σ₀.read T + b * ∑ k, (υ k).read T := by
  let f (w : Density (Idle Qubit R)) (s : Finset R) :=
    ∑ i ∈ s, ∑ j ∈ s, block w i j ((idleAxis Qubit i).adjoint.comp (T.comp (idleAxis Qubit j)))
  have hu := tendsto_finsetSum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => readSections (υ k) T
  apply tendsto_nhds_unique (readSections σ T)
  refine (((readSections σ₀ T).const_mul a).add (hu.const_mul b)).congr fun s => ?_
  change a * f σ₀ s + b * (∑ k, f (υ k) s) = f σ s
  have hsum : (∑ k, f (υ k) s) = ∑ i ∈ s, ∑ j ∈ s,
      ∑ k, block (υ k) i j ((idleAxis Qubit i).adjoint.comp (T.comp (idleAxis Qubit j))) := by
    rw [show (∑ k, f (υ k) s) = ∑ k, ∑ i ∈ s, ∑ j ∈ s,
      block (υ k) i j ((idleAxis Qubit i).adjoint.comp (T.comp (idleAxis Qubit j))) from rfl,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hsum]
  simp only [f, h, Finset.mul_sum, Finset.sum_add_distrib]

/-- Depolarization of a qubit by weight `1-p` costs at most `3*(1-p)/2` in complete error. -/
theorem completeError_depolarizing (A : Channel Qubit Qubit) {τ : State Qubit}
    (hτ : maximallyMixed τ) {p : ℝ} (hp : p ≤ 1)
    (hA : ∀ T, A.pull T = (p : ℂ) • T + ((1 - p : ℝ) : ℂ) • (τ.read T • (1 : Op Qubit))) :
    completeError A qubitIdentityChannel Set.univ ≤ 3 * (1 - p) / 2 := by
  let q := (1 - p) / 4
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hA' (T : Op Qubit) : A.pull T =
      ((1 - 3 * q : ℝ) : ℂ) • qubitIdentityChannel.pull T +
        (q : ℂ) • ∑ k, (pauliChannel k).pull T := by
    rw [hA, qubitIdentityChannel_pull, eq_sub_of_add_eq' (pauli_twirl hτ T)]
    dsimp only [q]
    push_cast
    module
  apply Real.sSup_le _ (by positivity)
  rintro _ ⟨R, hR, ρ, _, _, _, σ, σ₀, hσ, hσ₀, rfl⟩
  let : Countable R := hR
  have hΥ (k : Fin 3) : ∃ υ, Applies (pauliChannel k) ρ υ := by
    obtain ⟨υ, hυ, _⟩ := extendedState (pauliChannel k) ρ
    exact ⟨υ, hυ⟩
  choose υ hυ using hΥ
  apply csSup_le (Set.nonempty_of_mem (zeroReading σ σ₀))
  rintro _ ⟨T, _, hT, rfl⟩
  have hr := read_pauli_mix σ σ₀ υ ((1 - 3 * q : ℝ) : ℂ) q (fun i j W => by
    rw [hσ i j W, hσ₀ i j W]
    simp_rw [fun k => hυ k i j W]
    let l : Between (joint Qubit R) Qubit →L[ℂ] Op (joint Qubit R) :=
      (idleAxis Qubit i).postcomp (Idle Qubit R)
    let r : Op Qubit →L[ℂ] Between (joint Qubit R) Qubit :=
      ((idleAxis Qubit j).adjoint).precomp Qubit.E
    let f : Op Qubit →L[ℂ] ℂ := (readFunctional (H := joint Qubit R) ρ).comp (l.comp r)
    have hf (U : Op Qubit) : f U = block ρ i j U := readBlock ρ i j U
    simp_rw [← hf]
    rw [hA' W, map_add, map_smul, map_smul, map_sum]
    rfl) T
  have he : σ.read T - σ₀.read T = (q : ℂ) * ∑ k, ((υ k).read T - σ₀.read T) := by
    rw [hr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq]
  calc
    _ ≤ q * ∑ k : Fin 3, ‖(υ k).read T - σ₀.read T‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq
    _ ≤ q * ∑ k : Fin 3, (2 : ℝ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hq
      exact (norm_sub_le_of_le ((readBound (υ k) T).trans hT) ((readBound σ₀ T).trans hT)).trans_eq
        (by norm_num)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; dsimp [q]; ring

end QG.Scalar.Records
