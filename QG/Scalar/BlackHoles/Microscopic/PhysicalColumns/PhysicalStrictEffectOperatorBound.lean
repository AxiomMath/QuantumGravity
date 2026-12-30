import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictEffectBudget

/-! Pointwise entry-operator bounds on the same routed frontier. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (terminalMeasure)
open scoped Classical ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.PhysicalStrictEffectOperatorBound

open PhysicalStrictOmission (RoutedWord destination gridWord History extend frontier)
open QG.Scalar.Evaporation.ClockFiniteColumns (BodyDim)
open QG.Scalar.Evaporation.ClockEntangledMean (GridWord gridContact)
open StrictMixerPath
open private outgoingAddress outgoingAddress_injective from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictOmission
open private physicalColumns physicalColumns_rows physicalColumns_mass from QG.Scalar.BlackHoles.Microscopic.Residence.OrdinaryContact
open private unitary_mulVec_norm from QG.Scalar.BlackHoles.Microscopic.Partners.VisitZeroBlock
open private sum_biUnion_weight_le from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictOmission

variable {s : IdleLaw.Setting} {d : Mesh s} (D : Allocation d) (F : Barrier) {J : Finset ℕ}

local notation "Dim" => BodyDim d (J := J)

private theorem row_norm_sq {ι : Type*} [Fintype ι] (a x : ι → ℂ)
    (hrow : ∀ i j, a i ≠ 0 → a j ≠ 0 → i = j) :
    ‖∑ i, a i * x i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 * ‖x i‖ ^ 2 := by
  by_cases h : ∃ i, a i ≠ 0
  · rcases h with ⟨i, hi⟩
    have hzero (j : ι) (hj : j ≠ i) : a j = 0 := by
      by_contra hn
      exact hj (hrow j i hn hi)
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · rw [norm_mul, mul_pow]
    · intro j _ hj
      simp [hzero j hj]
    · simp
    · intro j _ hj
      simp [hzero j hj]
    · simp
  · push Not at h
    simp [h]

/-- The routed strict children are a contraction on every original
incident body vector. Each routed row has at most one nonzero incident
axis, and the row inclusion into the physical contact is injective. -/
theorem routed_step_energy_le (hs : 0 < spacing s) (u : J) (x : Fin (Dim u) → ℂ) :
    (∑ a : RoutedWord D u, ∑ k,
      ‖(gridContact D F u (destination D a) (gridWord D a) *ᵥ x) k‖ ^ 2) ≤
      ∑ i, ‖x i‖ ^ 2 := by
  by_cases hu : u.val = 0
  · let _ : IsEmpty (RoutedWord D u) :=
      ⟨fun a => Nat.not_lt_zero _ (a.property.2.trans_le hu.le)⟩
    simpa using (Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (Dim u))))
      (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _))
  let rows := Σ a : RoutedWord D u, Fin (Dim (destination D a))
  let A (b : rows) (i : Fin (Dim u)) := physicalColumns D F u.val (outgoingAddress D b) i
  have haxis (i : Fin (Dim u)) :
      (∑ b : rows, ‖A b i‖ ^ 2) ≤ 1 := by
    calc
      _ ≤ ∑ b : OrdinaryOutgoing D u.val, ‖physicalColumns D F u.val b i‖ ^ 2 :=
        Finset.sum_le_sum_of_injOn (outgoingAddress D (u := u))
          (outgoingAddress_injective D u).injOn (Finset.subset_univ _)
          (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
      _ ≤ 1 := physicalColumns_mass D F hs (Nat.pos_of_ne_zero hu) i
  calc
    _ = ∑ b : rows, ∑ i, ‖A b i‖ ^ 2 * ‖x i‖ ^ 2 := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ =>
        row_norm_sq (A ⟨a, k⟩) x (physicalColumns_rows D F u.val _)
    _ = ∑ i, (∑ b : rows, ‖A b i‖ ^ 2) * ‖x i‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (haxis i)

private def pathEnergy {u : J} (z : MixerTuple Dim) (x : Fin (Dim u) → ℂ)
    (p : History u) : ℝ :=
  ∑ k, ‖(amplitude (gridContact D F) p.2 z *ᵥ x) k‖ ^ 2

private theorem pathEnergy_nonneg {u : J} (z : MixerTuple Dim)
    (x : Fin (Dim u) → ℂ) (p : History u) : 0 ≤ pathEnergy D F z x p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem children_energy_le (hs : 0 < spacing s) {u : J} (z : MixerTuple Dim)
    (x : Fin (Dim u) → ℂ) (p : History u) :
    (∑ a : RoutedWord D p.1, pathEnergy D F z x (extend D p a)) ≤ pathEnergy D F z x p := by
  let y := amplitude (gridContact D F) p.2 z *ᵥ x
  have hy :
      (∑ k, ‖((z p.1).val *ᵥ y) k‖ ^ 2) = ∑ k, ‖y k‖ ^ 2 := by
    have he := congrArg (fun t : ℝ => t ^ 2) (unitary_mulVec_norm (z p.1).property y)
    simpa only [EuclideanSpace.norm_sq_eq, PiLp.toLp_apply] using he
  calc
    _ = ∑ a : RoutedWord D p.1, ∑ k,
      ‖(gridContact D F p.1 (destination D a) (gridWord D a) *ᵥ ((z p.1).val *ᵥ y)) k‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [pathEnergy, PhysicalStrictOmission.extend, StrictMixerPath.amplitude, ← Matrix.mulVec_mulVec, y]
        rfl
    _ ≤ _ := (routed_step_energy_le D F hs p.1 ((z p.1).val *ᵥ y)).trans_eq hy

/-- Stopping the original routed tree, including a history-dependent
stop, preserves the bound on total squared body energy at each prefix. -/
theorem routed_frontier_energy_le (hs : 0 < spacing s) {u : J}
    (stop : History u → Prop) (z : MixerTuple Dim) (x : Fin (Dim u) → ℂ)
    (n : ℕ) (p : History u) :
    (∑ q ∈ frontier D stop n p, ∑ k, ‖(amplitude (gridContact D F) q.2 z *ᵥ x) k‖ ^ 2) ≤
      ∑ k, ‖(amplitude (gridContact D F) p.2 z *ᵥ x) k‖ ^ 2 := by
  change (∑ q ∈ frontier D stop n p, pathEnergy D F z x q) ≤ pathEnergy D F z x p
  induction n generalizing p with
  | zero => simp [PhysicalStrictOmission.frontier]
  | succ n ih =>
    by_cases h : PhysicalStrictOmission.stops (d := d) stop p
    · simp [PhysicalStrictOmission.frontier, h]
    · rw [PhysicalStrictOmission.frontier, ite_eq_right h]
      refine (sum_biUnion_weight_le _ _ _ (pathEnergy_nonneg D F z x)).trans ?_
      exact (Finset.sum_le_sum fun a _ => ih (extend D p a)).trans (children_energy_le D F hs z x p)

end QG.Scalar.Microscopic.PhysicalStrictEffectOperatorBound

namespace QG.Scalar.Microscopic.PhysicalStrictInstalledMenu.FrontierClock

open PhysicalStrictOmission (History HistoryAt pathAt pathAt_history)
open QG.Scalar.Evaporation.ClockFiniteColumns (BodyDim)
open QG.Scalar.Evaporation.ClockEntangledMean (GridWord gridContact)
open QG.Scalar.Evaporation.ScalarBlockVariance (Address)
open QG.Scalar.Evaporation.ScalarBypass (Body)
open StrictMixerPath

variable {s : IdleLaw.Setting} {d : Mesh s} {D : Allocation d}
  {J : Finset ℕ} {frame : Measure Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}
  (P : FrontierClock D J frame fibre) (F : Barrier) (j : QG.Scalar.Evaporation.ClockTest) (r : J)

local notation "Dim" => BodyDim d (J := J)
local notation "Output" => Lp (Hilbert.E (fibre j)) 2 (terminalMeasure frame)
local notation "Sector" => (fun t => Body (Dim t) (Hilbert.E (FrontierClock.spectator P j t)))

/-- The accepted histories visiting the chosen source, indexed by their
original terminal charge. -/
abbrev EffectVisitors (t : J) := {i : HistoryAt P.family t // P.effectVisits r j t i}

open private split tailMatrix prefixEntry prefixIndex suffixPath from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictEffectSlices
open private synthesis_eq_sum mixer_entry_sum_apply strictPath_self_eq_nil from
  QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictEffectBudget
open private sum_historyAt from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictOmission

private def entryMatrix (x : EuclideanSpace ℂ (Address (Dim r))) :
    Matrix (Fin (Dim r)) (Fin (Dim r)) ℂ :=
  Matrix.of fun k l => x (k, l)

private def entryInput (z : MixerTuple Dim) (x : EuclideanSpace ℂ (Address (Dim r))) :
    Body (Dim r) (P.effectSpectator j r).E :=
  WithLp.toLp 2 fun k => ∑ l, x (k, l) • P.effectActive F j r z l

/-- The matrix of one active path with the selected mixer replaced by
the supplied entries, and all other contact matrices unchanged. -/
def effectPathMatrix (z : MixerTuple Dim) (x : EuclideanSpace ℂ (Address (Dim r)))
    {t : J} (i : P.EffectVisitors j r t) : Matrix (Fin (Dim t)) (Fin (Dim P.start)) ℂ :=
  tailMatrix P F j r z i *
    (entryMatrix r x * amplitude (gridContact D F) (split P j r i).prefixPath z)

private theorem entryInput_at (z : MixerTuple Dim) (x : EuclideanSpace ℂ (Address (Dim r)))
    (y : P.effectPrefixes j r × Fin (Dim P.start)) (k : Fin (Dim r)) :
    prefixEntry P j r y k (P.entryInput F j r z x) =
      ∑ l, x (k, l) * amplitude (gridContact D F) y.1.val z l y.2 := by
  let read := PiLp.proj (𝕜 := ℂ) 2 (fun _ : P.effectPrefixes j r × Fin (Dim P.start) => ℂ) y
  let v (l : Fin (Dim r)) : EuclideanSpace ℂ (P.effectPrefixes j r × Fin (Dim P.start)) :=
    P.effectActive F j r z l
  change read (∑ l, x (k, l) • v l) = _
  rw [map_sum read]
  exact Finset.sum_congr rfl fun l _ => map_smul read (x (k, l)) (v l)

private theorem suffixPath_entryInput (z : MixerTuple Dim) (x : EuclideanSpace ℂ (Address (Dim r)))
    {t : J} (i : P.EffectVisitors j r t) :
    suffixPath P F j r z i (P.entryInput F j r z x) =
      (WithLp.toLp 2 (fun b => ∑ a, P.effectPathMatrix F j r z x i b a • P.sections j t i.val a) :
        Sector t) := by
  apply PiLp.ext
  intro b
  simp only [suffixPath, sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, WithLp.ofLp_smul, Pi.smul_apply,
    P.entryInput_at F j r, prefixIndex, effectPathMatrix, Matrix.mul_apply, entryMatrix, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, mul_comm]

/-- The placed entry operator uses exactly the original measured
sections and the original prefix and suffix on each visiting path. -/
theorem effectEntryOperator_apply (z : MixerTuple Dim) (x : EuclideanSpace ℂ (Address (Dim r))) :
    P.effectEntryOperator F j r z x =
      P.place j (WithLp.toLp 2 fun t => ∑ i : P.EffectVisitors j r t,
        (WithLp.toLp 2 fun b => ∑ a, P.effectPathMatrix F j r z x i b a • P.sections j t i.val a)) := by
  rw [effectEntryOperator, synthesis_eq_sum]
  have hinput : (∑ p : Address (Dim r), x p • PiLp.single 2 p.1
      (P.effectActive F j r z p.2)) = P.entryInput F j r z x := by
    apply PiLp.ext
    intro k
    exact mixer_entry_sum_apply (P.effectActive F j r z) x k
  rw [hinput]
  simp only [effectSuffix, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ContinuousLinearEquiv.coe_coe, PiLp.coe_symm_continuousLinearEquiv]
  congr 1
  apply PiLp.ext
  intro t
  simp only [ContinuousLinearMap.pi_apply, sum_apply]
  exact Finset.sum_congr rfl fun i _ => P.suffixPath_entryInput F j r z x i

/-- A finite section synthesis bound within each terminal charge.
This condition concerns the original measured sections and all complex
coefficients on visiting histories and incident axes. -/
def EffectSectionBound (M : ℝ) : Prop :=
  ∀ (t : J) (c : P.EffectVisitors j r t → Fin (Dim P.start) → ℂ),
    ‖∑ i, ∑ a, c i a • P.sections j t i.val a‖ ^ 2 ≤ M * ∑ i, ∑ a, ‖c i a‖ ^ 2

/-- Without an orthogonality input the total squared section norms in
each charge yield an explicit synthesis envelope. -/
theorem effectSectionBound_of_sum_norm_sq {M : ℝ}
    (h : ∀ t : J, (∑ i : P.EffectVisitors j r t, ∑ a, ‖P.sections j t i.val a‖ ^ 2) ≤ M) :
    P.EffectSectionBound j r M := by
  intro t c
  let w (p : P.EffectVisitors j r t × Fin (Dim P.start)) := c p.1 p.2
  let e (p : P.EffectVisitors j r t × Fin (Dim P.start)) := P.sections j t p.1.val p.2
  change ‖∑ i, ∑ a, w (i, a) • e (i, a)‖ ^ 2 ≤ M * ∑ i, ∑ a, ‖w (i, a)‖ ^ 2
  rw [← Fintype.sum_prod_type (f := fun p => w p • e p),
    ← Fintype.sum_prod_type (f := fun p => ‖w p‖ ^ 2)]
  calc
    _ ≤ (∑ p, ‖w p‖ * ‖e p‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_smul] using norm_sum_le (s := Finset.univ) (f := fun p => w p • e p)
    _ ≤ (∑ p, ‖w p‖ ^ 2) * (∑ p, ‖e p‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
      rw [mul_comm M]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Fintype.sum_prod_type, e] using h t

/-- Within a terminal charge, pairwise orthogonal measured sections
need only their individual squared norm bound. -/
theorem effectSectionBound_of_orthogonal {M : ℝ}
    (horth : ∀ (t : J) (p q : P.EffectVisitors j r t × Fin (Dim P.start)), p ≠ q →
      ⟪P.sections j t p.1.val p.2, P.sections j t q.1.val q.2⟫_ℂ = 0)
    (hM : ∀ (t : J) (i : P.EffectVisitors j r t) (a : Fin (Dim P.start)),
      ‖P.sections j t i.val a‖ ^ 2 ≤ M) :
    P.EffectSectionBound j r M := by
  intro t c
  let w (p : P.EffectVisitors j r t × Fin (Dim P.start)) := c p.1 p.2
  let e (p : P.EffectVisitors j r t × Fin (Dim P.start)) := P.sections j t p.1.val p.2
  have hsum (S : Finset (P.EffectVisitors j r t × Fin (Dim P.start))) :
      ‖∑ p ∈ S, w p • e p‖ ^ 2 = ∑ p ∈ S, ‖w p‖ ^ 2 * ‖e p‖ ^ 2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [Finset.sum_insert hp, Finset.sum_insert hp]
      have he : ⟪w p • e p, ∑ q ∈ S, w q • e q⟫_ℂ = 0 := by
        rw [inner_sum]
        apply Finset.sum_eq_zero
        intro q hq
        have hne : p ≠ q := fun h => hp (h ▸ hq)
        simp [inner_smul_left, inner_smul_right, show ⟪e p, e q⟫_ℂ = 0 from horth t p q hne]
      have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he
      simp only [← pow_two] at hadd
      rw [hadd, ih, norm_smul, mul_pow]
  change ‖∑ i, ∑ a, w (i, a) • e (i, a)‖ ^ 2 ≤ M * ∑ i, ∑ a, ‖w (i, a)‖ ^ 2
  rw [← Fintype.sum_prod_type (f := fun p => w p • e p),
    ← Fintype.sum_prod_type (f := fun p => ‖w p‖ ^ 2)]
  rw [hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => by
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM t p.1 p.2) (sq_nonneg _)

private def matrixMass {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ :=
  ∑ i, ∑ k, ‖A i k‖ ^ 2

private theorem matrixMass_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    0 ≤ matrixMass A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem matrixMass_mul_le_left {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) (B : Matrix κ η ℂ) :
    matrixMass (A * B) ≤ ‖A‖ ^ 2 * matrixMass B := by
  unfold matrixMass
  rw [Finset.sum_comm (f := fun i j => ‖(A * B) i j‖ ^ 2),
    Finset.sum_comm (f := fun k j => ‖B k j‖ ^ 2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let b : EuclideanSpace ℂ κ := WithLp.toLp 2 fun k => B k j
  have hb := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A b) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hb
  exact hb

private theorem matrixMass_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    matrixMass Aᴴ = matrixMass A := by
  simp only [matrixMass, Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

private theorem matrixMass_mul_le_right {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    [DecidableEq κ] [DecidableEq η] (A : Matrix ι κ ℂ) (B : Matrix κ η ℂ) :
    matrixMass (A * B) ≤ ‖B‖ ^ 2 * matrixMass A := by
  have h := matrixMass_mul_le_left Bᴴ Aᴴ
  rw [← Matrix.conjTranspose_mul, matrixMass_adjoint, matrixMass_adjoint,
    Matrix.l2_opNorm_conjTranspose] at h
  exact h

private theorem entryMatrix_mass (x : EuclideanSpace ℂ (Address (Dim r))) :
    matrixMass (entryMatrix r x) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

private theorem effectEntryOperator_norm_sq_le_of_mass (z : MixerTuple Dim)
    (x : EuclideanSpace ℂ (Address (Dim r))) {M : ℝ} (hM : P.EffectSectionBound j r M) :
    ‖P.effectEntryOperator F j r z x‖ ^ 2 ≤ M *
      ∑ t, ∑ i : P.EffectVisitors j r t, matrixMass (P.effectPathMatrix F j r z x i) := by
  rw [P.effectEntryOperator_apply F j r z x, (P.place j).norm_map, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  let y : Sector t := ∑ i : P.EffectVisitors j r t,
    WithLp.toLp 2 fun b => ∑ a, P.effectPathMatrix F j r z x i b a • P.sections j t i.val a
  change ‖y‖ ^ 2 ≤ _
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin (Dim t) => (P.spectator j t).E) y]
  simp only [y, WithLp.ofLp_sum, Finset.sum_apply, matrixMass]
  rw [Finset.sum_comm (f := fun i b => ∑ a, ‖P.effectPathMatrix F j r z x i b a‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => hM t (fun i a => P.effectPathMatrix F j r z x i b a)

private theorem opNorm_sq_le_of_forall {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (A : V →L[ℂ] H) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, ‖A x‖ ^ 2 ≤ M * ‖x‖ ^ 2) : ‖A‖ ^ 2 ≤ M := by
  have hh : ‖A‖ ≤ Real.sqrt M := by
    refine A.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (by decide : (2 : ℕ) ≠ 0)).mp
    simpa only [mul_pow, Real.sq_sqrt hM] using h x
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt hM)

/-- Squared operator norm of each fixed prefix times that of its
complementary departing contact and suffix. The redrawn matrix is
excluded from both factors. -/
def effectPathOperatorWeight (z : MixerTuple Dim) : ℝ :=
  ∑ t, ∑ i : P.EffectVisitors j r t, ‖tailMatrix P F j r z i‖ ^ 2 *
    ‖amplitude (gridContact D F) (split P j r i).prefixPath z‖ ^ 2

/-- The actual entry operator pays the measured section envelope
times the complementary operator weights of the visiting histories. -/
theorem effectEntryOperator_norm_sq_le_of_pathWeights (z : MixerTuple Dim)
    {M : ℝ} (hM : 0 ≤ M) (hsec : P.EffectSectionBound j r M) :
    ‖P.effectEntryOperator F j r z‖ ^ 2 ≤ M * P.effectPathOperatorWeight F j r z := by
  have hw : 0 ≤ P.effectPathOperatorWeight F j r z := by unfold effectPathOperatorWeight; positivity
  apply opNorm_sq_le_of_forall _ (mul_nonneg hM hw)
  intro x
  refine (P.effectEntryOperator_norm_sq_le_of_mass F j r z x hsec).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hM
  rw [effectPathOperatorWeight, Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  let A := tailMatrix P F j r z i
  let C := entryMatrix r x
  let B := amplitude (gridContact D F) (split P j r i).prefixPath z
  calc
    _ ≤ ‖A‖ ^ 2 * matrixMass (C * B) := matrixMass_mul_le_left A (C * B)
    _ ≤ ‖A‖ ^ 2 * (‖B‖ ^ 2 * matrixMass C) :=
      mul_le_mul_of_nonneg_left (matrixMass_mul_le_right C B) (sq_nonneg _)
    _ = _ := by rw [show matrixMass C = ‖x‖ ^ 2 from entryMatrix_mass r x]; ring

private theorem effectPathMatrix_start (z : MixerTuple Dim)
    (x : EuclideanSpace ℂ (Address (Dim P.start))) {t : J}
    (i : P.EffectVisitors j P.start t) :
    P.effectPathMatrix F j P.start z x i =
      amplitude (gridContact D F) (P.path j t i.val) (Function.update z P.start 1) *
        entryMatrix P.start x := by
  have hp := strictPath_self_eq_nil (split P j P.start i).prefixPath
  have hu := (split P j P.start i).amplitude_update (gridContact D F) z 1
  change amplitude (gridContact D F) (P.path j t i.val) (Function.update z P.start 1) =
    tailMatrix P F j P.start z i * (1 : Matrix _ _ ℂ) *
      amplitude (gridContact D F) (split P j P.start i).prefixPath z at hu
  rw [hp, StrictMixerPath.amplitude, Matrix.mul_one, Matrix.mul_one] at hu
  rw [effectPathMatrix, hp, StrictMixerPath.amplitude, Matrix.mul_one, hu]

private theorem visiting_energy_start_le (hs : 0 < spacing s) (z : MixerTuple Dim)
    (v : Fin (Dim P.start) → ℂ) :
    (∑ t, ∑ i : P.EffectVisitors j P.start t,
      ∑ b, ‖(amplitude (gridContact D F) (P.path j t i.val) z *ᵥ v) b‖ ^ 2) ≤
      ∑ k, ‖v k‖ ^ 2 := by
  let energy (q : History P.start) := ∑ b, ‖(amplitude (gridContact D F) q.2 z *ᵥ v) b‖ ^ 2
  calc
    _ = ∑ t, ∑ i : P.EffectVisitors j P.start t, energy i.val.val.val := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
      change energy ⟨t, pathAt i.val⟩ = energy i.val.val.val
      rw [pathAt_history]
    _ ≤ ∑ t, ∑ i : HistoryAt P.family t, energy i.val.val := by
      refine Finset.sum_le_sum fun t _ => ?_
      exact Finset.sum_le_sum_of_injOn Subtype.val
        Subtype.val_injective.injOn (Finset.subset_univ _)
        (fun _ _ => le_rfl) (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ q ∈ P.family, energy q := sum_historyAt P.family energy
    _ ≤ _ := by
      simpa only [PhysicalStrictOmission.histories, energy, StrictMixerPath.amplitude, Matrix.one_mulVec]
        using PhysicalStrictEffectOperatorBound.routed_frontier_energy_le D F hs P.stop z v
          P.depth ⟨P.start, .nil⟩

private theorem effectPathMatrix_start_mass_le (hs : 0 < spacing s) (z : MixerTuple Dim)
    (x : EuclideanSpace ℂ (Address (Dim P.start))) :
    (∑ t, ∑ i : P.EffectVisitors j P.start t, matrixMass (P.effectPathMatrix F j P.start z x i)) ≤
      ‖x‖ ^ 2 := by
  let C := entryMatrix P.start x
  let w := Function.update z P.start (1 : LevelMixer (Dim P.start))
  let output (t : J) (i : P.EffectVisitors j P.start t) (a : Fin (Dim P.start)) :=
    ∑ b, ‖(amplitude (gridContact D F) (P.path j t i.val) w *ᵥ (fun k => C k a)) b‖ ^ 2
  calc
    _ = ∑ t, ∑ i : P.EffectVisitors j P.start t, ∑ a, output t i a := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
      rw [P.effectPathMatrix_start F j z x i, matrixMass, Finset.sum_comm]
      rfl
    _ = ∑ a, ∑ t, ∑ i : P.EffectVisitors j P.start t, output t i a := by
      simp only [Finset.sum_comm (f := fun i a => output _ i a)]
      exact Finset.sum_comm
    _ ≤ ∑ a, ∑ k, ‖C k a‖ ^ 2 :=
      Finset.sum_le_sum fun a _ => P.visiting_energy_start_le F j hs w (fun k => C k a)
    _ = ‖x‖ ^ 2 := Finset.sum_comm.trans (entryMatrix_mass P.start x)

/-- At the entrance the routed body contraction pays all complementary
suffixes together. The squared norm is bounded by the measured section
envelope uniformly in every mixer tuple, with no body-dimension factor. -/
theorem effectEntryOperator_start_norm_sq_le (hs : 0 < spacing s) (z : MixerTuple Dim)
    {M : ℝ} (hM : 0 ≤ M) (hsec : P.EffectSectionBound j P.start M) :
    ‖P.effectEntryOperator F j P.start z‖ ^ 2 ≤ M := by
  apply opNorm_sq_le_of_forall _ hM
  intro x
  exact (P.effectEntryOperator_norm_sq_le_of_mass F j P.start z x hsec).trans
    (mul_le_mul_of_nonneg_left (P.effectPathMatrix_start_mass_le F j hs z x) hM)

end QG.Scalar.Microscopic.PhysicalStrictInstalledMenu.FrontierClock
