import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSectionSupport

/-! Changing a positive internal radix preserves the full coefficient space. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel
open QG.Canonical.MovingProduct (Cell)
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PrivateRadix

open MovingCellInternal (Allowed)
open MovingCellCoefficients (Base State Label sector raw)
open MovingCellSections (curry)
open private norm_lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
open private rep from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellCoefficients

set_option maxHeartbeats 900000

/-- The natural index in a fixed rotation and magnetic copy. -/
def naturalIndex {N : ℕ} (i : Allowed N) : ℕ := i.1.1 + N * i.1.2.1

private def encode {N M : ℕ} (hM : 0 < M) (i : Allowed N) : Allowed M :=
  ⟨(naturalIndex i % M, naturalIndex i / M, i.1.2.2.1, i.1.2.2.2),
    ⟨Nat.mod_lt _ hM, i.2.2⟩⟩

private theorem encode_index {N M : ℕ} (hM : 0 < M) (i : Allowed N) :
    naturalIndex (encode hM i) = naturalIndex i :=
  Nat.mod_add_div _ _

private theorem encode_encode {N M K : ℕ} (hM : 0 < M) (hK : 0 < K) (i : Allowed N) :
    encode hK (encode hM i) = encode hK i := by
  apply Subtype.ext
  change (naturalIndex (encode hM i) % K, naturalIndex (encode hM i) / K,
      i.1.2.2.1, i.1.2.2.2) = (naturalIndex i % K, naturalIndex i / K, i.1.2.2.1, i.1.2.2.2)
  rw [encode_index]

private theorem encode_self {N : ℕ} (hN : 0 < N) (i : Allowed N) : encode hN i = i := by
  apply Subtype.ext
  rcases i with ⟨⟨d,q,J,m⟩,hi⟩
  have hd : d < N := hi.1
  change ((d + N*q) % N, (d + N*q) / N, J, m) = (d,q,J,m)
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.add_mul_div_left _ _ hN,
    Nat.div_eq_of_lt hd, zero_add]

/-- Re-encode digit and quotient in the target radix, preserving the natural
index, rotation type, and magnetic index. -/
def labels {N M : ℕ} (hN : 0 < N) (hM : 0 < M) : Allowed N ≃ Allowed M where
  toFun := encode hM
  invFun := encode hN
  left_inv i := (encode_encode hM hN i).trans (encode_self hN i)
  right_inv i := (encode_encode hN hM i).trans (encode_self hM i)

variable {N M : ℕ} (hN : 0 < N) (hM : 0 < M)

theorem labels_digit (i : Allowed N) : (labels hN hM i).1.1 = naturalIndex i % M := rfl

theorem labels_quotient (i : Allowed N) :
    (labels hN hM i).1.2.1 = naturalIndex i / M := rfl

theorem labels_rotation (i : Allowed N) : (labels hN hM i).1.2.2.1 = i.1.2.2.1 := rfl

theorem labels_magnetic (i : Allowed N) : (labels hN hM i).1.2.2.2 = i.1.2.2.2 := rfl

theorem labels_index (i : Allowed N) : naturalIndex (labels hN hM i) = naturalIndex i :=
  encode_index hM i

/-- Every index the target radix can hold in one digit has quotient zero. -/
theorem labels_below (i : Allowed N) (hi : naturalIndex i < M) :
    (labels hN hM i).1.1 = naturalIndex i ∧ (labels hN hM i).1.2.1 = 0 :=
  ⟨Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi⟩

/-- Within a common affordable prefix the digit is unchanged and both
quotients are zero. -/
theorem labels_prefix (i : Allowed N) {K : ℕ} (hKN : K ≤ N) (hKM : K ≤ M)
    (hi : naturalIndex i < K) :
    (labels hN hM i).1.1 = i.1.1 ∧ i.1.2.1 = 0 ∧ (labels hN hM i).1.2.1 = 0 := by
  obtain ⟨hd, hq⟩ := labels_below hN hM i (hi.trans_le hKM)
  obtain ⟨hd', hq'⟩ := labels_below hN hN i (hi.trans_le hKN)
  have he : labels hN hN i = i := encode_self hN i
  rw [he] at hd' hq'
  exact ⟨hd.trans hd'.symm, hq', hq⟩

/-- The entire label is fixed at quotient zero when its digit fits the new radix. -/
theorem labels_fixed_of_quotient_zero (i : Allowed N) (hq : i.1.2.1 = 0) (hd : i.1.1 < M) :
    (labels hN hM i).1 = i.1 := by
  have hindex : naturalIndex i = i.1.1 := by simp only [naturalIndex, hq, Nat.mul_zero, Nat.add_zero]
  obtain ⟨hd', hq'⟩ := labels_below hN hM i (hindex.symm ▸ hd)
  exact Prod.ext (hd'.trans hindex) (Prod.ext (hq'.trans hq.symm) rfl)

private def lpReindex {I K : Type*} (e : I ≃ K) (E : K → Type*)
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)] :
    lp (fun i => E (e i)) 2 ≃ₗᵢ[ℂ] lp E 2 where
  toFun f := ⟨Equiv.piCongrLeft E e f, memℓp_gen (by
    apply e.summable_iff.mp
    refine ((lp.memℓp f).summable (by norm_num)).congr fun i => ?_
    exact congrArg (fun y : E (e i) => ‖y‖ ^ (2 : ℝ≥0∞).toReal)
      (Equiv.piCongrLeft_apply_apply E e f i).symm)⟩
  invFun g := ⟨fun i => g (e i), memℓp_gen (e.summable_iff.mpr
    ((lp.memℓp g).summable (by norm_num)))⟩
  left_inv f := lp.ext (funext (Equiv.piCongrLeft_apply_apply E e f))
  right_inv g := lp.ext (by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact Equiv.piCongrLeft_apply_apply E e (fun i => g (e i)) i)
  map_add' f g := lp.ext (by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact (Equiv.piCongrLeft_apply_apply E e (f + g) i).trans
      (congrArg₂ (· + ·) (Equiv.piCongrLeft_apply_apply E e f i)
        (Equiv.piCongrLeft_apply_apply E e g i)).symm)
  map_smul' z f := lp.ext (by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact (Equiv.piCongrLeft_apply_apply E e (z • f) i).trans
      (congrArg (z • ·) (Equiv.piCongrLeft_apply_apply E e f i)).symm)
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_lp_sq, norm_lp_sq f]
    exact (e.tsum_eq (fun j => ‖Equiv.piCongrLeft E e f j‖ ^ (2 : ℕ))).symm.trans
      (tsum_congr fun i => congrArg (fun y : E (e i) => ‖y‖ ^ (2 : ℕ))
        (Equiv.piCongrLeft_apply_apply E e f i))

private theorem lpReindex_apply {I K : Type*} (e : I ≃ K) (E : K → Type*)
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)]
    (f : lp (fun i => E (e i)) 2) (i : I) : lpReindex e E f (e i) = f i :=
  Equiv.piCongrLeft_apply_apply E e f i

/-- Transport every sector coefficient to the corresponding target label. -/
def state (a : Cell) (c : Constants) (first : ℕ) (hN : 0 < N) (hM : 0 < M) :
    State a c first N ≃ₗᵢ[ℂ] State a c first M :=
  lpReindex ((Equiv.refl ℕ).prodCongr (labels hN hM))
    (fun q : Label M => sector a c first q.1)

theorem state_apply (a : Cell) (c : Constants) (first : ℕ) (hN : 0 < N) (hM : 0 < M)
    (v : State a c first N) (n : ℕ) (i : Allowed N) :
    state a c first hN hM v (n, labels hN hM i) = v (n,i) :=
  lpReindex_apply ((Equiv.refl ℕ).prodCongr (labels hN hM))
    (fun q : Label M => sector a c first q.1) v (n,i)

/-- Transport the travelling Hilbert vector at each internal label. -/
def internal (H : Hilbert) (hN : 0 < N) (hM : 0 < M) :
    (MovingCellInternal.internal H N).E ≃ₗᵢ[ℂ] (MovingCellInternal.internal H M).E :=
  lpReindex (labels hN hM) (fun _ => H.E)

theorem internal_apply (H : Hilbert) (hN : 0 < N) (hM : 0 < M)
    (u : (MovingCellInternal.internal H N).E) (i : Allowed N) :
    internal H hN hM u (labels hN hM i) = u i :=
  lpReindex_apply (labels hN hM) (fun _ => H.E) u i

private theorem raw_allowed {a : Cell} {c : Constants} {first N : ℕ}
    (v : State a c first N) (n : ℕ) (i : Allowed N) :
    raw v n i.val = rep (v (n,i)).val := dite_eq_left i.property

private theorem state_raw (a : Cell) (c : Constants) (first : ℕ) (hN : 0 < N) (hM : 0 < M)
    (v : State a c first N) (n : ℕ) (i : Allowed N) :
    raw (state a c first hN hM v) n (labels hN hM i).val = raw v n i.val := by
  exact (raw_allowed (state a c first hN hM v) n (labels hN hM i)).trans
    ((congrArg (fun w : sector a c first n => rep w.val)
      (state_apply a c first hN hM v n i)).trans (raw_allowed v n i).symm)

/-- State reindexing commutes almost everywhere with the Bochner curry. -/
theorem curry_ae {c : Constants} (x : Realized c) (a : Cell) (first : ℕ)
    (hN : 0 < N) (hM : 0 < M) (v : State a c first N) :
    ∀ᵐ z ∂(volume : Measure Base),
      curry (N := M) x (state a c first hN hM v) z = internal x.H hN hM (curry (N := N) x v z) := by
  filter_upwards [MovingSectionSupport.curry_wave_ae x (state a c first hN hM v),
    MovingSectionSupport.curry_wave_ae x v] with z hw hv
  apply lp.ext
  funext j
  obtain ⟨i, rfl⟩ := (labels hN hM).surjective j
  refine Eq.trans ?_ (internal_apply x.H hN hM (curry x v z) i).symm
  apply (RowTableSpectrum.sectors x).ext
  intro n
  have he := congrFun (state_raw a c first hN hM v n i) z
  exact (hw (labels hN hM i) n).trans ((EventuallyEq.of_eq he).trans (hv i n).symm)

end QG.Scalar.Binding.PrivateRadix
