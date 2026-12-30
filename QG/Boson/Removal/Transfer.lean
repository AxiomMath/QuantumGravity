import QG.Spectral.Powers
import QG.Boson.Propagation

/-! Transfer of Stone propagation to integer powers of a nonnegative spectral weight. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Boson.Removal
open ScalarModel
open QG.Spectral (inversePower inversePowerAt powerSelfAdjoint powerAdd
  symmetricOfSelfAdjoint symmetricPair graphExists)

variable {H : Hilbert} {A : Spectrum H}

/-- The bounded inverse of the shifted spectral power at integer order. -/
def graphInverse (A : Spectrum H) (m : ℕ) : Op H :=
  inversePower A m

theorem graphInverse_iff (ha : A.nonnegative) (m : ℕ) (v w : H.E) :
    Graph (A.power m) v w ↔ v = graphInverse A m w := by
  simpa only [graphInverse, zero_smul, sub_zero, eq_comm] using
    (inversePowerAt ha (Nat.cast_nonneg m)).1 v w

theorem graphInverse_self (ha : A.nonnegative) (m : ℕ) :
    IsSelfAdjoint (graphInverse A m) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro v w
  have hv : Graph (A.power m) (graphInverse A m v) v := (graphInverse_iff ha m _ _).mpr rfl
  have hw : Graph (A.power m) (graphInverse A m w) w := (graphInverse_iff ha m _ _).mpr rfl
  exact (symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint A m)) hv hw).symm

theorem graphInverse_dense (ha : A.nonnegative) (m : ℕ) :
    DenseRange (graphInverse A m) := by
  apply (powerSelfAdjoint A m).dense_domain.mono
  intro v hv
  obtain ⟨w, hw⟩ := graphExists.mp hv
  exact ⟨w, ((graphInverse_iff ha m v w).mp hw).symm⟩

theorem graphInverse_add (ha : A.nonnegative) (m n : ℕ) (v : H.E) :
    graphInverse A (m + n) v = graphInverse A m (graphInverse A n v) := by
  have hn : Graph (A.power n) (graphInverse A n v) v := (graphInverse_iff ha n _ _).mpr rfl
  have hm : Graph (A.power m) (graphInverse A m (graphInverse A n v)) (graphInverse A n v) :=
    (graphInverse_iff ha m _ _).mpr rfl
  have h := (powerAdd ha (m : ℝ) (Nat.cast_nonneg n) _ _).mpr ⟨_, hm, hn⟩
  rw [← Nat.cast_add] at h
  exact ((graphInverse_iff ha (m + n) _ v).mp h).symm

/-- An operator identity on the first inverse graph power propagates the range
of the higher inverse graph power through the Stone group. -/
theorem propagate_inverse {X : Spectrum H} {W : ℝ → Unitary H H} (ha : A.nonnegative)
    (hW : Stone X W) (hgroup : ∀ s t v, W s (W t v) = W (s + t) v)
    (m : ℕ) (hm : 0 < m) (T Q : Op H)
    (hT : ∀ v, Graph X.operator (graphInverse A 1 v) (T v))
    (hcomm : ∀ v, T (graphInverse A m v) - graphInverse A m (T v) =
      graphInverse A m (Q (graphInverse A 1 v))) :
    ∀ (t : ℝ) (v : H.E), ∃ w : H.E, W t (graphInverse A m v) = graphInverse A m w ∧
      ‖w‖ ≤ Real.exp (‖Q‖ * |t|) * ‖v‖ := by
  let G := graphInverse A
  let K := G m
  let L := T.comp (G (m - 1))
  have hK : IsSelfAdjoint K := graphInverse_self ha m
  have hKs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hK
  have hsplit (v : H.E) : K v = G 1 (G (m - 1) v) := by
    simpa only [show 1 + (m - 1) = m by omega] using graphInverse_add ha 1 (m - 1) v
  have hLG (u : H.E) : L (G 1 u) = T (K u) := by
    have h : K u = G (m - 1) (G 1 u) := by
      simpa only [show (m - 1) + 1 = m by omega] using graphInverse_add ha (m - 1) 1 u
    exact congrArg T h.symm
  have hL (v : H.E) : Graph X.operator (K v) (L v) := by
    rw [hsplit v]
    exact hT (G (m - 1) v)
  have hX : X.operator.IsFormalAdjoint X.operator :=
    symmetricOfSelfAdjoint (X.real id measurable_id)
  have hweak (v w : H.E) : ⟪L v,w⟫_ℂ - ⟪v,L w⟫_ℂ = ⟪Q v,K w⟫_ℂ := by
    apply (graphInverse_dense ha 1).induction_on
      (p := fun v => ⟪L v,w⟫_ℂ - ⟪v,L w⟫_ℂ = ⟪Q v,K w⟫_ℂ) v
    · exact isClosed_eq ((L.continuous.inner continuous_const).sub
        (continuous_id.inner continuous_const)) (Q.continuous.inner continuous_const)
    intro u
    change ⟪L (G 1 u),w⟫_ℂ - ⟪G 1 u,L w⟫_ℂ = ⟪Q (G 1 u),K w⟫_ℂ
    have he : ⟪G 1 u,L w⟫_ℂ = ⟪K (T u),w⟫_ℂ :=
      (symmetricPair hX (hT u) (hL w)).symm.trans (hKs (T u) w).symm
    have hc : T (K u) - K (T u) = K (Q (G 1 u)) := hcomm u
    rw [hLG, he, ← inner_sub_left, hc]
    exact hKs (Q (G 1 u)) w
  intro t v
  refine QG.Boson.propagate hW hgroup K L hK (graphInverse_dense ha m) hL (norm_nonneg Q) ?_ t v
  intro v w
  rw [hweak]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (Q.le_opNorm v) (norm_nonneg _))

end QG.Boson.Removal
