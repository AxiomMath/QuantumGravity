import QG.Boson.Cyclic
import QG.Boson.Gaussian.Tails

/-! Joint functional calculus on the Fock carrier. Intertwining is needed
also for operators that are only bounded, so approximate simultaneously
in the two vector laws. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ComplexConjugate
namespace QG.Boson
open ScalarModel Recognition

variable {H : Hilbert} {X : Type} [MeasurableSpace X] {m n : ℕ}

theorem bounded_smul (B : ScalarModel.Spectral H X) {f : X → ℂ}
    (hf : IsBoundedBorel f) (c : ℂ) (v : H.E) :
    B.bounded (c • f) v = c • B.bounded f v := by
  let := B.finite v
  rw [boundedEval _ (bbSmul c hf), boundedEval _ hf]
  exact ((fromSpectral B).repr v).smul c (bbLp (B.law v) hf)

theorem bounded_sub_sq (B : ScalarModel.Spectral H X) {f g : X → ℂ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) (v : H.E) :
    ‖B.bounded f v - B.bounded g v‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂B.law v := by
  let := B.finite v
  rw [boundedEval _ hf, boundedEval _ hg]
  let h : Represents (fromSpectral B).action v (B.law v) := (fromSpectral B).repr v
  change ‖h.vec f - h.vec g‖ ^ 2 = _
  rw [Represents.vec, Represents.vec, ← map_sub, ← sqSub (bbLp _ hf) (bbLp _ hg),
    LinearIsometry.norm_map]
  exact sqNorm ((bbLp _ hf).sub (bbLp _ hg))

theorem character_intertwine (B L : ScalarModel.Spectral H (Fin n → ℝ)) (T : Op H)
    (he : ∀ a v, T (B.bounded (gaussChar a) v) = L.bounded (gaussChar a) (T v))
    {f : (Fin n → ℝ) → ℂ} (hf : IsBoundedBorel f) (v : H.E) :
    T (B.bounded f v) = L.bounded f (T v) := by
  let := B.finite v
  let := L.finite (T v)
  let h : Represents (fromSpectral B).action v (B.law v) := (fromSpectral B).repr v
  let k : Represents (fromSpectral L).action (T v) (L.law (T v)) := (fromSpectral L).repr (T v)
  rw [boundedEval B hf, boundedEval L hf]
  change T (h.vec f) = k.vec f
  apply (characterTests gaussChar gaussBB gaussZero gaussAdd gaussNeg
    (gaussDetermines n)).induction (B.law v + L.law (T v)) (fun g => T (h.vec g) = k.vec g)
  · intro a
    have eq := he a v
    rw [boundedEval B (gaussBB a), boundedEval L (gaussBB a)] at eq
    exact eq
  · simp [Represents.vec]
  · intro f g hf hg ef eg
    rw [h.add (bbLp _ hf) (bbLp _ hg), k.add (bbLp _ hf) (bbLp _ hg), map_add, ef, eg]
  · intro c f hf ef
    rw [h.smul c (bbLp _ hf), k.smul c (bbLp _ hf), map_smul, ef]
  intro u bu eu hu
  have h₁ := sqMulLimit (Measure.le_add_right (μ := B.law v) le_rfl) bu hf bbOne hu
  have h₂ := sqMulLimit (Measure.le_add_left (μ := L.law (T v)) le_rfl) bu hf bbOne hu
  simp only [mul_one] at h₁ h₂
  exact tendsto_nhds_unique
    (((T.continuous.comp h.iso.continuous).tendsto _ |>.comp h₁).congr eu)
    ((k.iso.continuous.tendsto _).comp h₂)

def pad (_h : m ≤ n) (a : Fin m → ℝ) (i : Fin n) : ℝ :=
  if hi : i.val < m then a ⟨i.val, hi⟩ else 0

theorem pad_inner (h : m ≤ n) (a : Fin m → ℝ) (x : Fin n → ℝ) :
    ∑ i, pad h a i * x i = ∑ i, a i * initial h x i := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  simp [pad, initial]
  rfl

theorem pad_assemble (b : WhiteBasis) (h : m ≤ n) (a : Fin m → ℝ) :
    assemble b (pad h a) = assemble b a := by
  apply ext_inner_left ℝ
  intro x
  conv_lhs => rw [real_inner_comm]
  conv_rhs => rw [real_inner_comm]
  rw [assemble_inner, assemble_inner, pad_inner]
  rfl

namespace Sectors
variable (S : Sectors H) (b : WhiteBasis)

theorem joint_intertwine (T : Op H) (ht : ∀ u v, T (S.M u v) = S.M u (T v))
    {f : (Fin n → ℝ) → ℂ} (hf : IsBoundedBorel f) (v : H.E) :
    T ((S.joint b n).bounded f v) = (S.joint b n).bounded f (T v) := by
  apply character_intertwine _ _ T _ hf v
  intro a x
  rw [S.joint_M, S.joint_M, ht]

theorem joint_initial (h : m ≤ n) {f : (Fin m → ℝ) → ℂ} (hf : IsBoundedBorel f) (v : H.E) :
    (S.joint b m).bounded f v = (S.joint b n).bounded (f ∘ initial h) v := by
  have hm := (initial_preserving h).measurable
  rw [← marginalBounded _ hm hf]
  apply character_intertwine _ _ (1 : Op H) _ hf v
  intro a x
  have he : gaussChar a ∘ initial h = gaussChar (pad h a) := by
    funext t
    simp only [Function.comp_apply, gaussChar, pad_inner]
  rw [marginalBounded _ hm (gaussBB a), he, S.joint_M, S.joint_M, pad_assemble]
  rfl

theorem joint_translate {f : Amp} (hf : Amplitude f) {g : (Fin n → ℝ) → ℂ}
    (hg : IsBoundedBorel g) (v : H.E) :
    (S.joint b n).bounded g (S.displacement f v) =
      S.displacement f ((S.joint b n).bounded
        (g ∘ (fun x => x + readout b n (shift f))) v) := by
  let y := readout b n (shift f)
  have hm : Measurable (fun x => x + y) := by fun_prop
  rw [← marginalBounded _ hm hg]
  symm
  apply character_intertwine _ _ (unitaryOp (S.displacement f)) _ hg v
  intro a x
  have he : gaussChar a ∘ (fun u => u + y) = gaussChar a y • gaussChar a := by
    funext u
    simp only [Function.comp_apply, gaussChar, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Complex.ofReal_add, Complex.exp_add, mul_comm]
  rw [marginalBounded _ hm (gaussBB a), he, bounded_smul _ (gaussBB a), S.joint_M, S.joint_M]
  change S.displacement f (gaussChar a y • S.M _ x) = S.M _ (S.displacement f x)
  rw [map_smul, S.M_shift _ hf, assemble_inner]
  rfl

end Sectors
end QG.Boson
