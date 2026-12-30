import QG.Scalar.Scattering.Trees.Vertices.WardJetRing

/-! Metric connections over a commutative ring with commuting derivatives. -/

noncomputable section
open scoped BigOperators Matrix
namespace QG.Scalar.Scattering
open ScalarModel

structure WardFrame (R : Type) [CommRing R] where
  diff : Index → R →+ R
  product : ∀ i (x y : R), diff i (x * y) = diff i x * y + x * diff i y
  commute : ∀ i j x, diff i (diff j x) = diff j (diff i x)

namespace WardFrame

variable {R : Type} [CommRing R] (D : WardFrame R)

abbrev Tensor (R : Type) := Matrix Index Index R

def dMat (i : Index) (G : Tensor R) : Tensor R := G.map (D.diff i)

@[simp] theorem dMat_apply (i : Index) (G : Tensor R) (a b : Index) :
    D.dMat i G a b = D.diff i (G a b) := rfl

theorem dMat_add (i : Index) (G H : Tensor R) :
    D.dMat i (G + H) = D.dMat i G + D.dMat i H := by ext a b; simp

theorem dMat_sum {ι : Type} (s : Finset ι) (i : Index) (G : ι → Tensor R) :
    D.dMat i (∑ a ∈ s, G a) = ∑ a ∈ s, D.dMat i (G a) := by
  ext a b
  simp [Matrix.sum_apply, map_sum]

theorem dMat_mul (i : Index) (G H : Tensor R) :
    D.dMat i (G * H) = D.dMat i G * H + G * D.dMat i H := by
  ext a b
  simp [Matrix.mul_apply, map_sum, D.product, Finset.sum_add_distrib]

theorem dMat_smul (i : Index) (x : R) (G : Tensor R) :
    D.dMat i (x • G) = (D.diff i x) • G + x • D.dMat i G := by
  ext a b
  simp [D.product]

theorem dMat_transpose (i : Index) (G : Tensor R) :
    D.dMat i Gᵀ = (D.dMat i G)ᵀ := rfl

theorem dMat_comm (i j : Index) (G : Tensor R) : D.dMat i (D.dMat j G) = D.dMat j (D.dMat i G) := by
  ext a b
  exact D.commute i j _

theorem diff_one (i : Index) : D.diff i 1 = 0 := by
  have h := D.product i 1 1
  simp only [mul_one, one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem dMat_one (i : Index) : D.dMat i (1 : Tensor R) = 0 := by
  ext a b
  by_cases h : a = b <;> simp [h, D.diff_one]

def connection (half : R) (g h : Tensor R) (i : Index) : Tensor R :=
  h * (half • Matrix.of fun a j => D.diff i (g a j) + D.diff j (g a i) - D.diff a (g i j))

def Compatible (g : Tensor R) (Γ : Index → Tensor R) : Prop :=
  ∀ i, D.dMat i g = (Γ i)ᵀ * g + g * Γ i

def TorsionFree (Γ : Index → Tensor R) : Prop := ∀ a i j, Γ i a j = Γ j a i

theorem connection_torsionFree (half : R) {g h : Tensor R} (hs : gᵀ = g) :
    TorsionFree (D.connection half g h) := by
  intro a i j
  simp only [connection, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => by
    have hg : g i j = g j i := (congrArg (fun G : Tensor R => G j i) hs)
    rw [hg, add_comm (D.diff i (g b j))]

theorem connection_compatible (half : R) (hhalf : half + half = 1) {g h : Tensor R}
    (hs : gᵀ = g) (hgh : g * h = 1) : D.Compatible g (D.connection half g h) := by
  intro i
  let C := Matrix.of fun a j => D.diff i (g a j) + D.diff j (g a i) - D.diff a (g i j)
  have hC : g * D.connection half g h i = half • C := by
    change g * (h * (half • C)) = half • C
    rw [← mul_assoc, hgh, one_mul]
  have hCt : (D.connection half g h i)ᵀ * g = (half • C)ᵀ := by
    rw [← hC, Matrix.transpose_mul, hs]
  rw [hC, hCt]
  ext a b
  have hg (i j : Index) : g i j = g j i := congrArg (fun G : Tensor R => G j i) hs
  simp only [dMat_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, C,
    Matrix.of_apply]
  calc
    _ = (half + half) * D.diff i (g a b) := by rw [hhalf, one_mul]
    _ = _ := by rw [hg b a, hg b i, hg i a]; ring

theorem connection_unique (half : R) (hhalf : half + half = 1) {g h : Tensor R}
    (hs : gᵀ = g) (hhg : h * g = 1) {Γ : Index → Tensor R}
    (hC : D.Compatible g Γ) (ht : TorsionFree Γ) (i : Index) :
    Γ i = D.connection half g h i := by
  let Z (i : Index) := g * Γ i
  have hZ (i a b : Index) : D.diff i (g a b) = Z i b a + Z i a b := by
    have hp := congrArg (fun G : Tensor R => G a b) (hC i)
    have ht' : (Γ i)ᵀ * g = (Z i)ᵀ := by simp [Z, Matrix.transpose_mul, hs]
    change D.dMat i g a b = ((Γ i)ᵀ * g + g * Γ i) a b at hp
    simpa only [ht', dMat_apply, Matrix.transpose_apply, Matrix.add_apply, Z] using hp
  have hT (i a b : Index) : Z i a b = Z b a i := by
    simp only [Z, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [ht x i b]
  have h' : Z i = half • Matrix.of (fun a j =>
      D.diff i (g a j) + D.diff j (g a i) - D.diff a (g i j)) := by
    ext a j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hZ]
    rw [hT j i a, hT a j i, hT a i j]
    calc
      _ = (half + half) * Z i a j := by rw [hhalf, one_mul]
      _ = _ := by rw [hT j a i]; ring
  change Γ i = h * _
  rw [← h', show h * Z i = Γ i from by simp [Z, ← mul_assoc, hhg]]

def curvature (Γ : Index → Tensor R) (i j : Index) : Tensor R :=
  D.dMat i (Γ j) - D.dMat j (Γ i) + Γ i * Γ j - Γ j * Γ i

def ricci (Γ : Index → Tensor R) : Tensor R := Matrix.of fun i j =>
  ∑ a, D.curvature Γ a j a i

theorem curvature_connection_change {J : Tensor R} {B F : Index → Tensor R}
    (he : ∀ a, J * F a = D.dMat a J + B a * J) (i j : Index) :
    J * D.curvature F i j = D.curvature B i j * J := by
  have hd (a b : Index) : J * D.dMat a (F b) =
      D.dMat a (D.dMat b J) + (D.dMat a (B b) * J + B b * D.dMat a J) -
        D.dMat a J * F b := by
    have h := congrArg (D.dMat a) (he b)
    rw [D.dMat_mul, D.dMat_add, D.dMat_mul] at h
    exact eq_sub_of_add_eq' h
  have hdiff (a : Index) : D.dMat a J = J * F a - B a * J :=
    eq_sub_of_add_eq (he a).symm
  calc
    _ = J * D.dMat i (F j) - J * D.dMat j (F i) +
        (J * F i) * F j - (J * F j) * F i := by unfold curvature; noncomm_ring
    _ = _ := by
      rw [hd i j, hd j i, D.dMat_comm i j J, he i, he j, hdiff i, hdiff j]
      unfold curvature
      noncomm_ring

end WardFrame

def wardJetFrame {ι : Type} [DecidableEq ι] (p : ι → Index → ℂ) : WardFrame (WardJet ι) where
  diff := WardJet.diff p
  product := WardJet.diff_mul p
  commute := WardJet.diff_comm p

end QG.Scalar.Scattering
