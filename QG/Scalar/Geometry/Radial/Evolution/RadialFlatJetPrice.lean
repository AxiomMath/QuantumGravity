import QG.Scalar.Geometry.Radial.Evolution.RadialFlatDirichlet
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedMomentumPrice

/-! Ordered spatial derivatives of the constant-coefficient Dirichlet
estimates and the order-eight conclusion for the actual longitudinal tangent. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private radial_vectorLap_words from QG.Scalar.Geometry.Radial.Evolution.RadialFlatCutoff
open private radial_word_add radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice
open private word_sum from QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets

set_option backward.isDefEq.respectTransparency false

private theorem radial_word_partialD {f : Function3} (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (w : List Axis) (i : Axis) :
    spatialDerivative (partialD f i) w = partialD (spatialDerivative f w) i := by
  induction w with
  | nil => rfl
  | cons j l ih =>
    change partialD (spatialDerivative (partialD f i) l) j =
      partialD (partialD (spatialDerivative f l) j) i
    rw [ih, partialD_comm (spatial_smooth hf l 2) i j]

private theorem radial_word_sum {ι : Type} (I : Finset ι) {f : ι → Function3}
    (hf : ∀ i ∈ I, ∀ n : ℕ, ContDiff ℝ n (f i)) (w : List Axis) :
    spatialDerivative (∑ i ∈ I, f i) w = ∑ i ∈ I, spatialDerivative (f i) w := by
  have h := word_sum (ι := ι) (E := ℝ) I (f := f) (fun i hi n => hf i hi n) w
  simpa only [spatialDifferentialWord_real] using h

private theorem radial_word_grad2 (f : Function3) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (w : List Axis) : spatialDerivative (grad2 f) w = grad2 (spatialDerivative f w) := by
  have he (g : Function3) : grad2 g = ∑ j : Axis, partialD (partialD g j) j := by
    funext x
    simp only [grad2, Finset.sum_apply]
  rw [he, he, radial_word_sum _ (fun j _ n => partialD_smooth (m := n)
    (partialD_smooth (m := n+1) (hf (n+2)) j) j)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [radial_word_partialD (fun n => partialD_smooth (hf (n+1)) j), radial_word_partialD hf]

private theorem radial_word_vectorLap (Y : Vector3) (hY : ∀ i (n : ℕ), ContDiff ℝ n (Y i))
    (w : List Axis) (i : Axis) :
    spatialDerivative (vectorLap Y i) w = vectorLap (fun j => spatialDerivative (Y j) w) i := by
  have he (Z : Vector3) (hZ : ∀ k (n : ℕ), ContDiff ℝ n (Z k)) :
      vectorLap Z i = ∑ j : Axis, (partialD (partialD (Z i) j) j +
        (1 / 3 : ℝ) • partialD (partialD (Z j) j) i) := by
    funext x
    simpa only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      radial_vectorLap_words hZ i x
  have hg (k : Axis) : ∀ n : ℕ, ContDiff ℝ n (spatialDerivative (Y k) w) := spatial_smooth (hY k) w
  have hs (k j i : Axis) (n : ℕ) : ContDiff ℝ n (partialD (partialD (Y k) j) i) :=
    partialD_smooth (m := n) (partialD_smooth (m := n+1) (hY k (n+2)) j) i
  let f (j : Axis) : Function3 := partialD (partialD (Y i) j) j +
    (1 / 3 : ℝ) • partialD (partialD (Y j) j) i
  have hfs (j : Axis) (n : ℕ) : ContDiff ℝ n (f j) :=
    (hs i j j n).add ((hs j j i n).const_smul (1 / 3 : ℝ))
  rw [he Y hY, he _ hg]
  change spatialDerivative (∑ j, f j) w = _
  rw [radial_word_sum Finset.univ (fun j _ => hfs j)]
  unfold f
  exact Finset.sum_congr rfl fun j _ => by
    have ha : ∀ n : ℕ, ContDiff ℝ n ((1 / 3 : ℝ) • partialD (partialD (Y j) j) i) :=
      fun n => (hs j j i n).const_smul (1 / 3 : ℝ)
    rw [radial_word_add (hs i j j) ha w,
      radial_word_scale, radial_word_partialD (fun n => partialD_smooth (hY i (n+1)) j),
      radial_word_partialD (hY i), radial_word_partialD (fun n => partialD_smooth (hY j (n+1)) j),
      radial_word_partialD (hY j)]

/-- The scalar elliptic gain at the top ordered derivative, using only
positive-order L² control up to the previous order. -/
theorem radial_scalar_top_word_price (s : ℕ) (f : Function3)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hbase : s = 0 → MemLp f 2 volume ∨ MemLp f 6 volume)
    (hlo : ∀ l : List Axis, 0 < l.length → l.length ≤ s+1 → MemLp (spatialDerivative f l) 2 volume)
    (hsource : ∀ l : List Axis, l.length = s → MemLp (spatialDerivative (grad2 f) l) 2 volume)
    (i j : Axis) (w : List Axis) (hw : w.length = s) :
    MemLp (spatialDerivative f (i :: j :: w)) 2 volume ∧
      lpNorm (spatialDerivative f (i :: j :: w)) 2 volume ≤
        lpNorm (spatialDerivative (grad2 f) w) 2 volume := by
  have hb : MemLp (spatialDerivative f w) 2 volume ∨ MemLp (spatialDerivative f w) 6 volume := by
    cases w with
    | nil => exact hbase (by simpa using hw.symm)
    | cons a l => exact Or.inl (hlo _ (by simp) (by omega))
  have hd (a : Axis) : MemLp (partialD (spatialDerivative f w) a) 2 volume :=
    hlo (a :: w) (by simp) (by simp [hw])
  have hs : MemLp (grad2 (spatialDerivative f w)) 2 volume :=
    radial_word_grad2 f hf w ▸ hsource w hw
  rw [radial_word_grad2 f hf w]
  exact radial_scalar_hessian_price _ (spatial_smooth hf w) hb hd hs i j

/-- The corresponding top-order estimate for the full longitudinal
operator on the three vector coordinates. -/
theorem radial_vector_top_word_price (s : ℕ) (Y : Vector3)
    (hY : ∀ k (n : ℕ), ContDiff ℝ n (Y k))
    (hbase : s = 0 → ∀ k, MemLp (Y k) 2 volume ∨ MemLp (Y k) 6 volume)
    (hlo : ∀ k (l : List Axis), 0 < l.length → l.length ≤ s+1 → MemLp (spatialDerivative (Y k) l) 2 volume)
    (hsource : ∀ k (l : List Axis), l.length = s → MemLp (spatialDerivative (vectorLap Y k) l) 2 volume)
    (i j k : Axis) (w : List Axis) (hw : w.length = s) :
    MemLp (spatialDerivative (Y k) (i :: j :: w)) 2 volume ∧
      lpNorm (spatialDerivative (Y k) (i :: j :: w)) 2 volume ≤
        ∑ a, lpNorm (spatialDerivative (vectorLap Y a) w) 2 volume := by
  have hb (a : Axis) :
      MemLp (spatialDerivative (Y a) w) 2 volume ∨ MemLp (spatialDerivative (Y a) w) 6 volume := by
    cases w with
    | nil => exact hbase (by simpa using hw.symm) a
    | cons b l => exact Or.inl (hlo a _ (by simp) (by omega))
  have hd (a b : Axis) : MemLp (partialD (spatialDerivative (Y a) w) b) 2 volume :=
    hlo a (b :: w) (by simp) (by simp [hw])
  have hs (a : Axis) : MemLp (vectorLap (fun k => spatialDerivative (Y k) w) a) 2 volume :=
    radial_word_vectorLap Y hY w a ▸ hsource a w hw
  simp_rw [radial_word_vectorLap Y hY w]
  exact radial_vector_hessian_price _ (fun a => spatial_smooth (hY a) w) hb hd hs i j k

end QG.Scalar.Geometry.Dirichlet
