import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumCommuted
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorPrincipalFree

/-! The projected native word differs from the six local principal
products by a common order-six physical remainder. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private radial_word_partialD from QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice

set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

/-- One of the six frozen products in a Cartesian tensor momentum word. -/
def radialTensorMomentumPrincipal (A : Canonical.BH.Continuation g J) (t : ℝ)
    (y : Amp) (l : List Axis) (b : Bool) (k : Axis) : Metric3 :=
  fun x => Matrix.of fun p q =>
    (if b then (A.a t).2.2 k x else radialPrincipalWeight A t x (tt k k) (some k)) *
      partialD (radialFreeTensorWord y l (if b then none else some k) (p,q)) k x

private def nativeWord (X : RadialTensorIndex → Function3) (l : List Axis) : Metric3 :=
  fun x => Matrix.of fun p q => spatialDerivative (X (p,q)) l x

/-- On actual selected rays, the physical screen of the complete native
tensor momentum variation satisfies the six-product equation. The
remainder bound is uniform on compact dates and all words through six;
the six principal products themselves are only required to be in L². -/
theorem radial_tensor_momentum_screened_price (hK : IsCompact K) (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ),
      ∃ (X : SelectedScalarDirection A K C → RadialTensorIndex → Function3)
        (hX : ∀ r a, SpatialLpJets 2 6 (X r a)),
      (∀ r p q x, HasDerivAt (fun s => units.kappa * (r.gen s x).momentum p q)
        (X r (p,q) x) 0) ∧
      ∀ (r : SelectedScalarDirection A K C) (l : List Axis) (hl : l.length ≤ 6),
        ∃ R : TensorL2, (∀ a : RadialTensorIndex, ‖R a‖ ≤ B * r.weight) ∧
          ∀ p q, ⇑(spatialTT.starProjection
            (spatialTensorL2 (nativeWord (X r) l) (fun p q => (hX r (p,q)).mem l hl)) (p,q))
            =ᵐ[volume] fun x => R (p,q) x +
              ∑ k, (radialTensorMomentumPrincipal A r.t r.w l true k x p q +
                radialTensorMomentumPrincipal A r.t r.w l false k x p q) := by
  choose B hB X hX using fun a : RadialTensorIndex =>
    SelectedScalarDirection.tensor_momentum_commuted_price (A := A) hK hC a.1 a.2
  obtain ⟨D, hD, hDall⟩ := radial_tensor_momentum_principal_commutators_on_compact A hK
  let U (r : SelectedScalarDirection A K C) (a : RadialTensorIndex) := X a r
  let F (r : SelectedScalarDirection A K C) (l : List Axis) (i : Bool × Axis) :=
    radialTensorMomentumPrincipal A r.t r.w l i.1 i.2
  have hCap (r : SelectedScalarDirection A K C) (l : List Axis) (hl : l.length ≤ 6)
      (i : Bool × Axis) :
      ∃ hF : ∀ p q, MemLp (fun x => F r l i x p q) 2 volume,
        ∀ a : RadialTensorIndex, ‖(spatialTT.starProjection (spatialTensorL2 (F r l i) hF) -
          spatialTensorL2 (F r l i) hF) a‖ ≤ (Fintype.card RadialTensorIndex : ℝ) * (D * (2 * r.weight)) := by
    rcases i with ⟨b,k⟩
    cases b
    · exact hDall r.t r.ht r.hw l hl k false
    · exact hDall r.t r.ht r.hw l hl k true
  choose hF hCom using hCap
  let E (r : SelectedScalarDirection A K C) (l : List Axis) : Metric3 :=
    fun x => Matrix.of fun p q => nativeWord (U r) l x p q - ∑ i, F r l i x p q
  have hE (r : SelectedScalarDirection A K C) (l : List Axis) (hl : l.length ≤ 6)
      (p q : Axis) :
      MemLp (fun x => E r l x p q) 2 volume ∧ lpNorm (fun x => E r l x p q) 2 volume ≤ B (p,q) * r.weight := by
    have h := (hX (p,q) r).2.2 l hl
    have hW (k : Axis) : ∀ n : ℕ, ContDiff ℝ n (partialD (position r.w (tt p q)) k) :=
      fun n => partialD_smooth (position_smooth_order r.hw _ (n+1)) k
    simpa only [E, nativeWord, U, F, Matrix.of_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, ← Finset.sum_add_distrib, add_comm,
      radialTensorMomentumPrincipal, radialFreeTensorWord, ite_true, Bool.false_eq_true,
      ite_false, tensorEntry, radial_word_partialD (velocity_smooth_order r.hw (tt p q)),
      radial_word_partialD (hW _),
      show ∀ k x, radialPrincipalWeight A r.t x (tt k k) (some k) =
        radialPrincipalWeight A r.t x (tt p q) (some k) from fun _ _ => rfl] using h
  have hN (r : SelectedScalarDirection A K C) (a : RadialTensorIndex) : SpatialLpJets 2 6 (U r a) := by
    rcases a with ⟨p,q⟩
    refine ⟨(hX (p,q) r).2.1, fun l hl => ?_⟩
    have h := (hE r l hl p q).1.add
      (memLp_finsetSum Finset.univ (fun i _ => hF r l hl i p q))
    refine h.ae_eq (.of_forall fun x => ?_)
    change nativeWord (U r) l x p q - (∑ i, F r l i x p q) +
      (∑ i, F r l i x p q) = _
    rw [sub_add_cancel]
    rfl
  let B₀ : ℝ := Real.sqrt (∑ a, B a ^ 2)
  let B₁ : ℝ := (Fintype.card RadialTensorIndex : ℝ) * (D * 2)
  refine ⟨B₀ + (Fintype.card (Bool × Axis) : ℝ) * B₁, by positivity, U, hN,
    fun r p q => (hX (p,q) r).1, fun r l hl => ?_⟩
  let N := spatialTensorL2 (nativeWord (U r) l) (fun p q => (hN r (p,q)).mem l hl)
  let L := spatialTensorL2 (E r l) (fun p q => (hE r l hl p q).1)
  let P (i : Bool × Axis) := spatialTensorL2 (F r l i) (hF r l hl i)
  let Q := spatialTT.starProjection L +
    ∑ i, (spatialTT.starProjection (P i) - P i)
  have hP (a : RadialTensorIndex) : (∑ i, P i : TensorL2) a = ∑ i, P i a :=
    map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : RadialTensorIndex => QG.Approximation.RealL2) a) P Finset.univ
  have hPe (p q : Axis) : ⇑((∑ i, P i : TensorL2) (p,q)) =ᵐ[volume]
      fun x => ∑ i, F r l i x p q := by
    rw [hP]
    filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ) (f := fun i => P i (p,q)),
      eventually_all.mpr (fun i => spatialTensorL2_ae (hF r l hl i) p q)] with x hx he
    rw [hx, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => he i)
  have hSplit : N = L + ∑ i, P i := by
    ext ⟨p,q⟩ : 1
    change N (p,q) = L (p,q) + (∑ i, P i : TensorL2) (p,q)
    apply Lp.ext
    filter_upwards [spatialTensorL2_ae (fun p q => (hN r (p,q)).mem l hl) p q,
      spatialTensorL2_ae (fun p q => (hE r l hl p q).1) p q, hPe p q,
      Lp.coeFn_add (L (p,q)) ((∑ i, P i : TensorL2) (p,q))] with x hn he hp ha
    rw [show N (p,q) x = _ from hn, ha, Pi.add_apply, show L (p,q) x = _ from he, hp]
    change _ = _ - (∑ i, F r l i x p q) + (∑ i, F r l i x p q)
    rw [sub_add_cancel]
    rfl
  have hAlg : spatialTT.starProjection N = Q + ∑ i, P i := by
    rw [hSplit, map_add, map_sum]
    simp only [Q, Finset.sum_sub_distrib]
    abel
  have hL : ‖L‖ ≤ B₀ * r.weight := by
    rw [PiLp.norm_eq_of_L2]
    calc
      _ ≤ Real.sqrt (∑ a, (B a * r.weight) ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        rintro ⟨p,q⟩ -
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact (Lp.norm_toLp _ (hE r l hl p q).1).trans_le (hE r l hl p q).2
      _ = _ := by
        dsimp only [B₀]
        simp only [mul_pow, ← Finset.sum_mul]
        rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _, Real.sqrt_sq r.weight_nonneg]
  refine ⟨Q, fun a => ?_, fun p q => ?_⟩
  · let Y (i : Bool × Axis) : TensorL2 := spatialTT.starProjection (P i) - P i
    change ‖spatialTT.starProjection L a + (∑ i, Y i : TensorL2) a‖ ≤ _
    rw [show (∑ i, Y i : TensorL2) a = ∑ i, Y i a from
      map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : RadialTensorIndex => QG.Approximation.RealL2) a) Y Finset.univ]
    have hTerm (i : Bool × Axis) : ‖Y i a‖ ≤ B₁ * r.weight :=
      (hCom r l hl i a).trans_eq (by dsimp only [B₁]; ring)
    calc
      _ ≤ ‖spatialTT.starProjection L a‖ + ∑ i, ‖Y i a‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ B₀ * r.weight + ∑ _ : Bool × Axis, B₁ * r.weight := by
        exact add_le_add ((PiLp.norm_apply_le _ _).trans
          ((spatialTT.norm_starProjection_apply_le L).trans hL))
          (Finset.sum_le_sum fun i _ => hTerm i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · change ⇑(spatialTT.starProjection N (p,q)) =ᵐ[volume] _
    rw [hAlg]
    change ⇑(Q (p,q) + (∑ i, P i : TensorL2) (p,q)) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_add (Q (p,q)) ((∑ i, P i : TensorL2) (p,q)), hPe p q]
      with x ha hp
    rw [ha, Pi.add_apply, hp, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]

end QG.Scalar.Geometry.Dirichlet
