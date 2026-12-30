import QG.Scalar.Geometry.ForwardRates.ForwardTensorWeakDerivative
import QG.Scalar.Geometry.ForwardRates.ForwardWordTime
import QG.Scalar.Geometry.Radial.Evolution.RadialForwardWeakSlope

/-! Tested temporal derivatives and local slope bounds for the commuted ADM tensor rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open private tested_tensor_time_derivative forward_position_gradient_spatialTT
  from QG.Scalar.Geometry.ForwardRates.ForwardTensorWeakDerivative
open private spatialTensorL2_norm_sq from QG.Scalar.Geometry.Radial.Evolution.RadialLongitudinalGradient
open private compact_tt_longitudinal_zero from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumReading

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private def tensorWord (l : List Axis) (A : Metric3) : Metric3 :=
  fun x => Matrix.of fun i j => spatialDerivative (fun z => A z i j) l x

private def tensorTestValues (q : TT) : Metric3 := fun x => Matrix.of fun i j => q.val i j x

private theorem tensor_pair_test_integrable {A : Metric3} (hA : ∀ i j, Continuous (fun x => A x i j))
    (q : TT) (hq : ∀ i j, HasCompactSupport ⇑(q.val i j)) :
    Integrable (fun x => dot3 (A x) (tensorTestValues q x)) := by
  simp only [dot3, tensorTestValues, Matrix.of_apply]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hA i j).mul (q.val i j).continuous).integrable_of_hasCompactSupport (hq i j).mul_left

private theorem tensor_pair_test_spatial_step {A : Metric3}
    (hA : ∀ i j, ContDiff ℝ 1 (fun x => A x i j)) (q : TT)
    (hq : ∀ i j, HasCompactSupport ⇑(q.val i j)) (k : Axis) :
    (∫ x, dot3 (tensorWord [k] A x) (tensorTestValues q x)) =
      -(∫ x, dot3 (A x) (tensorTestValues (ttD k q) x)) := by
  have h₁ (i j : Axis) : Integrable (fun x => partialD (fun z => A z i j) k x * q.val i j x) :=
    ((partialD_smooth (m := 0) (hA i j) k).continuous.mul (q.val i j).continuous).integrable_of_hasCompactSupport (hq i j).mul_left
  have h₂ (i j : Axis) : Integrable (fun x => A x i j * partialD (q.val i j) k x) :=
    ((hA i j).continuous.mul (partialD_smooth (m := 0) ((q.val i j).smooth 1) k).continuous).integrable_of_hasCompactSupport ((hq i j).fderiv_apply ℝ (axis k)).mul_left
  simp only [dot3, tensorWord, tensorTestValues, Matrix.of_apply, spatialDerivative,
    List.foldr_cons, List.foldr_nil, ttD, testD_apply]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h₁ i j)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h₂ i j)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h₁ i j), integral_finsetSum _ (fun j _ => h₂ i j),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    simpa only [mul_comm (A _ i j), mul_comm (partialD (fun z => A z i j) k _)] using
      classical_test_ibp (hA i j) ((q.val i j).smooth 2) (hq i j) k

private theorem tensor_word_equal_on_compact_tests {A B : Metric3}
    (hA : ∀ i j (n : ℕ), ContDiff ℝ n (fun x => A x i j))
    (hB : ∀ i j (n : ℕ), ContDiff ℝ n (fun x => B x i j))
    (hPair : ∀ q : TT, (∀ i j, HasCompactSupport ⇑(q.val i j)) →
      (∫ x, dot3 (A x) (tensorTestValues q x)) = ∫ x, dot3 (B x) (tensorTestValues q x))
    (l : List Axis) (q : TT) (hq : ∀ i j, HasCompactSupport ⇑(q.val i j)) :
    (∫ x, dot3 (tensorWord l A x) (tensorTestValues q x)) =
      ∫ x, dot3 (tensorWord l B x) (tensorTestValues q x) := by
  induction l generalizing q with
  | nil => exact hPair q hq
  | cons k l ih =>
    have hA' (i j : Axis) : ContDiff ℝ 1 (fun x => tensorWord l A x i j) :=
      spatial_smooth (hA i j) l 1
    have hB' (i j : Axis) : ContDiff ℝ 1 (fun x => tensorWord l B x i j) :=
      spatial_smooth (hB i j) l 1
    have hq' (i j : Axis) : HasCompactSupport ⇑((ttD k q).val i j) :=
      (hq i j).fderiv_apply ℝ (axis k)
    change (∫ x, dot3 (tensorWord [k] (tensorWord l A) x) (tensorTestValues q x)) =
      ∫ x, dot3 (tensorWord [k] (tensorWord l B) x) (tensorTestValues q x)
    rw [tensor_pair_test_spatial_step hA' q hq, tensor_pair_test_spatial_step hB' q hq,
      ih (ttD k q) hq']

private theorem spatialTT_tensor_word {A : Metric3} (hA : SpatialTT A)
    (hS : ∀ i j (n : ℕ), ContDiff ℝ n (fun x => A x i j))
    (l : List Axis) (hLp : ∀ p : List Axis, p.length ≤ l.length →
      ∀ i j, MemLp (fun x => tensorWord p A x i j) 2 volume) :
    SpatialTT (tensorWord l A) := by
  induction l with
  | nil => exact hA
  | cons k l ih =>
    have h := ih (fun p hp => hLp p (hp.trans (by simp)))
    have hSl (i j : Axis) (n : ℕ) : ContDiff ℝ n (fun x => tensorWord l A x i j) :=
      spatial_smooth (hS i j) l n
    refine ⟨fun i j => partialD_smooth (m := 1) (hSl i j 2) k, hLp _ le_rfl, ?_, ?_, ?_⟩
    · intro x
      exact Matrix.IsSymm.ext fun i j => congrFun (congrArg (fun f => partialD f k)
        (funext fun z => (h.symmetric z).apply i j)) x
    · intro x
      change (∑ i, partialD (fun z => tensorWord l A z i i) k x) = 0
      rw [← partialD_sum Finset.univ (fun i _ => (hSl i i 1).differentiable one_ne_zero x) k]
      have hz : (fun z => ∑ i, tensorWord l A z i i) = 0 := funext fun z => h.trace z
      rw [hz]
      simp [partialD]
    · intro j x
      change (∑ i, partialD (partialD (fun z => tensorWord l A z i j) k) i x) = 0
      simp_rw [show ∀ i, partialD (partialD (fun z => tensorWord l A z i j) k) i =
          partialD (partialD (fun z => tensorWord l A z i j) i) k from
        fun i => partialD_comm (hSl i j 2) k i]
      rw [← partialD_sum Finset.univ
        (fun i _ => ((partialD_smooth (m := 1) (hSl i j 2) i).differentiable one_ne_zero x)) k]
      have hz : (fun z => ∑ i, partialD (fun w => tensorWord l A w i j) i z) = 0 :=
        funext fun z => h.divergence j z
      rw [hz]
      simp [partialD]

private theorem forward_projected_tensor_word_slope {I K : Set ℝ} {t C : ℝ}
    (hI : IsOpen I) (hK : IsCompact K) (hConv : Convex ℝ K) (hKI : K ⊆ I) (ht : K ∈ 𝓝 t)
    {F D G : ℝ → Metric3}
    (hF : ∀ i j, ContDiffOn ℝ 1 (fun p : ℝ × Space3 => F p.1 p.2 i j) (I ×ˢ univ))
    (hDer : ∀ s ∈ I, ∀ x i j, HasDerivAt (fun r => F r x i j) (D s x i j) s)
    (hFs : ∀ s ∈ K, ∀ i j, Continuous (fun x => F s x i j))
    (hGs : ∀ s ∈ K, ∀ i j, Continuous (fun x => G s x i j))
    (hPair : ∀ s ∈ K, ∀ q : TT, (∀ i j, HasCompactSupport ⇑(q.val i j)) →
      (∫ x, dot3 (F s x) (tensorTestValues q x)) = ∫ x, dot3 (G s x) (tensorTestValues q x))
    (hC : 0 ≤ C)
    (hRate : ∀ s ∈ K, ∀ i j, MemLp (fun x => D s x i j) 2 volume ∧
      lpNorm (fun x => D s x i j) 2 volume ≤ C)
    (U : ℝ → TensorL2) (hU : ∀ s ∈ K, ∀ i j, ⇑(U s (i,j)) =ᵐ[volume] fun x => G s x i j)
    (hTT : ∀ s ∈ K, U s ∈ spatialTT) :
    RadialForwardWeakSlope U
      (spatialTT.starProjection (spatialTensorL2 (D t) (fun i j => (hRate t (mem_of_mem_nhds ht) i j).1))) t := by
  classical
  have htK := mem_of_mem_nhds ht
  let F₀ (s : ℝ) : Metric3 := fun x => F s x - F t x
  have hInc (s : ℝ) (hs : s ∈ K) (i j : Axis) :
      MemLp (fun x => F₀ s x i j) 2 volume ∧ lpNorm (fun x => F₀ s x i j) 2 volume ≤ C * |s-t| :=
    radial_slab_l2_increment_of_rate hI hConv hKI (F := fun s x => F s x i j)
      (D := fun s x => D s x i j) (hF i j) (fun s hs x => hDer s hs x i j)
      hC (fun s hs => hRate s hs i j) htK hs
  let V (s : ℝ) : TensorL2 := if hs : s ∈ K then spatialTensorL2 (F₀ s) (fun i j => (hInc s hs i j).1) else 0
  have hV (s : ℝ) (hs : s ∈ K) (i j : Axis) :
      ⇑(V s (i,j)) =ᵐ[volume] fun x => F₀ s x i j := by
    simpa only [V, dite_eq_left hs] using spatialTensorL2_ae (fun i j => (hInc s hs i j).1) i j
  have hProj (s : ℝ) (hs : s ∈ K) : spatialTT.starProjection (V s) = U s - U t := by
    have hRep (i j : Axis) : ⇑((U s - U t) (i,j)) =ᵐ[volume] (fun x => (G s x - G t x) i j) := by
      rw [PiLp.sub_apply]
      exact (Lp.coeFn_sub (U s (i,j)) (U t (i,j))).trans ((hU s hs i j).sub (hU t htK i j))
    have hMem (i j : Axis) : MemLp (fun x => (G s x - G t x) i j) 2 volume :=
      (memLp_congr_ae (hRep i j)).mp (Lp.memLp ((U s - U t) (i,j)))
    have hRep' : U s - U t = spatialTensorL2 (fun x => G s x - G t x) hMem := by
      apply PiLp.ext
      rintro ⟨i,j⟩
      exact Lp.ext ((hRep i j).trans (spatialTensorL2_ae hMem i j).symm)
    rw [← Submodule.starProjection_eq_self_iff.mpr (spatialTT.sub_mem (hTT s hs) (hTT t htK))]
    apply projectTT_eq_of_compact_tests
    intro q hq
    rw [show V s = spatialTensorL2 (F₀ s) (fun i j => (hInc s hs i j).1) from dite_eq_left hs, hRep',
      spatialTensorL2_inner (fun i j => (hInc s hs i j).1) q, spatialTensorL2_inner hMem q]
    change (∫ x, dot3 (F s x - F t x) (tensorTestValues q x)) =
      ∫ x, dot3 (G s x - G t x) (tensorTestValues q x)
    simp_rw [QG.Geometry.dot3_sub_left]
    rw [integral_sub (tensor_pair_test_integrable (hFs s hs) q hq)
      (tensor_pair_test_integrable (hFs t htK) q hq),
      integral_sub (tensor_pair_test_integrable (hGs s hs) q hq)
      (tensor_pair_test_integrable (hGs t htK) q hq), hPair s hs q hq, hPair t htK q hq]
  refine ⟨fun L => ?_, ⟨3*C, by positivity, ?_⟩⟩
  · have hF₀ (i j : Axis) : ContDiffOn ℝ 1 (fun p : ℝ × Space3 => F₀ p.1 p.2 i j) (I ×ˢ univ) := by
      have hSpatial : ContDiff ℝ 1 (fun x => F t x i j) := by
        apply contDiffOn_univ.mp
        exact (hF i j).comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun x _ => ⟨hKI htK, mem_univ x⟩)
      exact (hF i j).sub (hSpatial.comp contDiff_snd).contDiffOn
    have hD₀ (s : ℝ) (hs : s ∈ I) (x : Space3) (i j : Axis) :
        HasDerivAt (fun r => F₀ r x i j) (D s x i j) s := (hDer s hs x i j).sub_const _
    have hd := tested_tensor_time_derivative hI hK hConv hKI ht hF₀ hD₀ hC hRate V hV
      (L ∘L spatialTT.starProjection)
    refine (hd.add_const (L (U t))).congr_of_eventuallyEq ?_
    filter_upwards [ht] with s hs
    change L (U s) = L (spatialTT.starProjection (V s)) + L (U t)
    rw [hProj s hs, ← map_add, sub_add_cancel]
  · filter_upwards [nhdsWithin_le_nhds ht, self_mem_nhdsWithin (s := ({t}ᶜ : Set ℝ))] with s hs hn
    have hNe : s-t ≠ 0 := sub_ne_zero.mpr hn
    have hNorm : ‖V s‖ ≤ 3 * (C * |s-t|) := by
      have hv : V s = spatialTensorL2 (F₀ s) (fun i j => (hInc s hs i j).1) := dite_eq_left hs
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [hv, spatialTensorL2_norm_sq]
      calc
        _ ≤ ∑ _i : Axis, ∑ _j : Axis, (C * |s-t|) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ lpNorm_nonneg (hInc s hs i j).2 _
        _ = _ := by simp [Fintype.card_fin]; ring
    rw [slope_def_module, ← hProj s hs, norm_smul, Real.norm_eq_abs, abs_inv]
    calc
      _ ≤ |s-t|⁻¹ * (3 * (C * |s-t|)) := mul_le_mul_of_nonneg_left
        ((spatialTT.norm_starProjection_apply_le (V s)).trans hNorm) (inv_nonneg.mpr (abs_nonneg _))
      _ = 3*C := by field_simp


open private spatialDifferentialWord_const_smul from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

private theorem forward_word_scale (r : ℝ) (f : Function3) (l : List Axis) :
    spatialDerivative (fun x => r * f x) l = fun x => r * spatialDerivative f l x := by
  change spatialDerivative (r • f) l = r • spatialDerivative f l
  simpa only [spatialDifferentialWord_real] using spatialDifferentialWord_const_smul (f := f) r l

private theorem forward_tensor_word_of_base {I K : Set ℝ} {t C : ℝ}
    (hI : IsOpen I) (hK : IsCompact K) (hConv : Convex ℝ K) (hKI : K ⊆ I) (ht : K ∈ 𝓝 t)
    {F E G : ℝ → Metric3}
    (hF : ∀ i j (n : ℕ), ContDiffOn ℝ n (fun p : ℝ × Space3 => F p.1 p.2 i j) (I ×ˢ univ))
    (hDer : ∀ s ∈ I, ∀ x i j, HasDerivAt (fun r => F r x i j) (E s x i j) s)
    (hG : ∀ s ∈ K, SpatialTT (G s))
    (hGs : ∀ s ∈ K, ∀ i j (n : ℕ), ContDiff ℝ n (fun x => G s x i j))
    (hPair : ∀ s ∈ K, ∀ q : TT, (∀ i j, HasCompactSupport ⇑(q.val i j)) →
      (∫ x, dot3 (F s x) (tensorTestValues q x)) = ∫ x, dot3 (G s x) (tensorTestValues q x))
    (l : List Axis)
    (hLp : ∀ s ∈ K, ∀ w : List Axis, w.length ≤ l.length →
      ∀ i j, MemLp (fun x => tensorWord w (G s) x i j) 2 volume)
    (hC : 0 ≤ C)
    (hRate : ∀ s ∈ K, ∀ i j, MemLp (fun x => tensorWord l (E s) x i j) 2 volume ∧
      lpNorm (fun x => tensorWord l (E s) x i j) 2 volume ≤ C)
    (U : ℝ → TensorL2)
    (hU : ∀ s ∈ K, ∀ i j, ⇑(U s (i,j)) =ᵐ[volume] fun x => tensorWord l (G s) x i j) :
    RadialForwardWeakSlope U (spatialTT.starProjection
      (spatialTensorL2 (tensorWord l (E t)) (fun i j => (hRate t (mem_of_mem_nhds ht) i j).1))) t := by
  have hFs (s : ℝ) (hs : s ∈ K) (i j : Axis) (n : ℕ) : ContDiff ℝ n (fun x => F s x i j) := by
    apply contDiffOn_univ.mp
    exact (hF i j n).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨hKI hs, mem_univ x⟩)
  refine forward_projected_tensor_word_slope hI hK hConv hKI ht
    (F := fun s => tensorWord l (F s)) (G := fun s => tensorWord l (G s))
    (fun i j => forward_spatial_word_joint hI (hF i j) l 1)
    (fun s hs x i j => forward_spatial_word_time_derivative hI (hF i j) hs
      (fun x => hDer s hs x i j) l x)
    (fun s hs i j => (spatial_smooth (hFs s hs i j) l 0).continuous)
    (fun s hs i j => (spatial_smooth (hGs s hs i j) l 0).continuous)
    (fun s hs => tensor_word_equal_on_compact_tests (hFs s hs) (hGs s hs) (hPair s hs) l)
    hC hRate U hU ?_
  intro s hs
  have H := spatialTT_tensor_word (hG s hs) (hGs s hs) l (hLp s hs)
  have he : U s = spatialTensorL2 _ H.squareIntegrable := by
    apply PiLp.ext
    rintro ⟨i,j⟩
    exact Lp.ext ((hU s hs i j).trans (spatialTensorL2_ae H.squareIntegrable i j).symm)
  rw [he]
  exact spatialTensorL2_weakTT H

private theorem forward_auxiliary_joint {I : Set ℝ}
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    (q : AuxiliarySlot) (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × Space3 => auxiliarySlot (solve p.1 (f p.1)) q p.2) (I ×ˢ univ) := by
  obtain ⟨i,hi⟩ := coordinateSlot_surjective q
  simpa only [← auxiliarySlot_coordinateSlot, hi] using (hSlab.1 n).2.1 i.val

private theorem forward_native_momentum_joint {I : Set ℝ} (hI : IsOpen I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    (i j : Axis) (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × Space3 => spatialMomentum units (f p.1)
      (solve p.1 (f p.1)) p.2 i j) (I ×ˢ univ) := by
  let Y (s : ℝ) := (solve s (f s)).1.2
  have hY (j : Axis) : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1)
      (fun p : ℝ × Space3 => Y p.1 j p.2) (I ×ˢ univ) := by
    have h := forward_auxiliary_joint hSlab (false, some j) (n+1)
    change ContDiffOn ℝ ((n+1 : ℕ) : WithTop ℕ∞) (fun p : ℝ × Space3 => Y p.1 j p.2)
      (I ×ˢ univ) at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hD (i j : Axis) : ContDiffOn ℝ n
      (fun p : ℝ × Space3 => partialD (Y p.1 j) i p.2) (I ×ˢ univ) :=
    contDiffOn_partialD_of_joint hI (hY j) i
  have hV := ((hSlab.1 n).2.2 (tt i j)).2
  simpa only [spatialMomentum, Matrix.of_apply] using
    (((hV.div_const units.kappa).add (hD j i)).add (hD i j)).sub
      (contDiffOn_const.mul (ContDiffOn.sum (s := Finset.univ) fun k _ => hD k k))

private theorem forward_native_metric_joint {I : Set ℝ}
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    (i j : Axis) (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × Space3 => spatialMetric units (f p.1)
      (solve p.1 (f p.1)) p.2 i j) (I ×ˢ univ) := by
  have hA : ContDiffOn ℝ n (fun p : ℝ × Space3 => (solve p.1 (f p.1)).1.1 p.2)
      (I ×ˢ univ) := forward_auxiliary_joint hSlab (false, none) n
  have hPos := ((hSlab.1 n).2.2 (tt i j)).1
  simpa only [spatialMetric, Matrix.of_apply] using
    (((contDiffOn_const.add hA).mul contDiffOn_const).add (contDiffOn_const.mul hPos))

private theorem forward_native_momentum_pair {I : Set ℝ}
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {s : ℝ} (hs : s ∈ I) (q : TT) (hq : ∀ i j, HasCompactSupport ⇑(q.val i j)) :
    (∫ x, dot3 (units.kappa • spatialMomentum units (f s) (solve s (f s)) x)
      (tensorTestValues q x)) = ∫ x, dot3 (Matrix.of fun i j => velocity (f s) (tt i j) x)
      (tensorTestValues q x) := by
  let a := solve s (f s)
  let Y := a.1.2
  let G : Metric3 := fun x => Matrix.of fun i j => velocity (f s) (tt i j) x
  let YL : Metric3 := fun x => Matrix.of fun i j => longitudinal Y i j x
  have hy := (hSlab.2 s hs).1.1
  have hY (i : Axis) := ((hSlab.2 s hs).2.1.regular (Y i) (auxiliarySlot_mem a (false,some i))).1
  have he (x : Space3) : units.kappa • spatialMomentum units (f s) a x = G x + units.kappa • YL x := by
    ext i j
    simp only [spatialMomentum, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, G,
      YL, longitudinal, divergence, Y, smul_eq_mul]
    field_simp [(kappa_pos units).ne']
    ring
  have hYc (i j : Axis) : Continuous (fun x => YL x i j) := by
    exact (((partialD_smooth (m := 0) (hY j 1) i).continuous.add
      (partialD_smooth (m := 0) (hY i 1) j).continuous).sub
      ((divergence_smooth (fun k => hY k 2)).continuous.const_mul _))
  have hz : (∫ x, dot3 (YL x) (tensorTestValues q x)) = 0 := by
    simpa only [dot3, tensorTestValues, YL, Matrix.of_apply, mul_comm (longitudinal Y _ _ _)] using
      compact_tt_longitudinal_zero q hq (fun i => hY i 2)
  change (∫ x, dot3 (units.kappa • spatialMomentum units (f s) a x) (tensorTestValues q x)) = _
  simp_rw [he, QG.Geometry.dot3_add_left, QG.Geometry.dot3_scale]
  rw [integral_add
    (tensor_pair_test_integrable (A := G) (fun i j => (velocity_smooth_order hy (tt i j) 1).continuous) q hq)
    ((tensor_pair_test_integrable hYc q hq).const_mul _), integral_const_mul, hz, mul_zero, add_zero]

private theorem forward_native_gradient_pair {I : Set ℝ}
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {s : ℝ} (hs : s ∈ I) (k : Axis) (q : TT) :
    (∫ x, dot3 (Matrix.of fun i j => units.kappa⁻¹ *
      partialD (fun z => spatialMetric units (f s) (solve s (f s)) z i j) k x)
      (tensorTestValues q x)) = ∫ x, dot3 (Matrix.of fun i j =>
        partialD (position (f s) (tt i j)) k x) (tensorTestValues q x) := by
  let a := solve s (f s)
  let b := a.1.1
  let G : Metric3 := fun x => Matrix.of fun i j => partialD (position (f s) (tt i j)) k x
  have hb := ((hSlab.2 s hs).2.1.regular b (auxiliarySlot_mem a (false,none))).1
  have hy := (hSlab.2 s hs).1.1
  have he (x : Space3) : (Matrix.of fun i j => units.kappa⁻¹ *
      partialD (fun z => spatialMetric units (f s) a z i j) k x) =
      G x + (units.kappa⁻¹ * partialD b k x) • (1 : Mat3) := by
    ext i j
    let Q := position (f s) (tt i j)
    have h₁ := (hb 1).differentiable one_ne_zero x
    have h₂ := (position_smooth_order hy (tt i j) 1).differentiable one_ne_zero x
    have e : (fun z => spatialMetric units (f s) a z i j) =
        (fun z => (1 + b z) * kr i j) + (fun z => units.kappa * Q z) := rfl
    rw [Matrix.of_apply, e]
    simp only [G, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, Q,
      partialD, fderiv_add ((h₁.const_add 1).mul_const _) (h₂.const_mul _),
      fderiv_mul_const (h₁.const_add 1), fderiv_const_mul h₂, fderiv_const_add,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [mul_add, ← mul_assoc units.kappa⁻¹ units.kappa, inv_mul_cancel₀ (kappa_pos units).ne', one_mul]
    simp only [kr]
    ring
  have hz (x : Space3) : (tensorTestValues q x).trace = 0 := by
    change ∑ i, q.val i i x = 0
    simpa only [_root_.sum_apply, FunLike.coe_zero, Pi.zero_apply] using
      congrArg (fun f : Test => f x) (tt_trace q)
  change (∫ x, dot3 (Matrix.of fun i j => units.kappa⁻¹ *
    partialD (fun z => spatialMetric units (f s) a z i j) k x) (tensorTestValues q x)) = _
  simp_rw [he, QG.Geometry.dot3_add_left, QG.Geometry.dot3_scale, QG.Geometry.dot3_comm 1,
    Hamiltonian.trace_pair, hz, mul_zero, add_zero]
  rfl

/-- The native, energy-normalized ADM momentum word before transverse-traceless projection. -/
def forwardNativeMomentumWord (f : ℝ → Amp) (solve : Solver) (s : ℝ) (l : List Axis) : Metric3 :=
  fun x => Matrix.of fun i j => units.kappa * spatialDerivative (forwardTensorMomentumRate f solve s i j) l x

/-- The native, energy-normalized ADM configuration-gradient word before TT projection. -/
def forwardNativeMetricWord (f : ℝ → Amp) (solve : Solver) (s : ℝ) (k : Axis) (l : List Axis) : Metric3 :=
  fun x => Matrix.of fun i j => units.kappa⁻¹ * spatialDerivative (partialD
    (fun z => (Hamiltonian.generator units (Energy.data (f s)) (Energy.potentials (solve s (f s)))
      (1 + (solve s (f s)).2.1) (solve s (f s)).2.2 z).metric i j) k) l x

/-- An ordered tensor momentum row has the tested time derivative of the
same projected ADM word and a local slope bound in spatial Lebesgue L². -/
theorem radial_forward_slab_tensor_momentum_word_slope
    {I K : Set ℝ} (hI : IsOpen I) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hKI : K ⊆ I) {t C : ℝ} (ht : K ∈ 𝓝 t)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    (l : List Axis) (hl : l.length ≤ 3) (hC : 0 ≤ C)
    (hBound : ∀ s ∈ K, ∀ i j, MemLp (fun x => forwardNativeMomentumWord f solve s l x i j) 2 volume ∧
      lpNorm (fun x => forwardNativeMomentumWord f solve s l x i j) 2 volume ≤ C)
    (U : ℝ → TensorL2)
    (hU : ∀ s ∈ K, ∀ i j, ⇑(U s (i,j)) =ᵐ[volume] spatialDerivative (velocity (f s) (tt i j)) l) :
    RadialForwardWeakSlope U (spatialTT.starProjection
      (spatialTensorL2 (forwardNativeMomentumWord f solve t l)
        (fun i j => (hBound t (mem_of_mem_nhds ht) i j).1))) t := by
  let F (s : ℝ) : Metric3 := fun x => units.kappa • spatialMomentum units (f s) (solve s (f s)) x
  let E (s : ℝ) : Metric3 := fun x => Matrix.of fun i j =>
    units.kappa * forwardTensorMomentumRate f solve s i j x
  let G (s : ℝ) : Metric3 := fun x => Matrix.of fun i j => velocity (f s) (tt i j) x
  have hE (s : ℝ) : tensorWord l (E s) = forwardNativeMomentumWord f solve s l := by
    funext x
    ext i j
    exact congrFun (forward_word_scale units.kappa (forwardTensorMomentumRate f solve s i j) l) x
  have hBound' (s : ℝ) (hs : s ∈ K) (i j : Axis) :
      MemLp (fun x => tensorWord l (E s) x i j) 2 volume ∧
      lpNorm (fun x => tensorWord l (E s) x i j) 2 volume ≤ C := by rw [hE]; exact hBound s hs i j
  have hy (s : ℝ) (hs : s ∈ K) := (hSlab.2 s (hKI hs)).1.1
  have hG (s : ℝ) (hs : s ∈ K) : SpatialTT (G s) := by
    simpa only [one_mul] using velocity_spatialTT (hy s hs) 1
  have h := forward_tensor_word_of_base hI hK hConv hKI ht (F := F) (E := E) (G := G)
    (fun i j n => contDiffOn_const.mul (forward_native_momentum_joint hI hSlab i j n))
    (fun s hs x i j => by
      simpa only [F, E, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, forwardTensorMomentumRate,
        Energy.momentum_data] using
        (((hSlab.2 s hs).2.2.2 x).1.1 i j).2.const_mul units.kappa)
    hG (fun s hs i j => velocity_smooth_order (hy s hs) (tt i j))
    (fun s hs => forward_native_momentum_pair hSlab (hKI hs)) l
    (fun s hs w hw i j => (radial_velocity_word_l2 (m := 3) w (hw.trans hl) (hy s hs) (tt i j)).1)
    hC hBound' U hU
  simpa only [hE] using h

/-- An ordered tensor configuration-gradient row has the tested time derivative
of the same projected ADM word and a local slope bound in spatial Lebesgue L². -/
theorem radial_forward_slab_tensor_metric_word_slope
    {I K : Set ℝ} (hI : IsOpen I) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hKI : K ⊆ I) {t C : ℝ} (ht : K ∈ 𝓝 t)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    (k : Axis) (l : List Axis) (hl : l.length ≤ 3) (hC : 0 ≤ C)
    (hBound : ∀ s ∈ K, ∀ i j, MemLp (fun x => forwardNativeMetricWord f solve s k l x i j) 2 volume ∧
      lpNorm (fun x => forwardNativeMetricWord f solve s k l x i j) 2 volume ≤ C)
    (U : ℝ → TensorL2)
    (hU : ∀ s ∈ K, ∀ i j, ⇑(U s (i,j)) =ᵐ[volume]
      spatialDerivative (partialD (position (f s) (tt i j)) k) l) :
    RadialForwardWeakSlope U (spatialTT.starProjection
      (spatialTensorL2 (forwardNativeMetricWord f solve t k l)
        (fun i j => (hBound t (mem_of_mem_nhds ht) i j).1))) t := by
  let H (s : ℝ) := spatialMetric units (f s) (solve s (f s))
  let R (s : ℝ) : Metric3 := fun x =>
    (Hamiltonian.generator units (Energy.data (f s)) (Energy.potentials (solve s (f s)))
      (1 + (solve s (f s)).2.1) (solve s (f s)).2.2 x).metric
  let F (s : ℝ) : Metric3 := fun x => Matrix.of fun i j =>
    units.kappa⁻¹ * partialD (fun z => H s z i j) k x
  let E (s : ℝ) : Metric3 := fun x => Matrix.of fun i j =>
    units.kappa⁻¹ * partialD (fun z => R s z i j) k x
  let G (s : ℝ) : Metric3 := fun x => Matrix.of fun i j => partialD (position (f s) (tt i j)) k x
  have hE (s : ℝ) : tensorWord l (E s) = forwardNativeMetricWord f solve s k l := by
    funext x
    ext i j
    exact congrFun (forward_word_scale units.kappa⁻¹ (partialD (fun z => R s z i j) k) l) x
  have hBound' (s : ℝ) (hs : s ∈ K) (i j : Axis) :
      MemLp (fun x => tensorWord l (E s) x i j) 2 volume ∧
      lpNorm (fun x => tensorWord l (E s) x i j) 2 volume ≤ C := by rw [hE]; exact hBound s hs i j
  have hHJ (i j : Axis) (n : ℕ) :
      ContDiffOn ℝ n (fun p : ℝ × Space3 => H p.1 p.2 i j) (I ×ˢ univ) :=
    forward_native_metric_joint hSlab i j n
  have hF (i j : Axis) (n : ℕ) :
      ContDiffOn ℝ n (fun p : ℝ × Space3 => F p.1 p.2 i j) (I ×ˢ univ) :=
    contDiffOn_const.mul (forward_spatial_word_joint hI (hHJ i j) [k] n)
  have hD (s : ℝ) (hs : s ∈ I) (x : Space3) (i j : Axis) :
      HasDerivAt (fun r => F r x i j) (E s x i j) s := by
    have he (z : Space3) : HasDerivAt (fun r => H r z i j) (R s z i j) s :=
      (((hSlab.2 s hs).2.2.2 z).1.1 i j).1
    exact (forward_spatial_word_time_derivative hI (hHJ i j) hs he [k] x).const_mul units.kappa⁻¹
  have hy (s : ℝ) (hs : s ∈ K) := (hSlab.2 s (hKI hs)).1.1
  have h := forward_tensor_word_of_base hI hK hConv hKI ht (F := F) (E := E) (G := G)
    hF hD (fun s hs => forward_position_gradient_spatialTT (hy s hs) k)
    (fun s hs i j n => partialD_smooth (position_smooth_order (hy s hs) (tt i j) (n+1)) k)
    (fun s hs q _ => forward_native_gradient_pair hSlab (hKI hs) k q) l
    (fun s hs w hw i j => by
      change MemLp (spatialDerivative (partialD (position (f s) (tt i j)) k) w) 2 volume
      rw [show spatialDerivative (partialD (position (f s) (tt i j)) k) w =
          spatialDerivative (position (f s) (tt i j)) (w ++ [k]) by
        simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]]
      exact (radial_position_word_l2 (m := 3) (w ++ [k]) (by simp)
        (by simp only [List.length_append, List.length_singleton]; omega) (hy s hs) (tt i j)).1)
    hC hBound' U hU
  simpa only [hE] using h

end QG.Scalar.Geometry.Dirichlet
