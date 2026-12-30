import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMesh
import QG.Spectral.Calculus
import QG.Spectral.Continuous

/-! Scalar approximation of actual spectral multipliers on a compressed price mesh. -/

noncomputable section

open Filter MeasureTheory
open QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PrivateMeshMoments

open PrivateMesh
open private boundedAdd boundedSmul boundedSub bbSub from QG.Spectral.Continuous

variable {H : Hilbert} {c : Constants} {radius : Radius} {x : Realized c} {d : ℕ}

private theorem bounded_sum (S : Spectrum H) {ι : Type} (I : Finset ι)
    (g : ι → ℝ → ℂ) (hg : ∀ i, IsBoundedBorel (g i)) (z : H.E) :
    IsBoundedBorel (∑ i ∈ I, g i) ∧
      S.bounded (∑ i ∈ I, g i) z = ∑ i ∈ I, S.bounded (g i) z := by
  induction I using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h0 : IsBoundedBorel (0 : ℝ → ℂ) := bbConst 0
      refine ⟨h0, graphUnique (graphBounded S h0 z) ?_⟩
      exact (graphZero S h0.1).mpr EventuallyEq.rfl
  | insert i I hi hI =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact ⟨bbAdd (hg i) hI.1, (boundedAdd S (hg i) hI.1 z).trans (congrArg (_ + ·) hI.2)⟩

/-- The actual multiplier of the centered square of the spectral variable. -/
def centeredSecond (β : ℝ) (S : Spectrum H) : PartialOp H :=
  S.mult fun e => (((e - β) ^ 2 : ℝ) : ℂ)

/-- An observable that is Lipschitz on the price band has nearly scalar matrix
elements on any common scalar compression of the mesh projections. The graph
assertion includes the domain of the original multiplier. -/
theorem lipschitz_compression (p : Body.Calibration radius) (x : Realized c)
    {a : ℝ} (ha : 0 < a) (V : Iso (Dits d) x.H)
    (hband : ∀ u, (spectrum p x a).P (Set.Icc 0 (4 * a)) (V u) = V u)
    (μ : MeshIndex a → ℝ)
    (hscalar : ∀ i (v u : (Dits d).E),
      ⟪V v, projection p x a i (V u)⟫_ℂ = (μ i : ℂ) * ⟪v, u⟫_ℂ)
    {f : ℝ → ℝ} (hf : Measurable f) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s ∈ Set.Icc (0 : ℝ) (4 * a), ∀ t ∈ Set.Icc (0 : ℝ) (4 * a),
      |f s - f t| ≤ L * |s - t|) :
    ∃ m : ℝ, ∀ u : (Dits d).E, ∃ y : x.H.E,
      Graph ((spectrum p x a).mult fun e => (f e : ℂ)) (V u) y ∧
        ∀ v : (Dits d).E, ‖⟪V v, y⟫_ℂ - (m : ℂ) * ⟪v, u⟫_ℂ‖ ≤
          (L * Real.exp (-a)) * (‖u‖ * ‖v‖) := by
  let S := spectrum p x a
  let J : Set ℝ := Set.Icc 0 (4 * a)
  let clipped : ℝ → ℂ := J.indicator fun e => (f e : ℂ)
  let sample (i : MeshIndex a) : ℝ := (cell_nonempty ha i).choose
  have hsample (i : MeshIndex a) : sample i ∈ cell a i :=
    (cell_nonempty ha i).choose_spec
  let value : MeshIndex a → ℝ
    | none => 0
    | some i => f (sample (some i))
  let piece (i : MeshIndex a) : ℝ → ℂ := (value i : ℂ) • ind (cell a i)
  let step : ℝ → ℂ := ∑ i, piece i
  have hpiece (i : MeshIndex a) : IsBoundedBorel (piece i) :=
    bbSmul _ (indBB (cell_measurable a i))
  have hstep : IsBoundedBorel step := (bounded_sum S Finset.univ piece hpiece 0).1
  have hfc : Measurable (fun e => (f e : ℂ)) := Complex.continuous_ofReal.measurable.comp hf
  have hJ : MeasurableSet J := measurableSet_Icc
  have hclip : IsBoundedBorel clipped := by
    refine ⟨hfc.indicator hJ, 4 * a * L + |f 0|, fun e => ?_⟩
    have h0 : (0 : ℝ) ∈ J := ⟨le_rfl, by positivity⟩
    by_cases he : e ∈ J
    · dsimp only [clipped]
      rw [Set.indicator_of_mem he, Complex.norm_real, Real.norm_eq_abs]
      have htriangle := abs_add_le (f e - f 0) (f 0)
      rw [sub_add_cancel] at htriangle
      refine htriangle.trans (add_le_add ((hlip e he 0 h0).trans ?_) le_rfl)
      rw [sub_zero, abs_of_nonneg he.1, mul_comm (4 * a) L]
      exact mul_le_mul_of_nonneg_left he.2 hL
    · dsimp only [clipped]
      rw [Set.indicator_of_notMem he, norm_zero]
      positivity
  have herr (e : ℝ) : ‖(clipped - step) e‖ ≤ L * Real.exp (-a) := by
    obtain ⟨i, hi, hu⟩ := existsUnique_cell a e
    have hval : step e = (value i : ℂ) := by
      dsimp only [step]
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp only [piece, Pi.smul_apply, ind, Set.indicator_of_mem hi, Pi.one_apply,
          smul_eq_mul, mul_one]
      · intro j _ hj
        have hnot : e ∉ cell a j := fun hj' => hj (hu j hj')
        simp only [piece, Pi.smul_apply, ind, Set.indicator_of_notMem hnot, smul_zero]
      · simp
    change ‖clipped e - step e‖ ≤ _
    rw [hval]
    cases i with
    | none =>
        have he : e ∉ J := hi
        dsimp only [clipped]
        rw [Set.indicator_of_notMem he]
        change ‖(0 : ℂ) - (0 : ℂ)‖ ≤ _
        rw [sub_zero, norm_zero]
        positivity
    | some j =>
        have he : e ∈ J := hi.1
        have hs : sample (some j) ∈ J := (hsample (some j)).1
        dsimp only [clipped]
        rw [Set.indicator_of_mem he]
        change ‖(f e : ℂ) - (f (sample (some j)) : ℂ)‖ ≤ _
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (hlip e he _ hs).trans
          (mul_le_mul_of_nonneg_left (cell_width a j hi (hsample (some j))) hL)
  let m : ℝ := ∑ i, value i * μ i
  refine ⟨m, fun u => ⟨S.bounded clipped (V u), ?_, fun v => ?_⟩⟩
  · have hsupport : ∀ᵐ e ∂S.law (V u), e ∈ J := by
      rw [← hband u, projLaw S hJ]
      exact ae_restrict_mem hJ
    have heq : (fun e => (f e : ℂ)) =ᵐ[S.law (V u)] clipped :=
      hsupport.mono fun e he => (Set.indicator_of_mem he (fun t => (f t : ℂ))).symm
    exact (graphCongr S hfc hclip.1 heq).mpr (graphBounded S hclip (V u))
  · have hinner : ⟪V v, S.bounded step (V u)⟫_ℂ = (m : ℂ) * ⟪v, u⟫_ℂ := by
      dsimp only [step, m]
      rw [(bounded_sum S Finset.univ piece hpiece (V u)).2, inner_sum, Complex.ofReal_sum,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [piece]
      rw [boundedSmul S _ (indBB (cell_measurable a i)),
        boundedInd S (cell_measurable a i), inner_smul_right, Complex.ofReal_mul]
      change (value i : ℂ) * ⟪V v, projection p x a i (V u)⟫_ℂ = _
      rw [hscalar, mul_assoc]
    have hn : ‖S.bounded (clipped - step)‖ ≤ L * Real.exp (-a) :=
      boundedNorm S (bbSub hclip hstep) (by positivity) herr
    rw [← hinner, ← inner_sub_right, ← boundedSub S hclip hstep]
    calc
      _ ≤ ‖V v‖ * ‖S.bounded (clipped - step) (V u)‖ := norm_inner_le_norm _ _
      _ ≤ ‖V v‖ * ((L * Real.exp (-a)) * ‖V u‖) :=
        mul_le_mul_of_nonneg_left
          (((S.bounded (clipped - step)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by rw [V.norm_map, V.norm_map]; ring

/-- The first moment of the actual hard filling-price operator. -/
theorem first_moment (p : Body.Calibration radius) (x : Realized c)
    {a : ℝ} (ha : 0 < a) (V : Iso (Dits d) x.H)
    (hband : ∀ u, (spectrum p x a).P (Set.Icc 0 (4 * a)) (V u) = V u)
    (μ : MeshIndex a → ℝ)
    (hscalar : ∀ i (v u : (Dits d).E),
      ⟪V v, projection p x a i (V u)⟫_ℂ = (μ i : ℂ) * ⟪v, u⟫_ℂ) :
    ∃ m : ℝ, ∀ u : (Dits d).E, ∃ y : x.H.E,
      Graph (spectrum p x a).operator (V u) y ∧
        ∀ v : (Dits d).E, ‖⟪V v, y⟫_ℂ - (m : ℂ) * ⟪v, u⟫_ℂ‖ ≤
          Real.exp (-a) * (‖u‖ * ‖v‖) := by
  simpa only [id_eq, Spectrum.operator, one_mul] using
    lipschitz_compression p x ha V hband μ hscalar (f := id) measurable_id zero_le_one
      (fun _ _ _ _ => by rw [id_eq, id_eq, one_mul])

/-- The centered second moment of the actual hard filling-price operator. -/
theorem centered_second_moment (p : Body.Calibration radius) (x : Realized c)
    {a : ℝ} (ha : 0 < a) (V : Iso (Dits d) x.H)
    (hband : ∀ u, (spectrum p x a).P (Set.Icc 0 (4 * a)) (V u) = V u)
    (μ : MeshIndex a → ℝ)
    (hscalar : ∀ i (v u : (Dits d).E),
      ⟪V v, projection p x a i (V u)⟫_ℂ = (μ i : ℂ) * ⟪v, u⟫_ℂ)
    (β : ℝ) :
    ∃ m : ℝ, ∀ u : (Dits d).E, ∃ y : x.H.E,
      Graph (centeredSecond β (spectrum p x a)) (V u) y ∧
        ∀ v : (Dits d).E, ‖⟪V v, y⟫_ℂ - (m : ℂ) * ⟪v, u⟫_ℂ‖ ≤
          ((8 * a + 2 * |β|) * Real.exp (-a)) * (‖u‖ * ‖v‖) := by
  refine lipschitz_compression p x ha V hband μ hscalar (f := fun e => (e - β) ^ 2)
    (by fun_prop) (by positivity) ?_
  intro s hs t ht
  rw [show (s - β)^2 - (t - β)^2 = (s + t - 2 * β) * (s - t) by ring, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ |s + t| + |2 * β| := abs_sub _ _
    _ = s + t + 2 * |β| := by
      rw [abs_of_nonneg (add_nonneg hs.1 ht.1), abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    _ ≤ _ := by linarith [hs.2, ht.2]

end QG.Scalar.Binding.PrivateMeshMoments
