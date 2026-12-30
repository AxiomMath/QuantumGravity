import QG.Scalar.BlackHoles.Records.Memory.Triangle
import QG.Scalar.BlackHoles.Records.Memory.FinalRecord

/-! A countable detector dilation with its calibrated product vectors. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel Recognition Witness

variable {G H K N : Hilbert} {β : Type} [Fintype β]

/-- One reindexing suffices for all input vectors, because the domain is separable. -/
private theorem countable_kraus (M : Operation G H) :
    ∃ V : ℕ → Between G H,
      (∀ x : G.E, Summable (fun i => ‖V i x‖ ^ 2)) ∧
      (∀ x : G.E, (∑' i, ‖V i x‖ ^ 2) ≤ ‖x‖ ^ 2) ∧
      ∀ (T : Op H) (x : G.E), HasSum (fun i => ⟪V i x, T (V i x)⟫_ℂ) ⟪x, M.pull T x⟫_ℂ := by
  obtain ⟨k⟩ := hasKraus M
  obtain ⟨s, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense G.E
  have hactive (x : G.E) : (Function.support fun i => k.V i x).Countable :=
    (k.sum x).countable_support.mono fun i hi =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (Function.mem_support.mp hi))
  have hsupport : (Function.support k.V).Countable := by
    apply (hcount.biUnion (fun x _ => hactive x)).mono
    intro i hi
    by_contra hn
    have hz (x : G.E) (hx : x ∈ s) : k.V i x = 0 := by
      by_contra he
      exact hn (Set.mem_iUnion₂.mpr ⟨x, hx, he⟩)
    have hclosed : IsClosed {x : G.E | k.V i x = 0} := isClosed_eq (k.V i).continuous continuous_const
    have hsubset : s ⊆ {x : G.E | k.V i x = 0} := fun x hx => hz x hx
    apply hi
    apply ContinuousLinearMap.ext
    intro x
    exact closure_minimal hsubset hclosed (hdense x)
  let s₀ := Function.support k.V
  let : Countable s₀ := hsupport.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat s₀
  let V : ℕ → Between G H := Function.extend e (k.V ∘ Subtype.val) (fun _ => 0)
  have hreindex {E : Type} [AddCommMonoid E] [TopologicalSpace E]
      (f : Between G H → E) (hf : f 0 = 0) {y : E} (hs : HasSum (fun i => f (k.V i)) y) :
      HasSum (fun n => f (V n)) y := by
    have hsupp : Function.support (fun i => f (k.V i)) ⊆ s₀ := by
      intro i hi hzero
      exact hi ((congrArg f hzero).trans hf)
    have hz (n : ℕ) (hn : n ∉ Set.range e) : f (V n) = 0 :=
      (congrArg f (Function.extend_apply' _ _ _ hn)).trans hf
    apply (he.hasSum_iff hz).mp
    apply ((hasSum_subtype_iff_of_support_subset hsupp).mpr hs).congr_fun
    intro i
    simp only [Function.comp_apply, V, he.extend_apply]
  have hm (x : G.E) : HasSum (fun n => ‖V n x‖ ^ 2) (∑' i, ‖k.V i x‖ ^ 2) :=
    hreindex (fun W => ‖W x‖ ^ 2) (by simp) (k.sum x).hasSum
  exact ⟨V, fun x => (hm x).summable, fun x => (hm x).tsum_eq.trans_le (k.bound x),
    fun T x => hreindex (fun W => ⟪W x, T (W x)⟫_ℂ) (by simp) (k.reading T x)⟩

/-- The detector environment is the scalar square-summable sequence space. -/
abbrev DetectorEnvironment : Hilbert := joint (.mk ℂ) ℕ

private theorem detector_split_exists (β : Type) [Fintype β] :
    ∃ D : Split (Register β) DetectorEnvironment (joint (Register β) ℕ),
      ∀ T : Op (Register β), D.left.pull T = amplify ℕ T := by
  let b : HilbertBasis ℕ ℂ DetectorEnvironment.E := .ofRepr (LinearIsometryEquiv.refl ℂ _)
  obtain ⟨H₀, ⟨D⟩⟩ := hasSplit (Register β) DetectorEnvironment
  obtain ⟨U, hU⟩ := totalEquiv (tensorTotal (Register β) b) (pairTotal D) (by
    ext i j
    simp only [Matrix.gram_apply, tensorInner, D.inner])
  let U' : Unitary (joint (Register β) ℕ) H₀ := U
  let S := transportSplit D U'
  have hPair (x : (Register β).E) (y : DetectorEnvironment.E) :
      S.pair x y = tensorVector b x y := U.symm_apply_eq.mpr (hU (x, y)).symm
  refine ⟨S, fun T => ?_⟩
  apply onTotal (tensorTotal (Register β) b)
  rintro ⟨x, y⟩
  change S.left.pull T (tensorVector b x y) = amplify ℕ T (tensorVector b x y)
  rw [← hPair x y, S.first, hPair, hPair]
  exact lp.ext (funext fun i => (map_smul T _ _).symm)

/-- Keep the output register as a tensor factor of the actual idle carrier. -/
def detectorSplit (β : Type) [Fintype β] :
    Split (Register β) DetectorEnvironment (joint (Register β) ℕ) :=
  (detector_split_exists β).choose

theorem detectorSplit_left (T : Op (Register β)) :
    (detectorSplit β).left.pull T = amplify ℕ T :=
  (detector_split_exists β).choose_spec T

/-- A normal channel into a finite register can be realized on its countable
idle extension with the register as the left tensor factor. -/
theorem detector_channel_dilation (C : Channel G (Register β)) :
    ∃ V : Iso G (joint (Register β) ℕ),
      ∀ T : Op (Register β), C.pull T = isometry V ((detectorSplit β).left.pull T) := by
  obtain ⟨W, hs, hb, hread⟩ := countable_kraus C.toOperation
  let L := stack W hs hb
  have hL (x : G.E) : ‖L x‖ = ‖x‖ := by
    have hm := (hread (1 : Op (Register β)) x).tsum_eq
    rw [C.total] at hm
    simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_tsum] at hm
    have hn := congrArg Complex.re hm
    simp only [Complex.ofReal_re] at hn
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((idleSquare (L x)).tsum_eq.symm.trans hn)
  let V : Iso G (joint (Register β) ℕ) := ⟨L.toLinearMap, hL⟩
  refine ⟨V, fun T => ?_⟩
  rw [detectorSplit_left]
  apply operatorDiag
  intro x
  exact (hread T x).unique (dilatedPair L T x x)

/-- An exactly recovered register has the same unit environment vector for
every input, including coherent superpositions of the register basis. -/
theorem calibrated_environment [Nonempty β] (D : Split (Register β) K N)
    (V : Iso (Register β) N) (hV : ∀ T, isometry V (D.left.pull T) = T) :
    ∃ e : K.E, ‖e‖ = 1 ∧ ∀ v, V v = D.pair v e := by
  let b := EuclideanSpace.basisFun β ℂ
  let e (i : β) := schmidtSlice D (V (ket i)) (ket i)
  have hentry (T : Op (Register β)) (x y : (Register β).E) :
      ⟪V x, D.left.pull T (V y)⟫_ℂ = ⟪x, T y⟫_ℂ := by
    change ⟪V.toContinuousLinearMap x, D.left.pull T (V.toContinuousLinearMap y)⟫_ℂ = _
    rw [← sandwichEntry V.toContinuousLinearMap]
    change ⟪x, isometry V (D.left.pull T) y⟫_ℂ = _
    rw [hV]
  have hdiag (i j : β) (hji : j ≠ i) : schmidtSlice D (V (ket i)) (ket j) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [schmidtSlice_inner]
    change ⟪V (ket i), D.left.pull (mu j j) (V (ket i))⟫_ℂ = _
    rw [hentry, mu_ket, ite_eq_right hji, inner_zero_right]
  have hfactor (i : β) : V (ket i) = D.pair (ket i) (e i) := by
    calc
      _ = ∑ j : β, D.pair (ket j) (schmidtSlice D (V (ket i)) (ket j)) :=
        schmidtSlice_reconstruct D b (V (ket i))
      _ = _ := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          rw [hdiag i j hji]
          exact map_zero (pairWith (swapLegs D) (ket j))
        · simp
  have hgram (i j : β) : ⟪e i, e j⟫_ℂ = 1 := by
    have h := hentry (mu i j) (ket i) (ket j)
    rw [hfactor i, hfactor j, D.first, mu_ket, ite_eq_left rfl, D.inner, ket_inner,
      ite_eq_left rfl, one_mul] at h
    exact h
  let i₀ : β := Classical.choice inferInstance
  have he (i : β) : e i = e i₀ := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    simp only [inner_sub_left, inner_sub_right, hgram, sub_self]
  have hnorm : ‖e i₀‖ = 1 := by
    have h := congrArg Complex.re (hgram i₀ i₀)
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow 2).symm)
  refine ⟨e i₀, hnorm, fun v => ?_⟩
  let W := pairWith D (e i₀)
  have hEq : V.toLinearMap = W.toLinearMap := by
    apply b.toBasis.ext
    intro i
    change V (ket i) = D.pair (ket i) (e i₀)
    rw [hfactor, he]
  exact DFunLike.congr_fun hEq v

/-- The countable detector dilation makes any calibrated embedded tape a
product with one fixed environment state. -/
theorem calibrated_detector_dilation [Nonempty β] (C : Channel G (Register β))
    (embed : Iso (Register β) G) (h : ∀ T, isometry embed (C.pull T) = T) :
    ∃ (V : Iso G (joint (Register β) ℕ)) (e : DetectorEnvironment.E),
      (∀ T : Op (Register β), C.pull T = isometry V ((detectorSplit β).left.pull T)) ∧
      ‖e‖ = 1 ∧ ∀ v, V (embed v) = (detectorSplit β).pair v e := by
  obtain ⟨V, hV⟩ := detector_channel_dilation C
  have he (T : Op (Register β)) : isometry (V.comp embed) ((detectorSplit β).left.pull T) = T := by
    calc
      _ = isometry embed (isometry V ((detectorSplit β).left.pull T)) := by
        apply operatorDiag
        intro v
        change ⟪v, sandwich (V.comp embed).toContinuousLinearMap ((detectorSplit β).left.pull T) v⟫_ℂ =
          ⟪v, sandwich embed.toContinuousLinearMap
            (sandwich V.toContinuousLinearMap ((detectorSplit β).left.pull T)) v⟫_ℂ
        rw [sandwichEntry, sandwichEntry, sandwichEntry]
        rfl
      _ = T := (congrArg (isometry embed) (hV T).symm).trans (h T)
  obtain ⟨e, hnorm, hpair⟩ := calibrated_environment (detectorSplit β) (V.comp embed) he
  exact ⟨V, e, hV, hnorm, hpair⟩

end QG.Scalar.Records
