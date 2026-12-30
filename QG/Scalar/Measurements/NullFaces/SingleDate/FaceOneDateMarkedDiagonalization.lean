import QG.Scalar.BlackHoles.Records.Memory.Spectral
import QG.Witness.Squares
import QG.Spectral.Compact

/-! A canonical spectral presentation of a normal oscillator state. -/

noncomputable section

open Filter InnerProductSpace Module.End
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology
namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open private summable_densityOperator from QG.Scalar.BlackHoles.Records.Memory.Spectral

private theorem stateOperator_symmetric {H : Hilbert} (ρ : State H) :
    (densityOperator ρ).IsSymmetric :=
  (densityOperator_positive ρ).isSymmetric

private theorem stateOperator_compact {H : Hilbert} (ρ : State H) :
    IsCompactOperator (densityOperator ρ) := by
  refine isCompactOperator_of_tendsto (summable_densityOperator ρ).hasSum (Eventually.of_forall fun s => ?_)
  exact (compactOperator (RingHom.id ℂ) H.E H.E).sum_mem (fun n _ => by
    let x := ρ.vec n
    change IsCompactOperator (rankOne ℂ x x)
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_dom
      (innerSL ℂ x)).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ x))

private theorem stateOperator_entry {H : Hilbert} (ρ : State H) (u z : H.E) :
    HasSum (fun n => ⟪ρ.vec n, outer u z (ρ.vec n)⟫_ℂ) ⟪z, densityOperator ρ u⟫_ℂ := by
  rw [densityOperator_entry]
  exact readSum ρ (outer u z)

private theorem compact_eigenbasis {H : Hilbert} (T : Op H) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) :
    ∃ (I : Type) (b : HilbertBasis I ℂ H.E) (μ : I → ℂ), ∀ i, T (b i) = μ i • b i := by
  let E (μ : ℂ) := eigenspace T.toLinearMap μ
  let e (μ : ℂ) := exists_hilbertBasis ℂ (E μ)
  let S (μ : ℂ) := (e μ).choose
  let B (μ : ℂ) : HilbertBasis (S μ) ℂ (E μ) := (e μ).choose_spec.choose
  let v (i : Σ μ, S μ) : H.E := B i.1 i.2
  have hv : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun μ => (B μ).orthonormal)
  let F := Submodule.span ℂ (Set.range v)
  have hsub : (⨆ μ, E μ) ≤ F.topologicalClosure := by
    refine iSup_le fun μ z hz => ?_
    have hz' := ((B μ).hasSum_repr ⟨z,hz⟩).mapL (E μ).subtypeL
    simp only [HilbertBasis.repr_apply_apply] at hz'
    apply F.isClosed_topologicalClosure.mem_of_tendsto hz'
    refine Eventually.of_forall fun s => Submodule.le_topologicalClosure _ ?_
    exact Submodule.sum_mem _ fun j _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ,j⟩, rfl⟩)
  have hspan : Fᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure F]
    exact eq_bot_iff.mpr ((Submodule.orthogonal_le hsub).trans_eq
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs))
  let b := HilbertBasis.mkOfOrthogonalEqBot hv hspan
  refine ⟨_, b, Sigma.fst, fun i => ?_⟩
  rw [show b i = v i by simp [b]]
  exact mem_eigenspace_iff.mp (B i.1 i.2).property

/-- Every normal state admits a countable spectral presentation. -/
theorem oneDateState_diagonalizes {H : Hilbert} (ρ : State H) :
    ∃ σ, Diagonalizes ρ σ := by
  obtain ⟨I,b,μ,hμ⟩ := compact_eigenbasis (densityOperator ρ)
    (stateOperator_compact ρ) (stateOperator_symmetric ρ)
  have hdiag (i : I) : HasSum (fun n => ‖⟪b i, ρ.vec n⟫_ℂ‖ ^ 2) (μ i).re := by
    have h := Complex.hasSum_re (stateOperator_entry ρ (b i) (b i))
    simpa only [hμ i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i, one_pow,
      RCLike.ofReal_one, mul_one, outer, diagonalSquares, Complex.ofReal_re] using h
  have hmass : HasSum (fun i => (μ i).re) 1 :=
    swapSquares (f := fun n i => ‖⟪b i, ρ.vec n⟫_ℂ‖ ^ 2)
      (fun _ _ => sq_nonneg _) (fun n => basisSquares b (ρ.vec n)) hdiag ρ.trace_one
  have hnonneg (i : I) : 0 ≤ (μ i).re := (hdiag i).nonneg (fun _ => sq_nonneg _)
  have hreal (i : I) : ((μ i).re : ℂ) = μ i := by
    have h := stateOperator_entry ρ (b i) (b i)
    have g : HasSum (fun n => (↑(‖⟪b i, ρ.vec n⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ((μ i).re : ℂ) :=
      Complex.hasSum_ofReal.mpr (hdiag i)
    apply g.unique
    simpa only [hμ i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i, one_pow,
      RCLike.ofReal_one, mul_one, outer, diagonalSquares] using h
  let v (i : I) : H.E := (Real.sqrt (μ i).re : ℂ) • b i
  have hv (i : I) : ‖v i‖ ^ 2 = (μ i).re := by
    dsimp only [v]
    rw [normScaled, b.orthonormal.1 i, one_pow, mul_one, Real.sq_sqrt (hnonneg i)]
  have hvsum : HasSum (fun i => ‖v i‖ ^ 2) 1 := by simpa only [hv] using hmass
  have hpair (u z : H.E) :
      HasSum (fun i => ⟪v i, outer u z (v i)⟫_ℂ) (ρ.read (outer u z)) := by
    have hread := (stateOperator_entry ρ u z).tsum_eq
    change ρ.read (outer u z) = _ at hread
    rw [hread]
    refine (b.hasSum_inner_mul_inner z (densityOperator ρ u)).congr_fun fun i => ?_
    have he : ⟪b i, densityOperator ρ u⟫_ℂ = μ i * ⟪b i,u⟫_ℂ := by
      calc
        _ = ⟪densityOperator ρ (b i),u⟫_ℂ := (stateOperator_symmetric ρ (b i) u).symm
        _ = _ := by rw [hμ i, inner_smul_left, ← hreal i, Complex.conj_ofReal]
    rw [he]
    simp only [v, outer, rankOne_apply, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (μ i).re : ℝ) : ℂ) ^ 2 = μ i := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hnonneg i), hreal i]
    linear_combination ⟪z,b i⟫_ℂ * ⟪b i,u⟫_ℂ * hsq
  have hfull (T : Op H) : HasSum (fun i => ⟪v i,T (v i)⟫_ℂ) (ρ.read T) :=
    testSquares ρ.trace_one.summable hvsum.summable
      (fun u z => hpair u z) T
  have hc : (Function.support v).Countable :=
    hvsum.summable.countable_support.mono fun i hi =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (Function.mem_support.mp hi))
  let := hc.to_subtype
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Function.support v)
  let w := Function.extend f (v ∘ Subtype.val) (fun _ => (0 : H.E))
  have hindex {M : Type} [AddCommMonoid M] [TopologicalSpace M] (g : H.E → M)
      (hg : g 0 = 0) {l : M} (hs : HasSum (fun i => g (v i)) l) :
      HasSum (fun n => g (w n)) l := by
    have hz : ∀ n ∉ Set.range f, g (w n) = 0 :=
      fun n hn => (congrArg g (Function.extend_apply' _ _ n hn)).trans hg
    have hsub : Function.support (fun i => g (v i)) ⊆ Function.support v := by
      intro i hi h
      exact hi ((congrArg g h).trans hg)
    apply (hf.hasSum_iff hz).mp
    apply ((hasSum_subtype_iff_of_support_subset hsub).mpr hs).congr_fun
    intro i
    simp only [w, Function.comp_apply, hf.extend_apply]
  let σ : State H := ⟨w, hindex (fun v => ‖v‖ ^ 2) (by simp) hvsum⟩
  refine ⟨σ, fun T => ?_, fun i j hij => ?_⟩
  · exact (hindex (fun v => ⟪v, T v⟫_ℂ) (by simp) (hfull T)).tsum_eq.symm
  · by_cases hi : i ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hi
      by_cases hj : j ∈ Set.range f
      · obtain ⟨b', rfl⟩ := hj
        have hab : a.val ≠ b'.val := fun h => hij (congrArg f (Subtype.ext h))
        change ⟪w (f a), w (f b')⟫_ℂ = 0
        simp [w, hf.extend_apply, v, b.orthonormal.2 hab]
      · change ⟪w (f a), w j⟫_ℂ = 0
        rw [show w j = 0 from Function.extend_apply' _ _ _ hj, inner_zero_right]
    · change ⟪w i, w j⟫_ℂ = 0
      rw [show w i = 0 from Function.extend_apply' _ _ _ hi, inner_zero_left]

/-- A finite bound on the canonical entropy supplies its real spectral read. -/
theorem oneDateState_entropyRead_of_bound {H : Hilbert} {ρ : State H} {S : ℝ}
    (hS : 0 ≤ S) (h : vonNeumann ρ ≤ ENNReal.ofReal S) :
    EntropyRead ρ (entropy ρ) ∧ entropy ρ ≤ S := by
  have hfinite : vonNeumann ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine ⟨⟨oneDateState_diagonalizes ρ, ENNReal.toReal_nonneg,
    (ENNReal.ofReal_toReal hfinite).symm⟩, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hS)

end QG.Scalar.Laboratory
