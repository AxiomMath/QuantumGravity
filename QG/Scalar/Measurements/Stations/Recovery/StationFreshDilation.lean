import QG.Scalar.BlackHoles.Records.Memory.Reference
import QG.Witness.Processing

/-! Realize a channel with finite input by one isometry on a countable dilation. -/

noncomputable section
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open private coordinateSplit from QG.Scalar.BlackHoles.Records.Memory.Reference

set_option autoImplicit false

/-- The support of a Kraus family is countable because the channel input
has a finite basis. The same dilation represents every output test. -/
theorem station_finiteInputDilation {H X : Hilbert} [FiniteDimensional ℂ H.E]
    (Φ : Channel H X) :
    ∃ (N W : Hilbert) (Q : Split X N W) (V : Iso H W), Φ = process Q.left V := by
  obtain ⟨k⟩ := hasKraus Φ.toOperation
  let e := stdOrthonormalBasis ℂ H.E
  let I := Function.support k.V
  have hactive (x : H.E) : (Function.support fun i => k.V i x).Countable :=
    (k.sum x).countable_support.mono fun i hi =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (Function.mem_support.mp hi))
  have hI : I.Countable := by
    apply (Set.countable_iUnion fun j => hactive (e j)).mono
    intro i hi
    by_contra hn
    have hz (j : Fin (Module.finrank ℂ H.E)) : k.V i (e j) = 0 := by
      by_contra hj
      exact hn (Set.mem_iUnion.mpr ⟨j, hj⟩)
    apply hi
    apply ContinuousLinearMap.ext
    intro x
    change k.V i x = 0
    conv_lhs => rw [← e.sum_repr' x]
    simp only [map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero]
  let : Countable I := hI.to_subtype
  let S (i : I) := k.V i
  have hsum (x : H.E) : HasSum (fun i : I => ‖S i x‖ ^ 2) (∑' i, ‖k.V i x‖ ^ 2) := by
    apply (hasSum_subtype_iff_of_support_subset ?_).mpr (k.sum x).hasSum
    intro i hi
    by_contra hn
    apply hi
    simp [show k.V i = 0 from not_not.mp hn]
  have hread (T : Op X) (x : H.E) :
      HasSum (fun i : I => ⟪S i x, T (S i x)⟫_ℂ) ⟪x, Φ.pull T x⟫_ℂ := by
    apply (hasSum_subtype_iff_of_support_subset ?_).mpr (k.reading T x)
    intro i hi
    by_contra hn
    apply hi
    simp [show k.V i = 0 from not_not.mp hn]
  let L := stack S (fun x => (hsum x).summable) (fun x => (hsum x).tsum_eq.trans_le (k.bound x))
  have hL (x : H.E) : ‖L x‖ = ‖x‖ := by
    have hm := (hread (1 : Op X) x).tsum_eq
    rw [Φ.total] at hm
    simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_tsum] at hm
    have hn := congrArg Complex.re hm
    simp only [Complex.ofReal_re] at hn
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((idleSquare (L x)).tsum_eq.symm.trans hn)
  let N : Hilbert := joint (.mk ℂ) I
  let b : HilbertBasis I ℂ N.E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  obtain ⟨κ, a, _⟩ := exists_hilbertBasis ℂ X.E
  let : Countable κ := QG.Registration.countableBasisIndex a
  let Q : Split X N (joint X I) := coordinateSplit a b
  let V : Iso H (joint X I) := ⟨L.toLinearMap, hL⟩
  refine ⟨N, joint X I, Q, V, ?_⟩
  apply channel_eq_of_pull_eq
  intro T
  have hQ : Q.left.pull T = amplify I T := by
    apply ContinuousLinearMap.ext
    intro v
    exact firstChannelApply (LinearIsometryEquiv.refl ℂ (joint X I).E) T v
  apply operatorDiag
  intro x
  change ⟪x, Φ.pull T x⟫_ℂ = ⟪x, sandwich V.toContinuousLinearMap (Q.left.pull T) x⟫_ℂ
  rw [hQ]
  exact (hread T x).unique (dilatedPair L T x x)

end QG.Scalar.Measurements.Stations
