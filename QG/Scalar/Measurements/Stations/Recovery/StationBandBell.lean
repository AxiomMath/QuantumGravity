import QG.Scalar.BlackHoles.Records.Memory.Reference
import QG.Scalar.BlackHoles.Records.Memory.Triangle
import QG.Scalar.BlackHoles.Records.Memory.BranchEntropy
import QG.Scalar.Measurements.Stations.Recovery.StationBandTail
import QG.Scalar.Measurements.Stations.Recovery.StationBell
import QG.Scalar.Measurements.Stations.Recovery.StationRestricted

/-! Coherent band bounds on every countable idle of a split channel. -/

noncomputable section
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records

namespace QG.Scalar.Measurements.Stations

open private coordinateSplit from QG.Scalar.BlackHoles.Records.Memory.Reference
open private amplify_tensor from QG.Scalar.BlackHoles.Binding.Receipts.TrainJointRead
open private unitBlock_coord from QG.Scalar.Measurements.Stations.Recovery.StationRestricted
open private pure_block from QG.Scalar.Measurements.Stations.Recovery.StationBell
open private ev_projection from QG.Scalar.BlackHoles.Records.Memory.BranchEntropy

set_option autoImplicit false

/-- Bound the full sum once the small sets have vanished under the test. -/
theorem bands_le_of_vanish {s : ℕ} {F : Type*} [NormedAddCommGroup F]
    (term : Finset (Fin s) → F) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (small : ∀ A : Finset (Fin s), A.card ≤ s / 80 → term A = 0)
    (large : ∀ A : Finset (Fin s), s / 80 < A.card → ‖term A‖ ≤ ε ^ A.card) :
    ‖∑ A, term A‖ ≤ 2 ^ s * ε ^ (s / 80 + 1) := by
  have hsum : (∑ A : Finset (Fin s) with s / 80 < A.card, term A) = ∑ A, term A := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro A hA hbad
    exact small A (le_of_not_gt fun h => hbad (Finset.mem_filter.mpr ⟨hA, h⟩))
  rw [← hsum]
  exact uncorrected_bands_le term hε large

private theorem idle_environment_split {H M W : Hilbert} (J : Split H M W)
    (ι : Type) [Countable ι] :
    ∃ D : Split M (joint H ι) (joint W ι),
      ∀ y v, D.pair y v = amplify ι (pairWith J y) v := by
  let Ref := joint (.mk ℂ) ι
  let b : HilbertBasis ι ℂ Ref.E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  obtain ⟨α, a, _⟩ := exists_hilbertBasis ℂ H.E
  let _ := QG.Registration.countableBasisIndex a
  obtain ⟨β, c, _⟩ := exists_hilbertBasis ℂ W.E
  let _ := QG.Registration.countableBasisIndex c
  let B := coordinateSplit a b
  let Q := coordinateSplit c b
  obtain ⟨D, hD, _, _, _⟩ := reassociateSplit_exists (swapLegs J) Q B
  refine ⟨D, fun y v => ?_⟩
  have h : pairWith (swapLegs D) y = amplify ι (pairWith J y) := by
    apply onTotal (pairTotal B)
    rintro ⟨x, w⟩
    change D.pair y (B.pair x w) = amplify ι (pairWith J y) (tensorVector b x w)
    rw [hD, amplify_tensor]
    rfl
  exact DFunLike.congr_fun h v

private theorem idle_environment_block {H M W : Hilbert} {ι : Type} [Countable ι]
    (J : Split H M W) (D : Split M (joint H ι) (joint W ι))
    (hD : ∀ y v, D.pair y v = amplify ι (pairWith J y) v)
    (i j : ι) (P : Op H) :
    D.right.pull (unitBlock i j P) = unitBlock i j (J.left.pull P) := by
  apply onTotal (pairTotal D)
  rintro ⟨y, v⟩
  change D.right.pull (unitBlock i j P) (D.pair y v) =
    unitBlock i j (J.left.pull P) (D.pair y v)
  rw [D.second, hD, hD]
  apply lp.ext
  funext k
  rw [amplifyApply, unitBlock_coord (H := H), unitBlock_coord (H := W)]
  by_cases hk : k = i
  · simp only [hk, ite_true, amplifyApply]
    exact (J.first P (v j) y).symm
  · simp only [hk, ite_false, map_zero]

private def amplifyAt {H W : Hilbert} {ι : Type} (v : Idle H ι) :
    Between H W →ₗ[ℂ] Idle W ι where
  toFun T := amplify ι T v
  map_add' T U := by
    apply lp.ext
    funext i
    rfl
  map_smul' c T := by
    apply lp.ext
    funext i
    rfl

/-- A coherent expansion with product columns on the small sets has squared
Bell loss bounded by the band tail, uniformly on every countable idle. -/
theorem station_band_bell {H M W : Hilbert} {s : ℕ} (J : Split H M W) (V : Iso H W)
    (term : Finset (Fin s) → Between H W)
    (expand : (∑ A, term A) = V.toContinuousLinearMap)
    (small : ∀ A : Finset (Fin s), A.card ≤ s / 80 →
      term A ∈ Submodule.span ℂ (Set.range (pairWith J)))
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (large : ∀ A : Finset (Fin s), s / 80 < A.card → ‖term A‖ ≤ ε ^ A.card) :
    BellError (process J.left V).pull ((2 ^ s * ε ^ (s / 80 + 1)) ^ 2) := by
  refine ⟨⟨process J.left V, fun _ => rfl⟩, ?_⟩
  intro ι _ v hv
  obtain ⟨D, hD⟩ := idle_environment_split J ι
  let z := amplify ι V.toContinuousLinearMap v
  have hz : ‖z‖ = 1 := by
    rw [← hv]
    have hi (i : ι) : ‖z i‖ = ‖v i‖ := V.norm_map (v i)
    exact le_antisymm (lp.norm_mono (by norm_num) fun i => (hi i).le)
      (lp.norm_mono (by norm_num) fun i => (hi i).ge)
  obtain ⟨σ, hσ⟩ := channelState D.right (Density.pure z hz)
  have hread (T : Op (joint H ι)) : σ.read T = ev z (D.right.pull T) :=
    (hσ T).symm.trans (pureRead (H := joint W ι) z hz _)
  refine ⟨process J.left V, fun _ => rfl, σ, ?_, ?_⟩
  · intro i j T
    rw [← readBlock (H := H)]
    change σ.read (unitBlock i j T) = _
    rw [hread, idle_environment_block J D hD, ev, unitBlockEntry (K := W), pure_block]
    change ⟪V (v i), J.left.pull T (V (v j))⟫_ℂ =
      ⟪v i, sandwich V.toContinuousLinearMap (J.left.pull T) (v j)⟫_ℂ
    rw [sandwichEntry]
    rfl
  · let L : Op (joint H ι) := InnerProductSpace.rankOne ℂ v v
    let P := D.right.pull (1 - L)
    have hL : IsStarProjection L := InnerProductSpace.isStarProjection_rankOne_self hv
    have hP : IsStarProjection P := split_left_projection (swapLegs D) hL.one_sub
    let F : Between H W →ₗ[ℂ] (joint W ι).E := P.toLinearMap.comp (amplifyAt v)
    have hkill : Submodule.span ℂ (Set.range (pairWith J)) ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y, rfl⟩
      change D.right.pull (1 - L) (amplify ι (pairWith J y) v) = 0
      rw [← hD, D.second]
      have hzero : (1 - L) v = 0 := by
        rw [sub_apply, one_apply_eq_self]
        change v - ⟪v, v⟫_ℂ • v = 0
        simp [inner_self_eq_norm_sq_to_K, hv]
      rw [hzero]
      exact map_zero (pairWith (swapLegs D) y)
    have hnorm : ‖P z‖ ≤ 2 ^ s * ε ^ (s / 80 + 1) := by
      change ‖F V.toContinuousLinearMap‖ ≤ _
      rw [← expand, map_sum]
      apply bands_le_of_vanish _ hε (fun A h => hkill (small A h))
      intro A hA
      change ‖P (amplify ι (term A) v)‖ ≤ _
      refine (P.le_of_opNorm_le (IsStarProjection.norm_le P hP) _).trans ?_
      rw [one_mul]
      refine ((amplify ι (term A)).le_opNorm v).trans ?_
      rw [hv, mul_one]
      exact (amplifyBound ι (term A)).trans (large A hA)
    change 1 - (σ.read L).re ≤ _
    have hgap : 1 - (σ.read L).re = ‖P z‖ ^ 2 := by
      have he := congrArg Complex.re (hread (1 - L))
      rw [ev_projection hP, Complex.ofReal_re] at he
      change (readFunctional (H := joint H ι) σ (1 - L)).re = _ at he
      rw [map_sub] at he
      change (σ.read 1 - σ.read L).re = _ at he
      simpa only [readOne (H := joint H ι), Complex.sub_re, Complex.one_re] using he
    rw [hgap]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

end QG.Scalar.Measurements.Stations
