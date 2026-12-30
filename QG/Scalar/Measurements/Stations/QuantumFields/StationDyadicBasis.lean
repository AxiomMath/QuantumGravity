import QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicEnergy
import QG.Scalar.Measurements.NullFaces.Operators.FaceOneBodyBandDimension

/-! A complex dyadic Hilbert basis on the prescribed physical momentum cut. -/

noncomputable section

open Filter Function MeasureTheory Set Submodule QG.ScalarModel QG.Boson
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory
open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private faceOneBodyBand_countable_basis from QG.Scalar.Measurements.NullFaces.Operators.FaceOneBodyBand

set_option autoImplicit false

private def stationBandInclude {S T : Set Space3} (h : T ⊆ S) (v : faceOneBodyBand T) :
    faceOneBodyBand S :=
  ⟨v.val, v.property.1, (faceOneBodyBand_support v).mono fun _ hk hS => hk (fun hT => hS (h hT))⟩

private def stationBandCut {S T : Set Space3} (hT : MeasurableSet T) (u : faceOneBodyBand S) :
    faceOneBodyBand T :=
  faceAmpOfBand (T.indicator (frameRep u)) (annulus_indicator_valid hT (faceOneBodyBand_valid u))
    (Eventually.of_forall fun _ h => indicator_of_notMem h _)

private theorem stationBand_inner {S T : Set Space3} (u : faceOneBodyBand S)
    (v : faceOneBodyBand T) :
    ⟪(u : RealFrameAmbient), (v : RealFrameAmbient)⟫_ℂ = pairAmp (frameRep u) (frameRep v) := by
  rw [← ampLp_inner (faceOneBodyBand_valid u) (faceOneBodyBand_valid v),
    ampLp_faceOneBodyBand_rep, ampLp_faceOneBodyBand_rep]

private theorem stationBand_inner_disjoint {S T : Set Space3} (hST : Disjoint S T)
    (u : faceOneBodyBand S) (v : faceOneBodyBand T) :
    ⟪(u : RealFrameAmbient), (v : RealFrameAmbient)⟫_ℂ = 0 := by
  rw [stationBand_inner]
  apply integral_eq_zero_of_ae
  filter_upwards [faceOneBodyBand_support u, faceOneBodyBand_support v] with k hu hv
  by_cases hk : k ∈ S
  · simp [hv (fun hT => Set.disjoint_left.mp hST hk hT)]
  · simp [hu hk]

private theorem stationBandCut_inner {S T : Set Space3} (hT : MeasurableSet T)
    (u : faceOneBodyBand S) (v : faceOneBodyBand T) :
    ⟪v, stationBandCut hT u⟫_ℂ = ⟪(v : RealFrameAmbient), (u : RealFrameAmbient)⟫_ℂ := by
  change ⟪(v : RealFrameAmbient), ampLp (T.indicator (frameRep u))⟫_ℂ = _
  rw [← ampLp_faceOneBodyBand_rep v,
    ampLp_inner (faceOneBodyBand_valid v) (annulus_indicator_valid hT (faceOneBodyBand_valid u)),
    ampLp_faceOneBodyBand_rep, stationBand_inner]
  apply integral_congr_ae
  filter_upwards [faceOneBodyBand_support v] with k hv
  by_cases hk : k ∈ T
  · rw [indicator_of_mem hk]
  · simp [hv hk]

private theorem stationBandCut_separates {ι : Type*} [Countable ι] {S : Set Space3}
    {T : ι → Set Space3} (hT : ∀ i, MeasurableSet (T i))
    (hCover : ∀ᵐ k ∂volume, k ∈ S → ∃ i, k ∈ T i) (u : faceOneBodyBand S)
    (hCut : ∀ i, stationBandCut (hT i) u = 0) : u = 0 := by
  have hZero (i : ι) : (T i).indicator (frameRep u) =ᵐ[volume] 0 := by
    have h := frameRep_ampLp (annulus_indicator_valid (hT i) (faceOneBodyBand_valid u))
    change frameRep (stationBandCut (hT i) u : RealFrameAmbient) =ᵐ[volume]
      (T i).indicator (frameRep u) at h
    rw [hCut i] at h
    exact h.symm.trans realFrame_rep_zero
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [ae_all_iff.mpr hZero, hCover, faceOneBodyBand_support u, realFrame_rep_zero]
    with k hz hc hs hzero
  by_cases hk : k ∈ S
  · obtain ⟨i, hi⟩ := hc hk
    specialize hz i
    rw [indicator_of_mem hi] at hz
    exact hz.trans hzero.symm
  · exact (hs hk).trans hzero.symm

set_option maxHeartbeats 1000000 in
private theorem stationBandBasis_of_partition {ι : Type*} [Countable ι] (S : Set Space3)
    (T : ι → Set Space3) (hT : ∀ i, MeasurableSet (T i)) (hSub : ∀ i, T i ⊆ S)
    (hDisj : Pairwise (Disjoint on T)) (hCover : ∀ᵐ k ∂volume, k ∈ S → ∃ i, k ∈ T i)
    (hInf : ¬ FiniteDimensional ℂ (faceOneBodyBand S)) :
    ∃ (b : HilbertBasis ℕ ℂ (faceOneBodyBand S)) (band : ℕ → ι),
      ∀ i, ∀ᵐ k ∂volume, k ∉ T (band i) → frameRep (b i) k = 0 := by
  classical
  choose Ind B _ using fun j : ι => exists_hilbertBasis ℂ (faceOneBodyBand (T j))
  let J := Σ j : ι, Ind j
  let e (p : J) := stationBandInclude (hSub p.1) (B p.1 p.2)
  have hOrtho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst j
      change ⟪B i x, B i y⟫_ℂ = (if (⟨i, x⟩ : J) = ⟨i, y⟩ then 1 else 0)
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using
        (orthonormal_iff_ite.mp (B i).orthonormal) x y
    · rw [ite_eq_right (fun h => hij (congrArg Sigma.fst h))]
      exact stationBand_inner_disjoint (hDisj hij) (B i x) (B j y)
  have hTotal : (span ℂ (range e))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    rw [Submodule.mem_bot]
    apply stationBandCut_separates hT hCover u
    intro j
    apply (B j).repr.injective
    apply lp.ext
    funext x
    have hx : ⟪e ⟨j,x⟩, u⟫_ℂ = 0 :=
      inner_right_of_mem_orthogonal (subset_span (mem_range_self (⟨j,x⟩ : J))) hu
    rw [(B j).repr_apply_apply, stationBandCut_inner (hT j), (B j).repr_apply_apply, inner_zero_right]
    exact hx
  let a := HilbertBasis.mkOfOrthogonalEqBot hOrtho hTotal
  let : Countable J := faceOneBodyBand_countable_basis a
  have : Infinite J := by
    apply not_finite_iff_infinite.mp
    intro hj
    let : Fintype J := Fintype.ofFinite J
    exact hInf (Module.Finite.of_basis a.toOrthonormalBasis.toBasis)
  let q : ℕ ≃ J := nonempty_equiv_of_countable.some
  have hRange : range (e ∘ q) = range e := by rw [range_comp, q.range_eq_univ, image_univ]
  let b := HilbertBasis.mkOfOrthogonalEqBot (hOrtho.comp q q.injective) (hRange ▸ hTotal)
  refine ⟨b, fun i => (q i).1, fun i => ?_⟩
  rw [show b i = e (q i) from congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i]
  exact faceOneBodyBand_support (B (q i).1 (q i).2)

/-- The actual cut at `R` admits a complex Hilbert basis whose vectors lie
in single positive dyadic bands of the symbol anchored at `R'`. -/
theorem stationDyadicBasis_exists {hbar R R' : ℝ} (hh : 0 < hbar) (hR : 0 < R) (hRR' : R ≤ R') :
    ∃ (b : HilbertBasis ℕ ℂ (faceOneBodyBand {k : Space3 | hbar * ‖k‖ ≤ R})) (w : ℕ → ℝ),
      ∀ i, 0 < w i ∧ w i ≤ R' ∧
        ∀ᵐ k ∂volume, faceDyadicSymbol hbar R' k ≠ w i → frameRep (b i) k = 0 := by
  let S : Set Space3 := {k | hbar * ‖k‖ ≤ R}
  let I := {m : ℤ // m ≤ 0}
  let edge (m : I) : ℝ := R' * (2 : ℝ) ^ m.val
  let T (m : I) : Set Space3 := S ∩ {k | faceDyadicSymbol hbar R' k = edge m}
  have hR' := hR.trans_le hRR'
  have hEdgeInj : Injective edge := by
    intro i j hij
    apply Subtype.ext
    exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
      (mul_left_cancel₀ hR'.ne' hij)
  have hT (m : I) : MeasurableSet (T m) :=
    (measurableSet_le (measurable_const.mul measurable_norm) measurable_const).inter
      (measurableSet_eq_fun (faceDyadicSymbol_measurable hbar R') measurable_const)
  have hDisj : Pairwise (Disjoint on T) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hEdgeInj (hi.2.symm.trans hj.2))
  have hNonzero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  have hCover : ∀ᵐ k ∂volume, k ∈ S → ∃ m, k ∈ T m := by
    filter_upwards [hNonzero] with k hk hkS
    have hEnergy : 0 < hbar * ‖k‖ := mul_pos hh (norm_pos_iff.mpr hk)
    have hRatio : hbar * ‖k‖ / R' ≤ 1 := (div_le_iff₀ hR').mpr
      (by simpa only [one_mul] using (show hbar * ‖k‖ ≤ R from hkS).trans hRR')
    have hm : ⌈Real.logb 2 (hbar * ‖k‖ / R')⌉ ≤ (0 : ℤ) := by
      rw [Int.ceil_le, Int.cast_zero]
      exact Real.logb_nonpos (by norm_num) (div_nonneg hEnergy.le hR'.le) hRatio
    refine ⟨⟨_, hm⟩, hkS, ?_⟩
    change faceDyadicSymbol hbar R' k = R' * (2 : ℝ) ^ ⌈Real.logb 2 (hbar * ‖k‖ / R')⌉
    simp only [faceDyadicSymbol, faceDyadicRound, ite_eq_left hEnergy]
  have hInf : ¬ FiniteDimensional ℂ (faceOneBodyBand S) := by
    apply faceOneBodyBand_not_finiteDimensional (q := 0) (div_pos hR hh)
    intro k hk
    rw [Metric.mem_ball, dist_zero_right] at hk
    exact le_of_lt (by simpa only [mul_comm] using (lt_div_iff₀ hh).mp hk)
  obtain ⟨b, band, hb⟩ := stationBandBasis_of_partition S T hT (fun _ => inter_subset_left)
    hDisj hCover hInf
  refine ⟨b, edge ∘ band, fun i => ⟨mul_pos hR' (zpow_pos (by norm_num) _), ?_, ?_⟩⟩
  · exact mul_le_of_le_one_right hR'.le (zpow_le_one_of_nonpos₀ (by norm_num) (band i).property)
  · filter_upwards [hb i] with k hk hne
    exact hk fun h => hne h.2

end QG.Scalar.Measurements.Stations
