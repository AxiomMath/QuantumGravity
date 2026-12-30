import QG.Scalar.BlackHoles.Records.Outgoing.HousingBodyAssembly
import QG.Scalar.BlackHoles.Records.Outgoing.HousingWeightedPin

/-! Install the chosen columns as the canonical housing, with a common physical graph defect. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition QG.Canonical.BH.Driven
open QG.Witness (pairWith pairNorm)

variable {c : Constants} {x : Realized c} {f : Factors x} {b : Radius}
  {p : Body.Calibration b} {M : Body.Assignment f p} {d : Mesh} {R : ℝ} {s₀ : ℕ} {C δ : ℝ}

private theorem housingLevelInclusion_orthogonal (s t : Fin (s₀ + 1)) (hst : s ≠ t)
    (u : (Level d R s.val).E) (v : (Level d R t.val).E) :
    ⟪housingLevelInclusion s u, housingLevelInclusion t v⟫_ℂ = 0 := by
  let bs := (EuclideanSpace.basisFun (Fin (D d R s.val)) ℂ).toBasis
  let bt := (EuclideanSpace.basisFun (Fin (D d R t.val)) ℂ).toBasis
  conv_lhs =>
    rw [← bs.sum_repr u, ← bt.sum_repr v]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  change (starRingEnd ℂ (bs.repr u i)) *
      ⟪housingLevelInclusion s (ket i), housingLevelInclusion t (ket j)⟫_ℂ = 0
  have hne : (⟨s, i⟩ : LevelIndex d R s₀) ≠ ⟨t, j⟩ := fun h => hst (Sigma.mk.inj_iff.mp h).1
  rw [housingLevelInclusion_ket, housingLevelInclusion_ket, ket_inner, ite_eq_right hne, mul_zero]

/-- The product map on a retained level and the complete ordinary soft space. -/
def housingGridPair (v : LevelIndex d R s₀ → (housingHighFock x R).E) (hv : Orthonormal ℂ v)
    (s : Fin (s₀ + 1)) (u : (Level d R s.val).E) (w : (housingSoftSpace x R d.ζ).E) : x.H.E :=
  (housingFrequencySplit x R).pair (housingLevelBodyIso v hv (housingLevelInclusion s u))
    (housingCutToLowFock x R d.ζ w)

private theorem housingGridPair_ket (v : LevelIndex d R s₀ → (housingHighFock x R).E)
    (hv : Orthonormal ℂ v) (s : Fin (s₀ + 1)) (j : Fin (D d R s.val)) (w : (housingSoftSpace x R d.ζ).E) :
    housingGridPair v hv s (ket j) w = (housingFrequencySplit x R).pair (v ⟨s, j⟩)
      (housingCutToLowFock x R d.ζ w) := by
  rw [housingGridPair, housingLevelInclusion_ket, housingLevelBodyIso_ket]

private theorem housingGridPair_hard (v : LevelIndex d R s₀ → (housingHighFock x R).E)
    (hv : Orthonormal ℂ v)
    (hr : ∀ r (w : (housingSoftSpace x R d.ζ).E),
      (housingFrequencySplit x R).pair (v r) (housingCutToLowFock x R d.ζ w) ∈ hardRow p x M.first)
    (s : Fin (s₀ + 1)) (u : (Level d R s.val).E) (w : (housingSoftSpace x R d.ζ).E) :
    housingGridPair v hv s u w ∈ hardRow p x M.first := by
  let A : (Level d R s.val).E →ₗ[ℂ] x.H.E :=
    (pairWith (housingFrequencySplit x R) (housingCutToLowFock x R d.ζ w)).toLinearMap.comp
      ((housingLevelBodyIso v hv).comp (housingLevelInclusion s)).toLinearMap
  let K : Submodule ℂ x.H.E := (Submodule.span ℂ {z | ∃ m ≥ M.first,
    ∃ (n : ℕ) (g : Space3 → Sector n), (∀ k, k ≠ n+3 → x.F.wave k z =ᵐ[MeasureTheory.volume] 0) ∧
      x.F.wave (n+3) z =ᵐ[MeasureTheory.volume] Body.sectionWave p x ((m:ℝ)^4) false true Set.univ g}).topologicalClosure
  change u ∈ K.comap A
  let B := (EuclideanSpace.basisFun (Fin (D d R s.val)) ℂ).toBasis
  have hspan : Submodule.span ℂ (Set.range B) ≤ K.comap A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change housingGridPair v hv s (ket j) w ∈ hardRow p x M.first
    rw [housingGridPair_ket]
    exact hr ⟨s, j⟩ w
  exact hspan (by rw [Module.Basis.span_eq]; trivial)

private theorem hardRow_fixed (z : x.H.E) (hz : z ∈ hardRow p x M.first) : M.P false z = z := by
  have hz' : z ∈ Body.spanAt p x M.first false Set.univ :=
    closure_mono (Submodule.span_mono (by
      rintro q ⟨m, hm, n, g, hzero, hw⟩
      exact ⟨m, hm, n, g, true, hzero, hw⟩)) hz
  obtain ⟨u, rfl⟩ := (M.rows false).2.symm ▸ hz'
  exact DFunLike.congr_fun (M.rows false).1.2 u

private def housingGridColumnAt (v : LevelIndex d R s₀ → (housingHighFock x R).E)
    (hv : Orthonormal ℂ v) (s : ℕ) (u : (Level d R s).E) (z : x.H.E) : x.H.E :=
  if hs : s ≤ s₀ then
    if hz : soft x R d.ζ z then
      housingGridPair v hv ⟨s, Nat.lt_succ_of_le hs⟩ u
        (⟨z, sub_eq_zero.mpr ((housingSoftProjector_fixed x R d.ζ z).mpr hz)⟩ : (housingSoftSpace x R d.ζ).E)
    else 0
  else 0

private theorem housingGridColumnAt_soft (v : LevelIndex d R s₀ → (housingHighFock x R).E)
    (hv : Orthonormal ℂ v) (s : Fin (s₀ + 1)) (u : (Level d R s.val).E)
    (w : (housingSoftSpace x R d.ζ).E) :
    housingGridColumnAt v hv s.val u (housingSoftIso x R d.ζ w) = housingGridPair v hv s u w := by
  have hw : soft x R d.ζ (housingSoftIso x R d.ζ w) := by
    have h : housingSoftIso x R d.ζ w ∈ Set.range (housingSoftIso x R d.ζ) := Set.mem_range_self w
    rwa [housingSoftIso_range] at h
  rw [housingGridColumnAt, dite_eq_left (Nat.le_of_lt_succ s.isLt), dite_eq_left hw]
  congr 1

set_option maxHeartbeats 800000 in
/-- For a newly constructed housing, the selected physical product columns
are the literal canonical `V` on the complete soft space. A single bounded
bare graph residual on these same columns gives both the adjusted and coherent
resonance at the unchanged budget. -/
theorem exists_housing_of_gridPair (hf : Assigned x f) (hR : 0 < R)
    (v : LevelIndex d R s₀ → (housingHighFock x R).E) (hv : Orthonormal ℂ v)
    (hr : ∀ r (w : (housingSoftSpace x R d.ζ).E),
      (housingFrequencySplit x R).pair (v r) (housingCutToLowFock x R d.ζ w) ∈ hardRow p x M.first)
    (P T : Op x.H) (hP : 0 ≤ P) (hpin : ‖P‖ ≤ C * loan d.ζ R ^ (-3 / 2 : ℝ)) (hT : ‖T‖ ≤ δ)
    (hgraph : ∀ (s : Fin (s₀+1)) u (w : (housingSoftSpace x R d.ζ).E),
      let a := x.J (housingGridPair v hv s u w)
      let z := x.J (raised d R s.val • housingGridPair v hv s u w +
        housingGridPair v hv s u (housingSoftEnergy x R d.ζ hR w))
      Graph (housingMassSpectrum x).operator a (z + T a - P a)) :
    ∃ G : Housing M d R s₀ C δ, ∃ _H : HousingTensor G,
      G.correction = P ∧ ∀ (s : Fin (s₀+1)) u (w : (housingSoftSpace x R d.ζ).E),
        G.V s.val u (housingSoftIso x R d.ζ w) = housingGridPair v hv s u w := by
  obtain ⟨S, hS⟩ := exists_pinnedMassSpectrum x P hP
  have soft_preimage (z : x.H.E) (hz : soft x R d.ζ z) :
      ∃ w, housingSoftIso x R d.ζ w = z := by
    change z ∈ Set.range (housingSoftIso x R d.ζ)
    rw [housingSoftIso_range]
    exact hz
  have heval := housingGridColumnAt_soft v hv
  let G : Housing M d R s₀ C δ := {
    energy := S
    correction := P
    tune := ⟨hP, hpin, hS⟩
    V := housingGridColumnAt v hv
    onRow := by
      intro s hs u z hz
      obtain ⟨w, rfl⟩ := soft_preimage z hz
      rw [heval ⟨s, Nat.lt_succ_of_le hs⟩]
      exact hardRow_fixed _ (housingGridPair_hard v hv hr ⟨s, Nat.lt_succ_of_le hs⟩ u w)
    orthogonal := by
      intro s hs t ht u v' z y hz hy
      obtain ⟨a, rfl⟩ := soft_preimage z hz
      obtain ⟨b, rfl⟩ := soft_preimage y hy
      let i : Fin (s₀+1) := ⟨s, Nat.lt_succ_of_le hs⟩
      let j : Fin (s₀+1) := ⟨t, Nat.lt_succ_of_le ht⟩
      constructor
      · intro hst
        rw [heval i, heval j, housingGridPair, housingGridPair, (housingFrequencySplit x R).inner,
          (housingLevelBodyIso v hv).inner_map_map,
          housingLevelInclusion_orthogonal i j (fun h => hst (congrArg Fin.val h)), zero_mul]
      · intro w
        rw [heval i, heval i, housingGridPair, housingGridPair, (housingFrequencySplit x R).inner,
          (housingLevelBodyIso v hv).inner_map_map, (housingLevelInclusion i).inner_map_map,
          (housingCutToLowFock x R d.ζ).inner_map_map, (housingSoftIso x R d.ζ).inner_map_map]
    adjusted := by
      intro s hs u z y hz hy
      obtain ⟨w, rfl⟩ := soft_preimage z hz
      let i : Fin (s₀+1) := ⟨s, Nat.lt_succ_of_le hs⟩
      let w' := housingSoftEnergy x R d.ζ hR w
      have hy' : y = housingSoftIso x R d.ζ w' := by
        have h := QG.Spectral.graphUnique hy (housingSoftEnergy_graph x R d.ζ hR w)
        exact (smul_right_injective x.H.E (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)).ne') h
      rw [hy', heval i, heval i]
      let a := x.J (housingGridPair v hv i u w)
      let z' := x.J (raised d R s • housingGridPair v hv i u w + housingGridPair v hv i u w')
      refine ⟨z' + T a, (hS _ _).mpr ((housingMassSpectrum_graph x _ _).mp (hgraph i u w)), ?_⟩
      change ‖z' + T a - z'‖ ≤ δ * ‖u‖ * ‖housingSoftIso x R d.ζ w‖
      rw [add_sub_cancel_left, (housingSoftIso x R d.ζ).norm_map]
      have hnorm : ‖a‖ = ‖u‖ * ‖w‖ := by
        dsimp only [a, housingGridPair]
        rw [x.J.norm_map, pairNorm, (housingLevelBodyIso v hv).norm_map,
          (housingLevelInclusion i).norm_map, (housingCutToLowFock x R d.ζ).norm_map]
      rw [mul_assoc, ← hnorm]
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _)) }
  let B := housingHighBody_of_digits G v hv
    (fun r w => ((heval r.1 (ket r.2) w).trans (housingGridPair_ket v hv r.1 r.2 w)).symm) hr
  let E : HousingGraphDefect G hR := ⟨T, hT, fun r w => by
    change Graph (housingMassSpectrum x).operator
      (x.J (housingGridColumnAt v hv r.1.val (ket r.2) (housingSoftIso x R d.ζ w))) _
    unfold housingGridColumn housingPhysicalColumn
    change Graph (housingMassSpectrum x).operator _
      (x.J (raised d R r.1.val • housingGridColumnAt v hv r.1.val (ket r.2) (housingSoftIso x R d.ζ w) +
        housingGridColumnAt v hv r.1.val (ket r.2)
          (housingSoftIso x R d.ζ (housingSoftEnergy x R d.ζ hR w))) +
        T (x.J (housingGridColumnAt v hv r.1.val (ket r.2) (housingSoftIso x R d.ζ w))) -
        P (x.J (housingGridColumnAt v hv r.1.val (ket r.2) (housingSoftIso x R d.ζ w))))
    simp only [heval r.1]
    exact hgraph r.1 (ket r.2) w⟩
  exact ⟨G, housingTensor_of_highBody G hf B E, rfl, heval⟩

/-- A weighted comparison on one complete installed product supplies the
physical defect for the canonical housing built from the chosen columns. -/
theorem exists_housing_of_gridPair_weighted (hf : Assigned x f) (hR : 0 < R)
    (v : LevelIndex d R s₀ → (housingHighFock x R).E) (hv : Orthonormal ℂ v)
    (hr : ∀ r (w : (housingSoftSpace x R d.ζ).E),
      (housingFrequencySplit x R).pair (v r) (housingCutToLowFock x R d.ζ w) ∈ hardRow p x M.first)
    {K L : Hilbert} (V : Iso K x.H) (grid : Between K x.H)
    (u : ∀ s : Fin (s₀+1), (Level d R s.val).E → (housingSoftSpace x R d.ζ).E → K.E)
    (hu : ∀ s a w, V (u s a w) = x.J (housingGridPair v hv s a w))
    (hgrid : ∀ s a w, grid (u s a w) = x.J (raised d R s.val • housingGridPair v hv s a w +
      housingGridPair v hv s a (housingSoftEnergy x R d.ζ hR w)))
    (P Q : Op x.H) (hQ : 0 ≤ Q) (hQnorm : ‖Q‖ ≤ C * loan d.ζ R ^ (-3 / 2 : ℝ))
    (W : Between K L) {ε B η : ℝ} (hε : 0 ≤ ε) (hB : ‖W‖ ≤ B) (hη : 0 ≤ η)
    (hbudget : ε * B + η ≤ δ)
    (hgraph : ∀ z, ∃ y, Graph (housingMassSpectrum x).operator (V z) y ∧
      ‖y - (grid z - P (V z))‖ ≤ ε * ‖W z‖)
    (hpin : ∀ z, ‖Q (V z) - P (V z)‖ ≤ η * ‖z‖) :
    ∃ G : Housing M d R s₀ C δ, ∃ _H : HousingTensor G,
      G.correction = Q ∧ ∀ (s : Fin (s₀+1)) a (w : (housingSoftSpace x R d.ζ).E),
        G.V s.val a (housingSoftIso x R d.ζ w) = housingGridPair v hv s a w := by
  obtain ⟨D, hD, hg⟩ := exists_housingPlacedDefect_of_weight V grid P Q W hε hB hη hbudget hgraph hpin
  refine exists_housing_of_gridPair hf hR v hv hr Q D hQ hQnorm hD (fun s a w => ?_)
  simpa only [hu s a w, hgrid s a w] using hg (u s a w)

end QG.Scalar.Records
