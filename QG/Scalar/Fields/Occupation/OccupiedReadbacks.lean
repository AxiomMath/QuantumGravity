import QG.Scalar.Fields.Occupation.OccupiedSlowSandwich

/-! Construct the occupied unitaries from the physical row inputs and
retain their original slab and boundary readbacks. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped Classical

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open OuterLowCountInstalled ScalarConversion

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 1300000

/-- The widened energy projection in the anchor class readback leaves
the manuscript generator unchanged when the outer cutoff is supported
on that window. -/
theorem anchorGenerator_window (W : Canonical.RadialDelay.Windows) (start δ : ℝ)
    (χ π : ℝ → ℂ) (hπ : IsBoundedBorel π) {J : Set ℝ} (hJ : MeasurableSet J)
    (hπJ : ∀ e ∉ J, π e = 0) (near shell : Op x.H) (clip : ℝ → ℝ)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    let H := anchorGenerator W start δ χ π near shell clip hψ
    x.F.energy.P J * H * x.F.energy.P J = H := by
  intro H
  let E := x.F.energy
  let Q := E.P J
  let P := occupiedCarrier x W start
  let M := E.bounded π
  let B := anchorNearby W start π near
  let G := P * E.bounded χ * shell * E.bounded χ * P
  let T := B * cfc clip G * B
  have hSym : ind J * π = π := by
    funext e
    by_cases he : e ∈ J
    · simp [ind, he]
    · simp [ind, he, hπJ e he]
  have hQM : Q * M = M := by
    apply ContinuousLinearMap.ext
    intro v
    change E.P J (E.bounded π v) = E.bounded π v
    rw [← boundedInd E hJ, boundedMul E (indBB hJ) hπ, hSym]
  have hMQ : M * Q = M := by
    apply ContinuousLinearMap.ext
    intro v
    change E.bounded π (E.P J v) = E.bounded π v
    rw [← boundedInd E hJ, boundedMul E hπ (indBB hJ), mul_comm π, hSym]
  have hQB : Q * B = B := by
    change Q * (M * P * near * P * M) = M * P * near * P * M
    simp only [← mul_assoc, hQM]
  have hBQ : B * Q = B := by
    change (M * P * near * P * M) * Q = M * P * near * P * M
    rw [mul_assoc _ M Q, hMQ]
  have hT : Q.comp (T.comp Q) = T := by
    change Q * (T * Q) = T
    calc
      Q * (T * Q) = (Q * B) * cfc clip G * (B * Q) := by simp only [T, mul_assoc]
      _ = T := by rw [hQB, hBQ]
  have hPhase (t : ℝ) (v : x.H.E) : Q (E.bounded (wave t) v) = E.bounded (wave t) (Q v) := by
    change E.P J (E.bounded (wave t) v) = E.bounded (wave t) (E.P J v)
    rw [← boundedInd E hJ, boundedMul E (indBB hJ) (waveBB t),
      boundedMul E (waveBB t) (indBB hJ), mul_comm]
  change Q.comp ((relativeEntry_countAverage E δ T hψ).comp Q) = relativeEntry_countAverage E δ T hψ
  rw [relativeEntry_countAverage_compression E δ Q Q T hψ hPhase hPhase, hT]

/-- The original three anchor classes require bounded self-adjoint nearby
rows and bounded self-adjoint anchored shell sums on their windows. -/
theorem exists_installedAnchor (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (J : Fin 3 → ℕ → Set ℝ) (hJ : ∀ i j, MeasurableSet (J i j))
    (hJd : ∀ i, Pairwise fun j k => Disjoint (J i j) (J i k))
    (b δ : Fin 3 → ℕ → ℝ) (χ π : Fin 3 → ℕ → ℝ → ℂ)
    (hχ : ∀ i j, IsBoundedBorel (χ i j)) (hπ : ∀ i j, IsBoundedBorel (π i j))
    (hχr : ∀ i j z, star (χ i j z) = χ i j z)
    (hπr : ∀ i j z, star (π i j z) = π i j z)
    (near shell : Fin 3 → ℕ → Op x.H) (hN : ∀ i j, IsSelfAdjoint (near i j))
    (hS : ∀ i j, IsSelfAdjoint (shell i j)) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (hψr : ∀ t, star (ψ t) = ψ t) :
    ∃ A : InstalledAnchor (x := x) W start,
      A.window = J ∧ A.scale = b ∧ A.delta = δ ∧ A.chi = χ ∧ A.pi = π ∧
      A.near = near ∧ A.shells = shell ∧ A.weight = ψ := by
  let G (i : Fin 3) (j : ℕ) := anchorGenerator W start (δ i j) (χ i j) (π i j)
    (near i j) (shell i j) (anchorClip (b i j)) hψ
  have hG (i : Fin 3) (j : ℕ) : IsSelfAdjoint (G i j) :=
    anchorGenerator_selfAdjoint W start _ _ _ (hχ i j) (hπ i j) (hχr i j) (hπr i j)
      _ _ (hN i j) (hS i j) _ hψ hψr
  choose U hU using fun i => anchorColour_construct (J i) (hJ i) (hJd i) (G i) (hG i) (-c.hbar⁻¹)
  exact ⟨⟨J,hJ,b,δ,χ,π,hπ,near,shell,ψ,hψ,U,hU⟩, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- For every slow maximum block the tail uses precisely the shell
threshold from Volume I. Shell rows are bounded on that block's count. -/
def correctedShellTail (R : ℝ) (r : ℕ → ℝ) (K : ℕ → Op x.H) : Op x.H :=
  ∑' j, if R * Real.exp (Real.log R ^ (3/4 : ℝ)) ≤ r j then K j else 0

theorem correctedShellTail_selfAdjoint (R : ℝ) (r : ℕ → ℝ) (K : ℕ → Op x.H)
    (hK : ∀ j, IsSelfAdjoint (K j)) : IsSelfAdjoint (correctedShellTail R r K) := by
  unfold IsSelfAdjoint correctedShellTail
  rw [tsum_star]
  congr 1
  funext j
  split
  · exact (hK j).star_eq
  · exact star_zero _

private theorem slowBand_selfAdjoint (W : Canonical.RadialDelay.Windows) (start R : ℝ)
    (near shell : Op x.H) (hN : IsSelfAdjoint near) (hS : IsSelfAdjoint shell) :
    IsSelfAdjoint (slowBandGenerator W start R near shell) := by
  let P := slowBandProjection (x := x) W start R
  have hP : IsSelfAdjoint P :=
    (Canonical.CellRegion.shellSetProjection_projection x _ _ _).1
  change IsSelfAdjoint ((P * near * P) * shell * (P * near * P))
  simp only [IsSelfAdjoint, star_mul, hP.star_eq, hN.star_eq, hS.star_eq, mul_assoc]

/-- Column of the original slow generator compressed to one bounded slab
or to one full boundary window. -/
def slowCompressionTerm (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (R : ℕ → ℝ) (near shell : ℕ → Op x.H) (J : Set ℝ) (j : ℕ) : Op x.H :=
  x.F.energy.P J * slowBandGenerator W start (R j) (near j) (shell j) * x.F.energy.P J

private theorem slowCompressionTerm_selfAdjoint (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (R : ℕ → ℝ) (near shell : ℕ → Op x.H) {J : Set ℝ} (hJ : MeasurableSet J) (j : ℕ)
    (hN : IsSelfAdjoint (near j)) (hS : IsSelfAdjoint (shell j)) :
    IsSelfAdjoint (slowCompressionTerm W start R near shell J j) := by
  have hP := (x.F.energy.symm J hJ).star_eq
  have hT := (slowBand_selfAdjoint W start (R j) _ _ hN hS).star_eq
  simp only [IsSelfAdjoint, slowCompressionTerm, star_mul, hP, hT, mul_assoc]

private theorem slowCompression_read (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (R : ℕ → ℝ) (near shell : ℕ → Op x.H) (J : Set ℝ)
    (hSum : Summable (slowCompressionTerm W start R near shell J)) :
    SlowBlockRead W start R near shell J (∑' j, slowCompressionTerm W start R near shell J j) := by
  intro v
  exact hSum.hasSum.mapL (ContinuousLinearMap.apply ℂ x.H.E v)

private theorem slowCompression_selfAdjoint (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (R : ℕ → ℝ) (near shell : ℕ → Op x.H) {J : Set ℝ} (hJ : MeasurableSet J)
    (hN : ∀ j, IsSelfAdjoint (near j)) (hS : ∀ j, IsSelfAdjoint (shell j)) :
    IsSelfAdjoint (∑' j, slowCompressionTerm W start R near shell J j) := by
  unfold IsSelfAdjoint
  rw [tsum_star]
  congr 1
  funext j
  exact (slowCompressionTerm_selfAdjoint W start R near shell hJ j (hN j) (hS j)).star_eq

private theorem slowCompression_apply_in (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (R : ℕ → ℝ) (near shell : ℕ → Op x.H) {J : Set ℝ} (hJ : MeasurableSet J)
    (hK : Summable (slowCompressionTerm W start R near shell J)) (v : x.H.E) :
    x.F.energy.P J ((∑' j, slowCompressionTerm W start R near shell J j) v) =
      (∑' j, slowCompressionTerm W start R near shell J j) v := by
  let P := x.F.energy.P J
  have hP (z : x.H.E) : P (P z) = P z := by
    have hp : P * P = P := by rw [← x.F.energy.inter J J hJ hJ, inter_self]
    exact DFunLike.congr_fun hp z
  have hS := slowCompression_read W start R near shell J hK v
  exact (hS.mapL P).unique (hS.congr_fun fun j => hP _)

private theorem boundaryDiagonal_selfAdjoint (b : ℝ) (hb : 0 < b) (j : ℕ) (K : Op x.H)
    (hK : IsSelfAdjoint K) :
    IsSelfAdjoint (conversionBoundaryDiagonal x.F.energy b j K) := by
  obtain ⟨hI, _, _, _⟩ := rareReturn_outerDyadicSlab_laws hb
  obtain ⟨hJ, _, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hb
  have hL := (x.F.energy.symm _ ((hJ j).inter (hI j))).star_eq
  have hR := (x.F.energy.symm _ ((hJ j).inter (hI (j+1)))).star_eq
  simp only [IsSelfAdjoint, conversionBoundaryDiagonal, star_add, star_mul,
    hL, hR, hK.star_eq, mul_assoc]

private theorem boundaryDiagonal_compress (b : ℝ) (hb : 0 < b) (j : ℕ) (K : Op x.H) :
    let P := x.F.energy.P (rareReturn_outerDyadicBoundaryWindow b j)
    P * conversionBoundaryDiagonal x.F.energy b j K * P =
      conversionBoundaryDiagonal x.F.energy b j K := by
  intro P
  let J := rareReturn_outerDyadicBoundaryWindow b j
  let I := rareReturn_outerDyadicSlab b
  let Q (k : ℕ) := x.F.energy.P (J ∩ I k)
  obtain ⟨hI, _, _, _⟩ := rareReturn_outerDyadicSlab_laws hb
  obtain ⟨hJ, _, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hb
  have hL (k : ℕ) : P * Q k = Q k := by
    change x.F.energy.P J * x.F.energy.P (J ∩ I k) = _
    rw [← x.F.energy.inter _ _ (hJ j) ((hJ j).inter (hI k)), inter_eq_right.mpr inter_subset_left]
  have hR (k : ℕ) : Q k * P = Q k := by
    change x.F.energy.P (J ∩ I k) * x.F.energy.P J = _
    rw [← x.F.energy.inter _ _ ((hJ j).inter (hI k)) (hJ j), inter_eq_left.mpr inter_subset_left]
  change P * (Q j * K * Q j + Q (j+1) * K * Q (j+1)) * P = _
  simp only [mul_add, add_mul, mul_assoc, hR]
  rw [← mul_assoc P (Q j), hL, ← mul_assoc P (Q (j+1)), hL]
  rfl

/-- Assemble the original diagonal slabs and signed boundary correction
directly from the bounded slow rows. The two compressions use the same
nearby and corrected-shell operators throughout. -/
theorem exists_installedSlow (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (R : ℕ → ℝ) (near shell : ℕ → Op x.H) (b : ℝ) (hb : 0 < b)
    (hN : ∀ j, IsSelfAdjoint (near j)) (hS : ∀ j, IsSelfAdjoint (shell j))
    (hSlab : ∀ j, Summable (slowCompressionTerm W start R near shell (rareReturn_outerDyadicSlab b j)))
    (hBoundary : ∀ j, Summable (slowCompressionTerm W start R near shell
      (rareReturn_outerDyadicBoundaryWindow b j))) :
    ∃ S : InstalledSlow (x := x) W start, S.R = R ∧ S.near = near ∧ S.shells = shell ∧ S.b = b := by
  let E := x.F.energy
  let I := rareReturn_outerDyadicSlab b
  let J := rareReturn_outerDyadicBoundaryWindow b
  let K (j : ℕ) := ∑' k, slowCompressionTerm W start R near shell (I j) k
  let L (j : ℕ) := ∑' k, slowCompressionTerm W start R near shell (J j) k
  let Ldiag (j : ℕ) := conversionBoundaryDiagonal E b j (L j)
  obtain ⟨hI, hId, hCover, _⟩ := rareReturn_outerDyadicSlab_laws hb
  obtain ⟨hJ, hJd, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hb
  have hK (j : ℕ) : IsSelfAdjoint (K j) := slowCompression_selfAdjoint W start R near shell (hI j) hN hS
  have hL (j : ℕ) : IsSelfAdjoint (L j) := slowCompression_selfAdjoint W start R near shell (hJ j) hN hS
  have hLd (j : ℕ) : IsSelfAdjoint (Ldiag j) := boundaryDiagonal_selfAdjoint b hb j _ (hL j)
  obtain ⟨G, U, hStone, _, _, hRead⟩ := rareReturn_outer_slab_stone E I hI hId hCover K hK
  obtain ⟨C, _, _, hC⟩ := rareReturn_outer_boundary_stone E J hJ hJd L Ldiag hL hLd (-c.hbar⁻¹)
  have hSand (j : ℕ) : E.P (J j) * Ldiag j * E.P (J j) = Ldiag j :=
    boundaryDiagonal_compress b hb j (L j)
  have hSRead (j : ℕ) (v : x.H.E) (hv : E.P (I j) v = v) : Graph G.operator v (K j v) := by
    have h := hRead j v hv
    change Graph G.operator v (E.P (I j) (K j (E.P (I j) v))) at h
    rw [hv, slowCompression_apply_in W start R near shell (hI j) (hSlab j) v] at h
    exact h
  exact ⟨⟨R, near, shell, b, hb, K, L, G, U, C, hStone,
    (fun j => slowCompression_read W start R near shell _ (hSlab j)),
    (fun j => slowCompression_read W start R near shell _ (hBoundary j)),
    hSRead, fun u => by
      simpa only [windowBoundaryDifference, hSand] using hC u⟩, rfl, rfl, rfl, rfl⟩

end QG.Scalar.Fields.OccupiedSandwich
