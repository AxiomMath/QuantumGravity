import QG.Scalar.Fields.Returns.Closing.RareReturnFilteredSplit

/-! The installed-map correction on the ordinary single and quadratic columns. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private undilate_free from QG.Scalar.Fields.Returns.Closing.RareReturnWord

/-- The difference of the actual assigned identification and the ordinary
identification, read in the final comoving coordinate. -/
def rareReturn_mapDefect {c : Constants} (x : Realized c) (L : ℝ) (v : x.H.E) : x.H.E :=
  (x.F.scaling L).symm (x.energyMap (x.J v) - v)

/-- The corrections at the two opening dates use the same assigned map.
Only the first correction undergoes the signed free flight. -/
def rareReturn_twoKickMapDefect {c : Constants} (x : Realized c)
    (L T : ℝ) (u v : x.H.E) : x.H.E :=
  x.F.free T (rareReturn_mapDefect x L u) + rareReturn_mapDefect x L v

/-- The registered derivative is the bare closed quadratic column and the
two actual map defects. The map defect on the single occupations is where
the prescribed splitting-gap column must be supplied. -/
theorem rareReturn_exitDerivative_mapDefects {c : Constants} {x : Realized c}
    {factors : Factors x} (hAssigned : Assigned x factors) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) :
    let g₁ := L • dilate L (amplitude c.hbar z)
    let g₂ := L • dilate L (-freeFlight T (amplitude c.hbar z))
    let Q₁ := (A.form (shift g₁)).quadraticPart
    let Q₂ := (A.form (shift g₂)).quadraticPart
    let τ := ((-1 / c.hbar : ℝ) : ℂ) * Complex.I
    ∃ a₁ a₂ q₁ q₂ : x.H.E,
      S.wave 1 a₁ =ᵐ[volume] rareSingleSector g₁ ∧ (∀ n, n ≠ 1 → S.wave n a₁ =ᵐ[volume] 0) ∧
      S.wave 1 a₂ =ᵐ[volume] rareSingleSector g₂ ∧ (∀ n, n ≠ 1 → S.wave n a₂ =ᵐ[volume] 0) ∧
      Graph (Q₁.stoneSpectrum S B).operator S.vac q₁ ∧ (∀ n, n ≠ 2 → S.wave n q₁ =ᵐ[volume] 0) ∧
      Graph (Q₂.stoneSpectrum S B).operator S.vac q₂ ∧ (∀ n, n ≠ 2 → S.wave n q₂ =ᵐ[volume] 0) ∧
      rareReturn_exitDerivative w (closingPulse c T z hz) L =
        (x.F.scaling L).symm (τ • (x.F.free (L*T) q₁ + q₂)) +
          rareReturn_twoKickMapDefect x L T a₁ a₂ +
          rareReturn_twoKickMapDefect x L T (τ • q₁) (τ • q₂) := by
  intro g₁ g₂ Q₁ Q₂ τ
  obtain ⟨a₁, a₂, q₁, q₂, ha₁, ha₁₀, ha₂, ha₂₀, hq₁, hq₁₀, hq₂, hq₂₀, hDeriv⟩ :=
    rareReturn_exitDerivative_opening_columns hAssigned w A S B hx z hz T hL
  refine ⟨a₁, a₂, q₁, q₂, ha₁, ha₁₀, ha₂, ha₂₀, hq₁, hq₁₀, hq₂, hq₂₀, ?_⟩
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hClose : g₂ = -freeFlight (L*T) g₁ := by
    funext k i
    simp only [g₁, g₂, freeFlight, dilate, Pi.smul_apply, Pi.neg_apply, Complex.real_smul,
      norm_smul, Real.norm_of_nonneg hL.le]
    rw [show T * (L * ‖k‖) = L * T * ‖k‖ by ring]
    ring
  have hSingle : x.F.free (L*T) a₁ + a₂ = 0 := by
    change S.wave 1 a₂ =ᵐ[volume] rareSingleSector g₂ at ha₂
    rw [hClose] at ha₂
    rw [hF]
    exact rareReturn_single_cancel S c.quantum (L*T) (line_valid (dilate_valid hL hz.1) L)
      ha₁ ha₂ ha₁₀ ha₂₀
  let D := (x.F.scaling L).symm
  let U := x.J.trans x.energyMap
  let F := x.F.free (L*T)
  let R := x.F.free T
  have hWait (v : x.H.E) : R (D v) = D (F v) := (undilate_free S hF hL T v).symm
  change rareReturn_exitDerivative w (closingPulse c T z hz) L =
    R (D (U (a₁ + τ • q₁))) + D (U (a₂ + τ • q₂)) at hDeriv
  change rareReturn_exitDerivative w (closingPulse c T z hz) L =
    D (τ • (F q₁ + q₂)) + (R (D (U a₁ - a₁)) + D (U a₂ - a₂)) +
      (R (D (U (τ • q₁) - τ • q₁)) + D (U (τ • q₂) - τ • q₂))
  have hCancel : F a₁ = -a₂ := eq_neg_of_add_eq_zero_left hSingle
  rw [hDeriv]
  simp only [hWait, map_add, map_sub, map_smul, smul_add, hCancel, map_neg]
  abel

private theorem filteredPair_eq_sum {c : Constants} {x : Realized c} (S : Sectors x.H)
    (d : History) (hd : closing c d) (D : RareGapCut) (L : ℝ) {vA vG : x.H.E}
    (hA : S.wave 2 vA =ᵐ[volume] filteredRarePairSector c d (rareShearFilter x.θ.boundary.cut.cut L) 0)
    (hG : S.wave 2 vG =ᵐ[volume] filteredRarePairSector c d 0 (rareGapFilter x.θ.boundary.cut.cut D L))
    (hA₀ : ∀ n, n ≠ 2 → S.wave n vA =ᵐ[volume] 0)
    (hG₀ : ∀ n, n ≠ 2 → S.wave n vG =ᵐ[volume] 0) :
    rareReturn_filteredPairColumn S d hd D L = vA + vG := by
  obtain ⟨hp, hp₀⟩ := rareReturn_filteredPairColumn_spec S d hd D L
  apply S.ext
  intro n
  refine EventuallyEq.trans ?_ (S.wave_add n vA vG).symm
  by_cases hn : n = 2
  · subst n
    exact hp.trans ((EventuallyEq.of_eq (filteredRarePairSector_split c d _ _)).trans (hA.add hG).symm)
  · refine (hp₀ n hn).trans ?_
    simpa only [add_zero] using ((hA₀ n hn).add (hG₀ n hn)).symm

/-- The first-order installed splitting column on the two actual opening
singles. `a₁` and `a₂` include the original laboratory scale factor. -/
def RareReturnGapColumnEstimate {c : Constants} (x : Realized c) (S : Sectors x.H)
    (d : History) (D : RareGapCut) (L T p M : ℝ) (a₁ a₂ : x.H.E) : Prop :=
  ∃ vG : x.H.E,
    S.wave 2 vG =ᵐ[volume] filteredRarePairSector c d 0 (rareGapFilter x.θ.boundary.cut.cut D L) ∧
    (∀ n, n ≠ 2 → S.wave n vG =ᵐ[volume] 0) ∧
    x.F.energy.graphBound p (rareReturn_twoKickMapDefect x L T a₁ a₂ - vG) (M/L)

/-- The prescribed gap column and the shear-column and quadratic-map
estimates imply the comparison with the canonical filtered pair at a fixed
scale. No estimate on the size of an ordinary opening single is lost. -/
theorem rareReturn_filtered_pair_of_mapDefects {c : Constants} {x : Realized c}
    (S : Sectors x.H) (w : Field x) (d : History) (hd : closing c d) (D : RareGapCut)
    (L T p M₁ M₂ M₃ : ℝ) {a₁ a₂ b₁ b₂ bare vA : x.H.E}
    (hDeriv : rareReturn_exitDerivative w d L =
      bare + rareReturn_twoKickMapDefect x L T a₁ a₂ + rareReturn_twoKickMapDefect x L T b₁ b₂)
    (hA : S.wave 2 vA =ᵐ[volume] filteredRarePairSector c d (rareShearFilter x.θ.boundary.cut.cut L) 0)
    (hA₀ : ∀ n, n ≠ 2 → S.wave n vA =ᵐ[volume] 0)
    (hBare : x.F.energy.graphBound p (bare - vA) (M₁/L))
    (hGap : RareReturnGapColumnEstimate x S d D L T p M₂ a₁ a₂)
    (hQuad : x.F.energy.graphBound p (rareReturn_twoKickMapDefect x L T b₁ b₂) (M₃/L)) :
    x.F.energy.graphBound p (rareReturn_exitDerivative w d L - rareReturn_filteredPairColumn S d hd D L)
      ((M₁ + M₂ + M₃)/L) := by
  obtain ⟨vG, hG, hG₀, hGap⟩ := hGap
  obtain ⟨u, hu, hnu⟩ := hBare
  obtain ⟨v, hv, hnv⟩ := hGap
  obtain ⟨z, hz, hnz⟩ := hQuad
  refine ⟨u + v + z, ?_, ?_⟩
  · rw [hDeriv, filteredPair_eq_sum S d hd D L hA hG hA₀ hG₀]
    have h := graphMem.mpr ((x.F.energy.power p).graph.add_mem
      ((x.F.energy.power p).graph.add_mem (graphMem.mp hu) (graphMem.mp hv)) (graphMem.mp hz))
    change Graph (x.F.energy.power p) (bare - vA + (rareReturn_twoKickMapDefect x L T a₁ a₂ - vG) +
      rareReturn_twoKickMapDefect x L T b₁ b₂) (u + v + z) at h
    convert h using 1
    abel
  · calc
      _ ≤ ‖u‖ + ‖v‖ + ‖z‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ M₁/L + M₂/L + M₃/L := add_le_add (add_le_add hnu hnv) hnz
      _ = _ := by simp only [add_div]

end QG.Scalar.Fields
