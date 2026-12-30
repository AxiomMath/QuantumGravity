import QG.Scalar.Fields.Occupation.OccupiedAnchorSandwich

/-! Occupied slow blocks, the signed boundary product and the fixed law
of the installed five-factor outer word. -/

noncomputable section

open MeasureTheory Set NormedSpace
open scoped Classical

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open OuterLowCountInstalled ScalarConversion QG.Canonical.CellRegion
open private carrier_perm from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private occupied_soft_spectral_sum_fixes from QG.Scalar.Fields.Occupation.OccupiedSoftSlabs
open private exp_fixed_of_apply_zero from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion

variable {c : Constants} {x : Realized c}

/-- The extra maximum, count and energy tests imposed on the occupied
carrier by the slow block of radius `R`. -/
def slowBand (W : Canonical.RadialDelay.Windows) (start R : ℝ) (n : ℕ) : Set (Shell n) :=
  {k | carrier c W start k ∧
    (∃ i, 1 / R ≤ Canonical.RadialDelay.legEnergy c (k i)) ∧
    (∀ i, Canonical.RadialDelay.legEnergy c (k i) < 2 / R) ∧
    (n : ℝ) ≤ R ^ (2 + 1/32 : ℝ) ∧
    Canonical.RadialDelay.energy c k ∈
      Icc (R * Real.exp (-(Real.log R ^ (5/8 : ℝ))))
        (R * Real.exp (Real.log R ^ (5/8 : ℝ)))}

private theorem slowBand_measurable (W : Canonical.RadialDelay.Windows) (start R : ℝ) (n : ℕ) :
    MeasurableSet (slowBand (c := c) W start R n) := by
  have hLeg (i : Fin n) : Measurable fun k : Shell n =>
      Canonical.RadialDelay.legEnergy c (k i) :=
    (legEnergy_measurable c).comp (measurable_pi_apply i)
  have hLower : MeasurableSet {k : Shell n | ∃ i, 1 / R ≤ Canonical.RadialDelay.legEnergy c (k i)} := by
    rw [show {k : Shell n | ∃ i, 1 / R ≤ Canonical.RadialDelay.legEnergy c (k i)} =
      ⋃ i : Fin n, (fun k : Shell n => Canonical.RadialDelay.legEnergy c (k i)) ⁻¹' Ici (1/R) by
        ext k; simp]
    exact MeasurableSet.iUnion fun i => (hLeg i) measurableSet_Ici
  have hUpper : MeasurableSet {k : Shell n | ∀ i, Canonical.RadialDelay.legEnergy c (k i) < 2 / R} := by
    rw [show {k : Shell n | ∀ i, Canonical.RadialDelay.legEnergy c (k i) < 2 / R} =
      ⋂ i : Fin n, (fun k : Shell n => Canonical.RadialDelay.legEnergy c (k i)) ⁻¹' Iio (2/R) by
        ext k; simp]
    exact MeasurableSet.iInter fun i => (hLeg i) measurableSet_Iio
  exact (carrier_measurable c W start n).inter
    (hLower.inter (hUpper.inter ((MeasurableSet.const _).inter ((energy_measurable c n) measurableSet_Icc))))

private theorem slowBand_perm (W : Canonical.RadialDelay.Windows) (start R : ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ slowBand (c := c) W start R n ↔ k ∈ slowBand (c := c) W start R n := by
  have hEnergy : Canonical.RadialDelay.energy c (k ∘ σ) = Canonical.RadialDelay.energy c k := by
    simp only [Canonical.RadialDelay.energy, freeTotal_time, Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => c.hbar * ‖k i‖)]
  have hLower : (∃ i, 1 / R ≤ Canonical.RadialDelay.legEnergy c (k (σ i))) ↔
      ∃ i, 1 / R ≤ Canonical.RadialDelay.legEnergy c (k i) := by
    constructor
    · rintro ⟨i, hi⟩; exact ⟨σ i, hi⟩
    · rintro ⟨i, hi⟩; exact ⟨σ.symm i, by simpa only [Equiv.apply_symm_apply] using hi⟩
  have hUpper : (∀ i, Canonical.RadialDelay.legEnergy c (k (σ i)) < 2 / R) ↔
      ∀ i, Canonical.RadialDelay.legEnergy c (k i) < 2 / R := by
    constructor
    · intro h i; simpa only [Equiv.apply_symm_apply] using h (σ.symm i)
    · intro h i; exact h (σ i)
  simp only [slowBand, mem_ofPred_eq, carrier_perm, hEnergy, Function.comp_apply, hLower, hUpper]

/-- Exact multiplication projection on the full occupied slow block. -/
def slowBandProjection (W : Canonical.RadialDelay.Windows) (start R : ℝ) : Op x.H :=
  shellSetProjection x (slowBand (c := c) W start R) (slowBand_measurable W start R) (slowBand_perm W start R)

theorem slowBandProjection_carrier (W : Canonical.RadialDelay.Windows) (start R : ℝ)
    (v : x.H.E) :
    slowBandProjection W start R (occupiedCarrier x W start v) = slowBandProjection W start R v := by
  apply wave_extensionality x.F
  intro n
  let S := slowBand (c := c) W start R
  let hm := slowBand_measurable (c := c) W start R
  let hp := slowBand_perm (c := c) W start R
  filter_upwards [shellSetProjection_wave x S hm hp n (occupiedCarrier x W start v),
    occupiedCarrier_read W start n v, shellSetProjection_wave x S hm hp n v] with k h₁ h₂ h₃
  change x.F.wave n (shellSetProjection x S hm hp (occupiedCarrier x W start v)) k =
    x.F.wave n (shellSetProjection x S hm hp v) k
  rw [h₁, h₃, h₂]
  by_cases h : k ∈ S n
  · have hc : carrier c W start k := h.1
    simp only [h, hc, ite_true]
  · simp only [h, ite_false]

/-- The block of the full slow generator with the nearby test and the
shell tail in their manuscript order. -/
def slowBandGenerator (W : Canonical.RadialDelay.Windows) (start R : ℝ)
    (near shells : Op x.H) : Op x.H :=
  let P := slowBandProjection (x := x) W start R
  let B := P * near * P
  B * shells * B

theorem slowBandGenerator_off (W : Canonical.RadialDelay.Windows) (start R : ℝ)
    (near shells : Op x.H) {v : x.H.E} (hv : occupiedCarrier x W start v = 0) :
    slowBandGenerator W start R near shells v = 0 := by
  let P := slowBandProjection (x := x) W start R
  let B := P * near * P
  have hP : P v = 0 := by
    rw [← slowBandProjection_carrier W start R v, hv, map_zero]
  change (B * shells) (P (near (P v))) = 0
  simp only [hP, map_zero]

/-- A bounded energy compression reads the strong sum of the original
maximum blocks on that energy interval. Each `shells j` is the shell sum
starting at the threshold of maximum block `j`. -/
def SlowBlockRead (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (R : ℕ → ℝ) (near shells : ℕ → Op x.H) (J : Set ℝ) (K : Op x.H) : Prop :=
  ∀ v, HasSum (fun j =>
    x.F.energy.P J (slowBandGenerator W start (R j) (near j) (shells j) (x.F.energy.P J v))) (K v)

private theorem slowLocal_off (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (R : ℕ → ℝ) (near shells : ℕ → Op x.H) {J : Set ℝ} (hJ : MeasurableSet J)
    {K : Op x.H} (hK : SlowBlockRead W start R near shells J K)
    {v : x.H.E} (hv : occupiedCarrier x W start v = 0) : K v = 0 := by
  have hComp : occupiedCarrier x W start (x.F.energy.P J v) = 0 := by
    have h := DFunLike.congr_fun (occupiedCarrier_energy_commute W start hJ).eq v
    change occupiedCarrier x W start (x.F.energy.P J v) =
      x.F.energy.P J (occupiedCarrier x W start v) at h
    rw [h, hv, map_zero]
  have hSum := hK v
  simp only [slowBandGenerator_off W start _ _ _ hComp, map_zero] at hSum
  exact hSum.unique hasSum_zero

/-- The slow factor read at its actual diagonal Stone group and ordered
boundary correction. Local operators are identified on the very same
maximum blocks for the slab and for the full boundary. -/
structure InstalledSlow (W : Canonical.RadialDelay.Windows) (start : ℝ) where
  R : ℕ → ℝ
  near : ℕ → Op x.H
  shells : ℕ → Op x.H
  b : ℝ
  positive : 0 < b
  slab : ℕ → Op x.H
  boundary : ℕ → Op x.H
  generator : Spectrum x.H
  flow : ℝ → Unitary x.H x.H
  correction : Unitary x.H x.H
  stone : Stone generator flow
  slabBlocks : ∀ j, SlowBlockRead W start R near shells (rareReturn_outerDyadicSlab b j) (slab j)
  boundaryBlocks : ∀ j,
    SlowBlockRead W start R near shells (rareReturn_outerDyadicBoundaryWindow b j) (boundary j)
  slabRead : ∀ j v, x.F.energy.P (rareReturn_outerDyadicSlab b j) v = v →
    Graph generator.operator v (slab j v)
  boundaryRead : ∀ v, HasSum (fun j =>
    windowBoundaryDifference (x := x) x.F.energy b (-c.hbar⁻¹) boundary j v) (correction v - v)

def InstalledSlow.map {W : Canonical.RadialDelay.Windows} {start : ℝ}
    (S : InstalledSlow (x := x) W start) : Unitary x.H x.H :=
  S.correction.trans (S.flow (-c.hbar⁻¹))

theorem InstalledSlow.sandwich {W : Canonical.RadialDelay.Windows} {start : ℝ}
    (S : InstalledSlow (x := x) W start) : ∀ v,
    S.map v - v = occupiedCarrier x W start (S.map (occupiedCarrier x W start v) -
      occupiedCarrier x W start v) := by
  apply rareReturn_occupied_sandwich_of_complement_fixed (occupiedCarrier_project W start)
  intro v hv
  let E := x.F.energy
  let P := occupiedCarrier x W start
  let I := rareReturn_outerDyadicSlab S.b
  let J := rareReturn_outerDyadicBoundaryWindow S.b
  let t := -c.hbar⁻¹
  obtain ⟨hI, hId, hCover, _⟩ := rareReturn_outerDyadicSlab_laws S.positive
  obtain ⟨hJ, _, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws S.positive
  have hKer {A : Set ℝ} (hA : MeasurableSet A) (u : x.H.E) (hu : P u = 0) : P (E.P A u) = 0 := by
    have h := DFunLike.congr_fun (occupiedCarrier_energy_commute W start hA).eq u
    change P (E.P A u) = E.P A (P u) at h
    rw [h, hu, map_zero]
  have hFlow := occupied_soft_spectral_sum_fixes (S.flow t) I hI hId v fun j => by
    have hproj := outer_projection_of_subset E (hI j) (hI j) Subset.rfl v
    have hz := slowLocal_off W start S.R S.near S.shells (hI j) (S.slabBlocks j) (hKer (hI j) v hv)
    exact (rareReturn_outer_stone_fixes_kernel S.stone (hz ▸ S.slabRead j _ hproj) t).1
  change (⋃ j, I j) = univ at hCover
  rw [hCover, E.unit, one_apply_eq_self] at hFlow
  have hTerm (j : ℕ) : windowBoundaryDifference (x := x) E S.b t S.boundary j v = 0 := by
    let Q := E.P (J j)
    let u := Q v
    let A := Q * S.boundary j * Q
    let Ad := conversionBoundaryDiagonal (x := x) E S.b j (S.boundary j)
    have hu : P u = 0 := hKer (hJ j) v hv
    have hzero (w : x.H.E) (hw : P w = 0) : S.boundary j w = 0 :=
      slowLocal_off W start S.R S.near S.shells (hJ j) (S.boundaryBlocks j) hw
    have hA : A u = 0 := by
      change Q (S.boundary j (Q u)) = 0
      rw [hzero _ (hKer (hJ j) u hu), map_zero]
    have hPiece (i : ℕ) : (E.P (J j ∩ I i) * S.boundary j * E.P (J j ∩ I i)) u = 0 := by
      change E.P (J j ∩ I i) (S.boundary j (E.P (J j ∩ I i) u)) = 0
      rw [hzero _ (hKer ((hJ j).inter (hI i)) u hu), map_zero]
    have hAd : Ad u = 0 := by
      change (E.P (J j ∩ I j) * S.boundary j * E.P (J j ∩ I j)) u +
        (E.P (J j ∩ I (j+1)) * S.boundary j * E.P (J j ∩ I (j+1))) u = 0
      rw [hPiece, hPiece, add_zero]
    have hFull := exp_fixed_of_apply_zero (t • (Complex.I • A)) u
      (by simp only [smul_apply, hA, smul_zero])
    have hDiag := exp_fixed_of_apply_zero ((-t) • (Complex.I • Ad)) u
      (by simp only [smul_apply, hAd, smul_zero])
    change exp ((-t) • (Complex.I • Ad)) (exp (t • (Complex.I • A)) u) - u = 0
    rw [hFull, hDiag, sub_self]
  have hSum : HasSum (fun j => windowBoundaryDifference (x := x) E S.b t S.boundary j v)
      (S.correction v - v) := S.boundaryRead v
  simp only [hTerm] at hSum
  have hFix := sub_eq_zero.mp (hSum.unique hasSum_zero)
  exact (congrArg (S.flow t) hFix).trans hFlow

/-- Feed the occupied readbacks directly to the signed low-count law
for the original five-factor product. -/
theorem registeredOuter_lowCount_of_occupiedReadbacks (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (local₀ local₁ global₀ global₁ : InstalledColour S) (R : InstalledConversion S)
    {W : Canonical.RadialDelay.Windows} {start : ℝ} (A : InstalledAnchor (x := x) W start)
    (L : InstalledSlow (x := x) W start) (Q : Unitary x.H x.H)
    (hQ : Q = ((((local₀.map.trans local₁.map).symm.trans
      (global₀.map.trans global₁.map)).trans (A.map.trans L.map).symm)).trans R.map.symm) :
    ∀ {v : x.H.E}, finiteCount x 4 v → Q v = v ∧ Q.symm v = v :=
  registeredOuter_lowCount S hF local₀ local₁ global₀ global₁ R W start A.map L.map Q
    A.sandwich L.sandwich hQ

/-- The same occupied readbacks feed the existing ultrasoft fixed law
with the original order of the three remainders. -/
theorem occupiedRemainders_soft_fixes_of_readbacks (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {a : ℝ} (ha : 1 ≤ a) {W : Canonical.RadialDelay.Windows} {start : ℝ}
    (A : InstalledAnchor (x := x) W start) (L : InstalledSlow (x := x) W start)
    (R : Unitary x.H x.H) {v : x.H.E} (hv : OccupiedSoftColumn c S a v) (hR : R v = v) :
    let Q := (A.map.trans L.map).symm.trans R.symm
    Q v = v ∧ Q.symm v = v := by
  apply rareReturn_three_outer_remainders_soft_fixes S hF ha (occupiedCarrier_project W start)
    _ A.map L.map R A.sandwich L.sandwich hv hR
  intro u n
  change ∀ᵐ k ∂volume, (S.fock c.hbar).wave n (occupiedCarrier x W start u) k ≠ 0 →
    5 ≤ n ∧ (n : ℝ) ≤ (Body.energy c k)^3
  rw [← hF]
  exact occupiedCarrier_support W start n u

end QG.Scalar.Fields.OccupiedSandwich
