import QG.Scalar.Fields.Occupation.OuterColourFixed
import QG.Scalar.Fields.Occupation.ScalarConversionOuter
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterRegisteredCaps
import QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection

/-! The two signed low-count identities for the original five-factor
outer product, on the literal occupied and conversion carriers. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped Classical

namespace QG.Scalar.Fields.OuterLowCountInstalled

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open OuterColourFixed ScalarConversion
open QG.Canonical.CellRegion
open private carrier_perm from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private occupied_soft_spectral_sum_fixes from QG.Scalar.Fields.Occupation.OccupiedSoftSlabs
open private exp_fixed_of_apply_zero from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 1300000

private theorem projection_lowCount_of_floor {P : Op x.H} (hP : Body.project P)
    (hFloor : ∀ u n, ∀ᵐ k ∂volume, x.F.wave n (P u) k ≠ 0 → 5 ≤ n)
    {v : x.H.E} (hv : finiteCount x 4 v) : P v = 0 := by
  apply projection_annihilates_of_inner hP
  apply inner_eq_zero_of_wave_disjoint
  intro n
  by_cases hn : 4 < n
  · filter_upwards [(finiteCount_iff 4 v).mp hv n hn] with k hk σ hσ
    exact (hσ (congrFun hk σ)).elim
  · filter_upwards [hFloor v n] with k hk σ _
    by_contra hne
    exact hn (hk (fun hz => hne (congrFun hz σ)))

/-- The literal multiplication projection on the full occupied carrier
from Volume I, including the interval witness in the carrier predicate. -/
def occupiedCarrier (x : Realized c) (W : Canonical.RadialDelay.Windows) (start : ℝ) : Op x.H :=
  shellSetProjection x (fun n => {k : Shell n | carrier c W start k})
    (carrier_measurable c W start) (fun _ => carrier_perm c W start)

theorem occupiedCarrier_project (W : Canonical.RadialDelay.Windows) (start : ℝ) :
    Body.project (occupiedCarrier x W start) :=
  shellSetProjection_projection x _ (carrier_measurable c W start) (fun _ => carrier_perm c W start)

theorem occupiedCarrier_read (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (n : ℕ) (v : x.H.E) :
    x.F.wave n (occupiedCarrier x W start v) =ᵐ[volume]
      fun k => if carrier c W start k then x.F.wave n v k else 0 :=
  shellSetProjection_wave x _ (carrier_measurable c W start) (fun _ => carrier_perm c W start) n v

theorem occupiedCarrier_support (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (n : ℕ) (u : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (occupiedCarrier x W start u) k ≠ 0 →
      5 ≤ n ∧ (n : ℝ) ≤ (Body.energy c k)^3 := by
  filter_upwards [occupiedCarrier_read W start n u] with k hk hne
  by_cases hc : carrier c W start k
  · have hEnergy : Canonical.RadialDelay.energy c k = Body.energy c k := by
      rw [Canonical.RadialDelay.energy, reached_prefix_energy_eq,
        mul_comm c.mass, mul_div_cancel_right₀ _ (reached_prefix_mass_pos (c := c)).ne']
    exact ⟨hc.2.1, hEnergy ▸ hc.2.2.1⟩
  · exact (hne (hk.trans (ite_eq_right hc))).elim

theorem occupiedCarrier_lowCount (W : Canonical.RadialDelay.Windows) (start : ℝ)
    {v : x.H.E} (hv : finiteCount x 4 v) : occupiedCarrier x W start v = 0 := by
  exact projection_lowCount_of_floor (occupiedCarrier_project (x := x) W start)
    (fun u n => (occupiedCarrier_support W start n u).mono fun _ hk hne => (hk hne).1) hv

/-- The actual occupied unitary difference sandwich on the literal
carrier fixes both signs at count at most four. -/
theorem occupied_lowCount (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (U : Unitary x.H x.H)
    (hSupport : ∀ u, U u - u = occupiedCarrier x W start
      (U (occupiedCarrier x W start u) - occupiedCarrier x W start u))
    {v : x.H.E} (hv : finiteCount x 4 v) : U v = v ∧ U.symm v = v := by
  have hFix : U v = v := sub_eq_zero.mp (by
    rw [hSupport, occupiedCarrier_lowCount W start hv, map_zero, sub_self, map_zero])
  exact ⟨hFix, U.symm_apply_eq.mpr hFix.symm⟩

/-- The literal common and polarized subtraction guards kill every
low-count core column, and the closed local graph has the zero column. -/
theorem localColour_lowCount (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {D : ColourRows x.H} {A : Set ℝ} (hA : MeasurableSet A) (F : LocalColour S D A)
    {v : x.H.E} (hv : finiteCount x 4 v) : Graph F.spectrum.operator v 0 :=
  rareReturn_outer_physical_colour_kernel S hF F.spectrum D.first D.stage hA
    (fun n => F.common (max n 4)) (fun n => F.subtracted (max n 4))
    D.B D.price D.K D.near D.middle D.difference D.narrow D.wide
    (fun _ j _ => D.bounded j)
    (fun n u hEnergy hCount => F.core (max n 4) u
      (boundedEnergy_mono (by exact_mod_cast le_max_left n 4) hEnergy)
      (finiteCount_mono (le_max_right n 4) hCount)) hv

/-- The actual corrected colour and its precise slab and boundary
readbacks. The interval flows have the literal colour core formula. -/
structure InstalledColour (S : Sectors x.H) where
  D : ColourRows x.H
  b : ℝ
  positive : 0 < b
  t : ℝ
  slab : ∀ j, LocalColour S D (rareReturn_outerDyadicSlab b j)
  full : ∀ j, LocalColour S D (rareReturn_outerDyadicBoundaryWindow b j)
  left : ∀ j, LocalColour S D
    (rareReturn_outerDyadicBoundaryWindow b j ∩ rareReturn_outerDyadicSlab b j)
  right : ∀ j, LocalColour S D
    (rareReturn_outerDyadicBoundaryWindow b j ∩ rareReturn_outerDyadicSlab b (j+1))
  generator : Spectrum x.H
  flow : ℝ → Unitary x.H x.H
  correction : Unitary x.H x.H
  stone : Stone generator flow
  slabRead : ∀ j v w, x.F.energy.P (rareReturn_outerDyadicSlab b j) v = v →
    (Graph generator.operator v w ↔ Graph (slab j).spectrum.operator v w)
  boundaryOff : ∀ v, correction (x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow b j)ᶜ v) =
    x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow b j)ᶜ v
  boundaryOn : ∀ j v, correction (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow b j) v) =
    boundaryDiagonal S b t j (left j) (right j)
      ((full j).flow t (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow b j) v))

def InstalledColour.map {S : Sectors x.H} (C : InstalledColour S) :
    Unitary x.H x.H := C.correction.trans (C.flow C.t)

theorem InstalledColour.lowCount {S : Sectors x.H} (C : InstalledColour S)
    (hF : x.F = S.fock c.hbar) {v : x.H.E} (hv : finiteCount x 4 v) :
    C.map v = v ∧ C.map.symm v = v := by
  obtain ⟨hI, _, _, _⟩ := rareReturn_outerDyadicSlab_laws C.positive
  obtain ⟨hJ, _, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws C.positive
  unfold InstalledColour.map
  apply rareReturn_outer_dyadic_low_count C.positive C.stone
    (fun j => (C.slab j).spectrum) C.correction (fun j => (C.full j).flow C.t)
    (fun j => boundaryDiagonal S C.b C.t j (C.left j) (C.right j))
    C.slabRead ?_ C.boundaryOff C.boundaryOn ?_ ?_ C.t hv
  · exact fun j _ hw _ => localColour_lowCount S hF (hI j) (C.slab j) hw
  · exact fun j _ hw _ => (rareReturn_outer_stone_fixes_kernel (C.full j).stone
      (localColour_lowCount S hF (hJ j) (C.full j) hw) C.t).1
  · intro j w hw _
    have hLeft := (rareReturn_outer_stone_fixes_kernel (C.left j).stone
      (localColour_lowCount S hF ((hJ j).inter (hI j)) (C.left j) hw) (-C.t)).1
    have hRight := (rareReturn_outer_stone_fixes_kernel (C.right j).stone
      (localColour_lowCount S hF ((hJ j).inter (hI (j+1))) (C.right j) hw) (-C.t)).1
    change (C.right j).flow (-C.t) ((C.left j).flow (-C.t) w) = w
    rw [hLeft, hRight]

/-- The literal whole-list conversion projection has the same count floor. -/
theorem conversionProjection_lowCount (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (B price : ℝ) {v : x.H.E} (hv : finiteCount x 4 v) :
    outerConversionProjection S c B price v = 0 := by
  refine projection_lowCount_of_floor (outerConversionProjection_project S B price) ?_ hv
  intro u n
  rw [hF]
  exact (outerConversionProjection_read S B price u n).mono fun _ hk hne => (hk hne).1

theorem windowHamiltonian_lowCount (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (W : Canonical.RadialDelay.Windows) (D : OuterWindows (c := c) x.H)
    {a : ℝ} (ha : 0 < a) (tensor : ℕ → Op x.H) (j : ℕ) {v : x.H.E}
    (hv : finiteCount x 4 v) : windowHamiltonian S W D ha tensor j v = 0 := by
  let R := windowSandwich S W D ha tensor j
  let E := x.F.energy
  obtain ⟨hN, hM⟩ := D.bounded j
  have hSq : IsBoundedBorel (fun e => D.χ j e * D.χ j e) := bbMul hN hN
  have hR {g : ℝ → ℂ} (hg : IsBoundedBorel g) : R (E.bounded g v) = 0 := by
    let P := outerConversionProjection S c (D.B j) ((W.stage (D.B j) : ℝ)^(-(3 / 4) : ℝ))
    change P (D.near j ((stageFockHamiltonian c (S.fock c.hbar) ha (D.B j) + tensor j)
      (D.near j (P (E.bounded g v))))) = 0
    have hP : P (E.bounded g v) = 0 := conversionProjection_lowCount S hF _ _
      (outer_energy_multiplier_finiteCount hg hv)
    simp only [hP, map_zero]
  change (1 / 2 : ℂ) • (E.bounded (fun e => D.χ j e * D.χ j e)
    (R (E.bounded (D.χwide j) v)) + E.bounded (D.χwide j)
      (R (E.bounded (fun e => D.χ j e * D.χ j e) v))) = 0
  rw [hR hM, hR hSq, map_zero, map_zero, zero_add, smul_zero]

private theorem windows_lowCount (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (W : Canonical.RadialDelay.Windows) (D : OuterWindows (c := c) x.H)
    {a : ℝ} (ha : 0 < a) (tensor : ℕ → Op x.H) (rows : Finset ℕ) {v : x.H.E}
    (hv : finiteCount x 4 v) : windowsHamiltonian S W D ha tensor rows v = 0 := by
  simp only [windowsHamiltonian, _root_.sum_apply]
  exact Finset.sum_eq_zero fun j _ => windowHamiltonian_lowCount S hF W D ha tensor j hv

/-- The actual corrected conversion with the original polarized
finite-slab graph and signed boundary series. -/
structure InstalledConversion (S : Sectors x.H) where
  W : Canonical.RadialDelay.Windows
  D : OuterWindows (c := c) x.H
  a : ℝ
  a_pos : 0 < a
  tensor : ℕ → Op x.H
  b : ℝ
  positive : 0 < b
  slabRows : ℕ → Finset ℕ
  boundaryRows : ℕ → Finset ℕ
  t : ℝ
  generator : Spectrum x.H
  flow : ℝ → Unitary x.H x.H
  correction : Unitary x.H x.H
  stone : Stone generator flow
  slabRead : ∀ j v, x.F.energy.P (rareReturn_outerDyadicSlab b j) v = v →
    let P := x.F.energy.P (rareReturn_outerDyadicSlab b j)
    Graph generator.operator v ((P * windowsHamiltonian S W D a_pos tensor (slabRows j) * P) v)
  boundaryRead : ∀ v, HasSum (fun j => windowBoundaryDifference (x := x) x.F.energy b t
    (fun i => windowsHamiltonian S W D a_pos tensor (boundaryRows i)) j v) (correction v - v)

def InstalledConversion.map {S : Sectors x.H} (C : InstalledConversion S) :
    Unitary x.H x.H := C.correction.trans (C.flow C.t)

theorem InstalledConversion.lowCount {S : Sectors x.H} (C : InstalledConversion S)
    (hF : x.F = S.fock c.hbar) {v : x.H.E} (hv : finiteCount x 4 v) :
    C.map v = v ∧ C.map.symm v = v := by
  let E := x.F.energy
  let I := rareReturn_outerDyadicSlab C.b
  let J := rareReturn_outerDyadicBoundaryWindow C.b
  let K j := windowsHamiltonian S C.W C.D C.a_pos C.tensor (C.slabRows j)
  let L j := windowsHamiltonian S C.W C.D C.a_pos C.tensor (C.boundaryRows j)
  obtain ⟨hI, hId, hCover, _⟩ := rareReturn_outerDyadicSlab_laws C.positive
  obtain ⟨hJ, _, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws C.positive
  have hUFix := occupied_soft_spectral_sum_fixes (C.flow C.t) I hI hId v fun j => by
    let P := E.P (I j)
    have hProj : P (P v) = P v :=
      outer_projection_of_subset E (hI j) (hI j) Subset.rfl v
    have hZero : K j (P v) = 0 :=
      windows_lowCount S hF C.W C.D C.a_pos C.tensor (C.slabRows j)
        (outer_energy_project_finiteCount (hI j) hv)
    have hTerm : (P * K j * P) (P v) = 0 := by
      change P (K j (P (P v))) = 0
      rw [hProj, hZero, map_zero]
    have hRead : Graph C.generator.operator (P v) ((P * K j * P) (P v)) :=
      C.slabRead j _ hProj
    exact (rareReturn_outer_stone_fixes_kernel C.stone (hTerm ▸ hRead) C.t).1
  change (⋃ j, I j) = univ at hCover
  rw [hCover, x.F.energy.unit, one_apply_eq_self] at hUFix
  have hBoundary (j : ℕ) : windowBoundaryDifference (x := x) E C.b C.t L j v = 0 := by
    let P := E.P (J j)
    let w := P v
    let A := P * L j * P
    let Ad := conversionBoundaryDiagonal (x := x) E C.b j (L j)
    have hLow : finiteCount x 4 w := outer_energy_project_finiteCount (hJ j) hv
    have hA : A w = 0 := by
      change P (L j (P w)) = 0
      have hLow' : finiteCount x 4 (P w) := outer_energy_project_finiteCount (hJ j) hLow
      have hZero : L j (P w) = 0 :=
        windows_lowCount S hF C.W C.D C.a_pos C.tensor (C.boundaryRows j) hLow'
      rw [hZero, map_zero]
    have hPiece (i : ℕ) :
        E.P (J j ∩ I i) (L j (E.P (J j ∩ I i) w)) = 0 := by
      have hLow' := outer_energy_project_finiteCount ((hJ j).inter (hI i)) hLow
      have hZero : L j (E.P (J j ∩ I i) w) = 0 :=
        windows_lowCount S hF C.W C.D C.a_pos C.tensor (C.boundaryRows j) hLow'
      rw [hZero, map_zero]
    have hAd : Ad w = 0 := by
      change E.P (J j ∩ I j) (L j (E.P (J j ∩ I j) w)) +
        E.P (J j ∩ I (j+1)) (L j (E.P (J j ∩ I (j+1)) w)) = 0
      rw [hPiece j, hPiece (j+1), zero_add]
    have hFull := exp_fixed_of_apply_zero (C.t • (Complex.I • A)) w (by
      simp only [smul_apply, hA, smul_zero])
    have hDiag := exp_fixed_of_apply_zero ((-C.t) • (Complex.I • Ad)) w (by
      simp only [smul_apply, hAd, smul_zero])
    change exp ((-C.t) • (Complex.I • Ad)) (exp (C.t • (Complex.I • A)) w) - w = 0
    rw [hFull, hDiag, sub_self]
  have hSum : HasSum (fun j => windowBoundaryDifference (x := x) E C.b C.t L j v)
      (C.correction v - v) := C.boundaryRead v
  simp only [hBoundary] at hSum
  have hCFix : C.correction v = v := sub_eq_zero.mp (hSum.unique hasSum_zero)
  have hFix : C.map v = v := (congrArg (C.flow C.t) hCFix).trans hUFix
  exact ⟨hFix, C.map.symm_apply_eq.mpr hFix.symm⟩

/-- The signed low-count fixed law on the installed outer word. On each
local or global pair the original colour zero precedes colour one. -/
theorem registeredOuter_lowCount (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (local₀ local₁ global₀ global₁ : InstalledColour S) (R : InstalledConversion S)
    (W : Canonical.RadialDelay.Windows) (start : ℝ) (Sa Ss Q : Unitary x.H x.H)
    (hSa : ∀ u, Sa u - u = occupiedCarrier x W start
      (Sa (occupiedCarrier x W start u) - occupiedCarrier x W start u))
    (hSs : ∀ u, Ss u - u = occupiedCarrier x W start
      (Ss (occupiedCarrier x W start u) - occupiedCarrier x W start u))
    (hQ : Q = ((((local₀.map.trans local₁.map).symm.trans
      (global₀.map.trans global₁.map)).trans (Sa.trans Ss).symm)).trans R.map.symm) :
    ∀ {v : x.H.E}, finiteCount x 4 v → Q v = v ∧ Q.symm v = v := by
  let U₀ := local₀.map.trans local₁.map
  let Ug := global₀.map.trans global₁.map
  intro v hv
  have h₀ : U₀ v = v := by
    change local₁.map (local₀.map v) = v
    rw [(local₀.lowCount hF hv).1, (local₁.lowCount hF hv).1]
  have hg : Ug v = v := by
    change global₁.map (global₀.map v) = v
    rw [(global₀.lowCount hF hv).1, (global₁.lowCount hF hv).1]
  have hA := (occupied_lowCount W start Sa hSa hv).2
  have hS := (occupied_lowCount W start Ss hSs hv).2
  have hR := (R.lowCount hF hv).2
  have hFix : Q v = v := by
    rw [hQ]
    change R.map.symm (Sa.symm (Ss.symm (Ug (U₀.symm v)))) = v
    rw [U₀.symm_apply_eq.mpr h₀.symm, hg, hS, hA, hR]
  exact ⟨hFix, Q.symm_apply_eq.mpr hFix.symm⟩

/-- The count-one instance has the `registeredFieldLimits` input shape. -/
theorem outerOneCount_of_four (Q : Unitary x.H x.H)
    (hQ : ∀ {v : x.H.E}, finiteCount x 4 v → Q v = v ∧ Q.symm v = v) :
    ∀ v : x.H.E, finiteCount x 1 v → Q v = v := by
  intro v hv
  exact (hQ (finiteCount_mono (by decide : 1 ≤ 4) hv)).1

end QG.Scalar.Fields.OuterLowCountInstalled
