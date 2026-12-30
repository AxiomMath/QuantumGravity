import QG.Scalar.Fields.Occupation.OuterLowCountInstalled
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAdjoint
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition

/-! The literal occupied anchor cutoff, spectral average, and
three-colour assembly on the full occupied carrier. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped InnerProductSpace ComplexConjugate Classical

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open OuterLowCountInstalled

open private countAverage_integrable countConjugation countSpectralPhase
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
open private wickVertexDyadic_integral_selfAdjoint wickVertexDyadic_spectralPhase_inverse
  wickVertexDyadic_unitary_symmetric
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAdjoint
open private exp_fixed_of_apply_zero from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 1300000

/-- The occupied carrier is a joint momentum-list projection and hence
commutes with every bounded scalar function of free energy. -/
theorem occupiedCarrier_bounded_commute (W : Canonical.RadialDelay.Windows)
    (start : ℝ) {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
    Commute (occupiedCarrier x W start) (x.F.energy.bounded g) := by
  ext u : 1
  change occupiedCarrier x W start (x.F.energy.bounded g u) =
    x.F.energy.bounded g (occupiedCarrier x W start u)
  apply wave_extensionality x.F
  intro n
  filter_upwards [occupiedCarrier_read W start n (x.F.energy.bounded g u),
    occupiedCarrier_read W start n u, fock_energy_bounded_wave x.F hg n u,
    fock_energy_bounded_wave x.F hg n (occupiedCarrier x W start u)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₃, h₂]
  split <;> simp only [smul_zero]

theorem occupiedCarrier_energy_commute (W : Canonical.RadialDelay.Windows)
    (start : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    Commute (occupiedCarrier x W start) (x.F.energy.P A) := by
  rw [← boundedInd _ hA]
  exact occupiedCarrier_bounded_commute W start (indBB hA)

private theorem realEnergy_selfAdjoint {H : Hilbert} (E : Spectrum H)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (hReal : ∀ z, star (f z) = f z) :
    IsSelfAdjoint (E.bounded f) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, boundedAdj E hf]
  congr 1
  exact funext hReal

private theorem realAverage_selfAdjoint {H : Hilbert} (E : Spectrum H) (δ : ℝ)
    (T : Op H) (hT : IsSelfAdjoint T)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) (hReal : ∀ t, star (ψ t) = ψ t) :
    IsSelfAdjoint (relativeEntry_countAverage E δ T hψ) := by
  refine wickVertexDyadic_integral_selfAdjoint _
    (fun v t => ψ t • countConjugation E δ T v t)
    (countAverage_integrable E δ T hψ) (fun _ => rfl) ?_
  intro t u v
  rw [inner_smul_left, inner_smul_right]
  have hConj : conj (ψ t) = ψ t := hReal t
  rw [hConj]
  congr 1
  unfold countConjugation
  rw [neg_div, wickVertexDyadic_spectralPhase_inverse, wickVertexDyadic_spectralPhase_inverse]
  exact wickVertexDyadic_unitary_symmetric (countSpectralPhase E (t/δ)) T hT u v

/-- The energy-windowed nearby factor in the anchor integrand. -/
def anchorNearby (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (π : ℝ → ℂ) (near : Op x.H) : Op x.H :=
  let P := occupiedCarrier x W start
  let M := x.F.energy.bounded π
  M * P * near * P * M

/-- The anchored cubic sum is cut before applying the original odd
clip, and the nearby factors act on both sides before the average. -/
def anchorGenerator (W : Canonical.RadialDelay.Windows) (start δ : ℝ)
    (χ π : ℝ → ℂ) (near shellSum : Op x.H) (clip : ℝ → ℝ)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) : Op x.H :=
  let P := occupiedCarrier x W start
  let N := x.F.energy.bounded χ
  let G := P * N * shellSum * N * P
  let B := anchorNearby W start π near
  relativeEntry_countAverage x.F.energy δ (B * cfc clip G * B) hψ

/-- The odd clamp used at radius `b^(1/4)` in the anchor formula. -/
def anchorClip (b y : ℝ) : ℝ :=
  let r := b^(1/4 : ℝ)
  max (-r) (min y r)

theorem anchorGenerator_selfAdjoint (W : Canonical.RadialDelay.Windows) (start δ : ℝ)
    (χ π : ℝ → ℂ) (hχ : IsBoundedBorel χ) (hπ : IsBoundedBorel π)
    (hχReal : ∀ z, star (χ z) = χ z) (hπReal : ∀ z, star (π z) = π z)
    (near shellSum : Op x.H) (hNear : IsSelfAdjoint near) (hShell : IsSelfAdjoint shellSum)
    (clip : ℝ → ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ) (hψReal : ∀ z, star (ψ z) = ψ z) :
    IsSelfAdjoint (anchorGenerator W start δ χ π near shellSum clip hψ) := by
  let P := occupiedCarrier x W start
  let N := x.F.energy.bounded χ
  let G := P * N * shellSum * N * P
  let B := anchorNearby W start π near
  have hP := (occupiedCarrier_project (x := x) W start).1.star_eq
  have hN := (realEnergy_selfAdjoint x.F.energy hχ hχReal).star_eq
  have hM := (realEnergy_selfAdjoint x.F.energy hπ hπReal).star_eq
  have hG : IsSelfAdjoint G := by
    simp only [IsSelfAdjoint, G, P, N, star_mul, hP, hN, hShell.star_eq, mul_assoc]
  have hB : IsSelfAdjoint B := by
    simp only [IsSelfAdjoint, B, anchorNearby, star_mul, hP, hM, hNear.star_eq, mul_assoc]
  have hClip : IsSelfAdjoint (cfc clip G) := by
    cfc_tac
  change IsSelfAdjoint (relativeEntry_countAverage x.F.energy δ (B * cfc clip G * B) hψ)
  apply realAverage_selfAdjoint x.F.energy δ _ _ hψ hψReal
  simp only [IsSelfAdjoint, star_mul, hB.star_eq, hClip.star_eq, mul_assoc]

/-- Free energy conjugation and the bounded average preserve the exact
right occupied carrier of the anchor generator. -/
theorem anchorGenerator_off (W : Canonical.RadialDelay.Windows) (start δ : ℝ)
    (χ π : ℝ → ℂ) (hπ : IsBoundedBorel π) (near shellSum : Op x.H) (clip : ℝ → ℝ)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) {v : x.H.E}
    (hv : occupiedCarrier x W start v = 0) :
    anchorGenerator W start δ χ π near shellSum clip hψ v = 0 := by
  unfold anchorGenerator
  rw [relativeEntry_countAverage_apply]
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro t
  have hComm (g : ℝ → ℂ) (hg : IsBoundedBorel g) (u : x.H.E) :
      occupiedCarrier x W start (x.F.energy.bounded g u) =
        x.F.energy.bounded g (occupiedCarrier x W start u) :=
    DFunLike.congr_fun (occupiedCarrier_bounded_commute W start hg).eq u
  let w := x.F.energy.bounded (wave (-t/δ)) v
  have hw : occupiedCarrier x W start (x.F.energy.bounded π w) = 0 := by
    rw [hComm π hπ, show occupiedCarrier x W start w = 0 by
      change occupiedCarrier x W start (x.F.energy.bounded (wave (-t/δ)) v) = 0
      rw [hComm _ (waveBB _) v, hv, map_zero], map_zero]
  have hB : anchorNearby W start π near w = 0 := by
    change x.F.energy.bounded π (occupiedCarrier x W start (near
      (occupiedCarrier x W start (x.F.energy.bounded π w)))) = 0
    simp only [hw, map_zero]
  let B := anchorNearby W start π near
  let G := occupiedCarrier x W start * x.F.energy.bounded χ * shellSum *
    x.F.energy.bounded χ * occupiedCarrier x W start
  change ψ t • x.F.energy.bounded (wave (t/δ)) ((B * cfc clip G) (B w)) = 0
  rw [show B w = 0 from hB, map_zero, map_zero, smul_zero]

/-- Read the signed action of one original anchor colour as a sum of
exponential differences on its disjoint energy windows. -/
def AnchorColourRead (J : ℕ → Set ℝ) (H : ℕ → Op x.H) (t : ℝ)
    (U : Unitary x.H x.H) : Prop :=
  ∀ v, HasSum (fun j =>
    let w := x.F.energy.P (J j) v
    exp (t • (Complex.I • (x.F.energy.P (J j) * H j * x.F.energy.P (J j)))) w - w)
    (U v - v)

/-- The direct sum of the exact signed anchor rows inherits the occupied
carrier. This applies to an already selected class with that readback. -/
theorem anchorColour_sandwich (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (J : ℕ → Set ℝ) (hJ : ∀ j, MeasurableSet (J j)) (H : ℕ → Op x.H)
    (hH : ∀ j v, occupiedCarrier x W start v = 0 → H j v = 0)
    (t : ℝ) (U : Unitary x.H x.H) (hRead : AnchorColourRead J H t U) :
    ∀ v, U v - v = occupiedCarrier x W start
      (U (occupiedCarrier x W start v) - occupiedCarrier x W start v) := by
  apply rareReturn_occupied_sandwich_of_complement_fixed (occupiedCarrier_project W start) U
  intro v hv
  have hTerm (j : ℕ) :
      let Q := x.F.energy.P (J j)
      exp (t • (Complex.I • (Q * H j * Q))) (Q v) - Q v = 0 := by
    let Q := x.F.energy.P (J j)
    have hComm := occupiedCarrier_energy_commute (x := x) W start (hJ j)
    have hKer (u : x.H.E) (hu : occupiedCarrier x W start u = 0) :
        occupiedCarrier x W start (Q u) = 0 := by
      have h := DFunLike.congr_fun hComm.eq u
      change occupiedCarrier x W start (Q u) = Q (occupiedCarrier x W start u) at h
      rw [h, hu, map_zero]
    have hZero : (Q * H j * Q) (Q v) = 0 := by
      change Q (H j (Q (Q v))) = 0
      rw [hH j _ (hKer _ (hKer _ hv)), map_zero]
    have hFix := exp_fixed_of_apply_zero (t • (Complex.I • (Q * H j * Q))) (Q v) (by
      simp only [smul_apply, hZero, smul_zero])
    exact sub_eq_zero.mpr hFix
  have hSum := hRead v
  simp only [hTerm] at hSum
  exact sub_eq_zero.mp (hSum.unique hasSum_zero)

/-- Construct one disjoint anchor class with its exact exponential
readback, using the existing bounded slab assembly. -/
theorem anchorColour_construct (J : ℕ → Set ℝ) (hJ : ∀ j, MeasurableSet (J j))
    (hDisjoint : Pairwise fun i j => Disjoint (J i) (J j))
    (H : ℕ → Op x.H) (hH : ∀ j, IsSelfAdjoint (H j)) (t : ℝ) :
    ∃ U : Unitary x.H x.H, AnchorColourRead J H t U := by
  obtain ⟨U, _, _, hRead⟩ := rareReturn_outer_boundary_stone x.F.energy J hJ hDisjoint H
    (fun _ => 0) hH (fun _ => IsSelfAdjoint.zero _) t
  exact ⟨U, fun v => by
    simpa only [mul_zero, zero_mul, smul_zero, exp_zero, one_apply_eq_self] using hRead v⟩

/-- The three anchored colour classes are applied in order zero, one,
two. The resulting unitary has the original carrier sandwich. -/
theorem anchorProduct_sandwich (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (U : Fin 3 → Unitary x.H x.H)
    (hU : ∀ (i : Fin 3) v, U i v - v = occupiedCarrier x W start
      (U i (occupiedCarrier x W start v) - occupiedCarrier x W start v)) :
    ∀ v, ((U 0).trans (U 1)).trans (U 2) v - v = occupiedCarrier x W start
      (((U 0).trans (U 1)).trans (U 2) (occupiedCarrier x W start v) -
        occupiedCarrier x W start v) := by
  apply rareReturn_occupied_sandwich_of_complement_fixed (occupiedCarrier_project W start)
  intro v hv
  have hFix (i : Fin 3) : U i v = v := sub_eq_zero.mp (by
    rw [hU, hv, map_zero, sub_self, map_zero])
  change U 2 (U 1 (U 0 v)) = v
  rw [hFix 0, hFix 1, hFix 2]

/-- Original anchor readbacks, with the window scale and spectral
phase in the units of the supplied energy resolution. -/
structure InstalledAnchor (W : Canonical.RadialDelay.Windows) (start : ℝ) where
  window : Fin 3 → ℕ → Set ℝ
  measurableWindow : ∀ i j, MeasurableSet (window i j)
  scale : Fin 3 → ℕ → ℝ
  delta : Fin 3 → ℕ → ℝ
  chi : Fin 3 → ℕ → ℝ → ℂ
  pi : Fin 3 → ℕ → ℝ → ℂ
  piBorel : ∀ i j, IsBoundedBorel (pi i j)
  near : Fin 3 → ℕ → Op x.H
  shells : Fin 3 → ℕ → Op x.H
  weight : ℝ → ℂ
  weightIntegrable : Integrable weight
  colour : Fin 3 → Unitary x.H x.H
  read : ∀ i, AnchorColourRead (window i)
    (fun j => anchorGenerator W start (delta i j) (chi i j) (pi i j) (near i j) (shells i j)
      (anchorClip (scale i j)) weightIntegrable) (-c.hbar⁻¹) (colour i)

def InstalledAnchor.map {W : Canonical.RadialDelay.Windows} {start : ℝ}
    (A : InstalledAnchor (x := x) W start) : Unitary x.H x.H :=
  ((A.colour 0).trans (A.colour 1)).trans (A.colour 2)

theorem InstalledAnchor.sandwich {W : Canonical.RadialDelay.Windows} {start : ℝ}
    (A : InstalledAnchor (x := x) W start) : ∀ v,
    A.map v - v = occupiedCarrier x W start (A.map (occupiedCarrier x W start v) -
      occupiedCarrier x W start v) := by
  apply anchorProduct_sandwich W start A.colour
  intro i
  apply anchorColour_sandwich W start _ (A.measurableWindow i) _ _ _ _ (A.read i)
  intro j v hv
  exact anchorGenerator_off W start _ _ _ (A.piBorel i j) _ _ _ A.weightIntegrable hv

end QG.Scalar.Fields.OccupiedSandwich
