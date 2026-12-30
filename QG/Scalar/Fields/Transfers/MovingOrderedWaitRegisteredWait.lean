import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountSignedAssembly
import QG.Scalar.Fields.Transfers.MovingOrderedWaitRegisteredRows
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph

/-! Read the wait on the same registered shell generator. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral Scattering
open QG.Scalar.Integration Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Laboratory (faceFockSectors)
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase

set_option autoImplicit false

variable {H : Hilbert}

private theorem orderedShell_sectorEnergy_mult {h : ℝ} (F : Fock H h)
    {f : ℝ → ℂ} (hf : Measurable f) :
    ((faceFockSectors F).fock h).energy.mult f = F.energy.mult f := by
  let A := ((faceFockSectors F).fock h).energy.mult f
  let B := F.energy.mult f
  have hg (v w : H.E) : Graph A v w ↔ Graph B v w :=
    ((faceFockSectors F).energy_graph hf v w).trans (fock_energy_graph_wave F hf v w).symm
  apply le_antisymm <;> apply LinearPMap.le_of_le_graph <;> rintro ⟨v,w⟩ hw
  · exact graphMem.mp ((hg v w).mp (graphMem.mpr hw))
  · exact graphMem.mp ((hg v w).mpr (graphMem.mpr hw))

private theorem trialShellBounds_operator_congr {E E' : Spectrum H} (hE : E'.operator = E.operator)
    {A : ℕ → Op H} {a ζ : ℝ} (D : TrialShellBounds E A a ζ) (D' : TrialShellBounds E' A a ζ) :
    D'.operator = D.operator := by
  have hd₀ := congrArg (fun T : PartialOp H => T.domain) hE
  have hd : D'.operator.domain = D.operator.domain := hd₀
  apply LinearPMap.ext hd
  intro v hv hv'
  change E'.operator ⟨v,hv⟩ + (∑' i, A i v) = E.operator ⟨v,hv'⟩ + (∑' i, A i v)
  have hg : Graph E.operator v (E'.operator ⟨v,hv⟩) := hE ▸ ⟨hv,rfl⟩
  rw [← hg.choose_spec]

variable {c : Constants} {x : Realized c} {M : UpperMesh} {d : Design c M}
    {a : ℝ} {onset : ℕ}

/-- The exact selected interaction inherits composed signed row prices.
Use the ordinary row prices after the guards and the original collision
orientation prices. -/
theorem registeredPhysicalShell_signedRows (R : Data x d.windows a onset)
    {zeta : ℝ → ℝ} (hzeta : Measurable zeta) (i : ℕ)
    (Q : RegisteredPhysicalCollisionStage d i) (A : MovingOrderedWaitShell x.H)
    {w cO : ℝ}
    (hOrd : SignedCountRows x.F.number (mixedCollisionOrdinaryPart (orderedGuardedShell R zeta hzeta A i) (scale i)) w cO) :
    SignedCountRows x.F.number ((Q.installed R hzeta A).interaction (scale i))
      (max w (registeredPhysicalCollision_countWidth Q : ℝ))
      (cO + registeredPhysicalCollision_signedRowPrice Q a) := by
  rw [Q.installed_interaction]
  exact (hOrd.mono (le_max_left _ _) le_rfl).add
    ((registeredPhysicalCollision_signedRows Q R).mono (le_max_right _ _) le_rfl)

/-- The actual signed wait and its free subtraction on the registered shells. The
homogeneous comparisons refer to the same spectrum whose generator is the sum of those
shells. -/
theorem registeredPhysicalShell_full_wait_difference (R : Data x d.windows a onset)
    {zeta : ℝ → ℝ} (hzeta : Measurable zeta)
    (Q : ∀ i, RegisteredPhysicalCollisionStage d i) (A : ℕ → MovingOrderedWaitShell x.H)
    {C : ℕ → Op x.H} {ζ L : ℝ} (hL : 1 ≤ L)
    (D : TrialShellBounds x.F.energy C (c.mass*a) ζ) (hζ : ζ < 1)
    (hCoeff : ∀ i, C i = ((Q i).installed R hzeta (A i)).interaction (scale i))
    {X : Spectrum x.H} (hX : X.operator = D.operator)
    (wOrd cO : ℕ → ℝ)
    (hOrd : ∀ i, SignedCountRows x.F.number
      (mixedCollisionOrdinaryPart (orderedGuardedShell R zeta hzeta (A i) i) (scale i)) (wOrd i) (cO i))
    {q K D₀ : ℝ} (hq : 0 ≤ q) (hq₂ : q < 2)
    (hGrow : ∀ᶠ i : ℕ in atTop,
      max (wOrd i) (registeredPhysicalCollision_countWidth (Q i) : ℝ) ≤ D₀*q^i)
    (hPrice : ∀ᶠ i : ℕ in atTop,
      cO i + registeredPhysicalCollision_signedRowPrice (Q i) a ≤ K*scale i)
    (F₁ F₂ : ℕ → ℝ) (hF₁ : ∀ p, 0 ≤ F₁ p) (hF₂ : ∀ p, 0 ≤ F₂ p)
    (hForward : ∀ (p : ℕ) v w, Graph (x.F.energy.mult (fun e => ((|e|^p : ℝ) : ℂ))) v w →
      ∃ y, Graph (X.mult (fun e => ((|e|^p : ℝ) : ℂ))) v y ∧ ‖y‖ ≤ F₁ p*‖w‖)
    (hReverse : ∀ (p : ℕ) v w, Graph (X.mult (fun e => ((|e|^p : ℝ) : ℂ))) v w →
      ∃ y, Graph (x.F.energy.mult (fun e => ((|e|^p : ℝ) : ℂ))) v y ∧ ‖y‖ ≤ F₂ p*‖w‖) :
    let S := faceFockSectors x.F
    let F (p : ℕ) := 2^p*(1+F₂ p*F₁ p)
    ∃ P : ℕ → ℕ → ℝ, (∀ m p, 0 ≤ P m p) ∧
      ∀ (m k : ℕ) (t : ℝ) {v z : x.H.E},
        Graph ((S.jointEnergy (L*c.hbar) 1).power ((4*m+k : ℕ) : ℝ)) v z →
        let J := S.jointEnergy (L*c.hbar) 1
        let V := (movingOrderedFreeGroup x.F.energy).U t
        let U := (movingOrderedFreeGroup X).U t
        let B := L^m * trialCountWaitPrice F P |t| m m
        J.graphBound m (U v-V v) ((B+1)*(((1+L*(c.mass*a/2))^k)⁻¹*‖z‖)) ∧
          J.graphBound m (U v) ((1+(B+1)*((1+L*(c.mass*a/2))^k)⁻¹)*‖z‖) := by
  intro S F
  let E := (S.fock c.hbar).energy
  let N := (S.fock c.hbar).number
  have hNum {J : Set ℝ} (hJ : MeasurableSet J) : N.P J = x.F.number.P J :=
    movingDistinguished_original_numberCut x.F hJ
  have hProj {J : Set ℝ} (hJ : MeasurableSet J) : E.P J = x.F.energy.P J := by
    rw [← boundedInd E hJ, ← boundedInd x.F.energy hJ]
    exact orderedShell_sectorEnergy_bounded x.F (indBB hJ)
  have D' : TrialShellBounds E C (c.mass*a) ζ :=
    ⟨D.scale_pos,D.price_nonneg,fun i => by
      dsimp only
      rw [hProj (J := trialShell (c.mass*a) i) measurableSet_Icc]
      exact D.support i, D.price,D.symmetric⟩
  have hX' : X.operator = D'.operator := hX.trans ((trialShellBounds_operator_congr
    (orderedShell_sectorEnergy_mult x.F freqMeas) D D').symm)
  let δ (i : ℕ) := max (wOrd i) (registeredPhysicalCollision_countWidth (Q i) : ℝ)
  have hδ (i : ℕ) : 0 ≤ δ i := (Nat.cast_nonneg _).trans (le_max_right _ _)
  have hRows (i : ℕ) : SignedCountRows N (C i) (δ i)
      (cO i + registeredPhysicalCollision_signedRowPrice (Q i) a) := by
    obtain ⟨rows,hSum,hShift,hNorm⟩ := registeredPhysicalShell_signedRows R hzeta i (Q i) (A i)
      (hOrd i)
    exact ⟨rows,(hCoeff i).symm ▸ hSum,fun z hz => ⟨(hShift z hz).1, fun b => by
      simpa only [hNum measurableSet_Iic] using (hShift z hz).2 b⟩,hNorm⟩
  have hFloor (i : ℕ) : C i * N.P (Ici (trialOccupationFloor d.windows a i)) = C i := by
    rw [hCoeff i,hNum measurableSet_Ici]
    exact (registeredPhysicalCollision_occupation_support (Q i) R hzeta (A i)).2
  have hEnergy (p : ℕ) : ∀ t z, ∃ y,
      (movingOrderedFreeGroup X).U t (graphInverse E p z) = graphInverse E p y ∧
        ‖y‖ ≤ F p * ‖z‖ := by
    have hPower : E.mult (fun e => ((|e|^p : ℝ) : ℂ)) =
      x.F.energy.mult (fun e => ((|e|^p : ℝ) : ℂ)) := orderedShell_sectorEnergy_mult x.F (by fun_prop)
    dsimp only [E] at hPower
    exact trial_wait_energy_from_homogeneous (S.energyScale c.quantum).nonnegative p (hF₁ p) (hF₂ p)
      (fun v w hw => hForward p v w (hPower ▸ hw))
      (fun v w hw => by simpa only [hPower] using hReverse p v w hw)
  obtain ⟨P,hP,hWait⟩ := SignedCountRows.full_wait_difference S c.quantum hL d.windows R.a_pos
    R.stage_min D' hζ hX' δ _ hRows hFloor hδ hq hq₂ hGrow hPrice F
    (fun p => by dsimp [F]; positivity [hF₁ p,hF₂ p]) hEnergy
  refine ⟨P,hP,fun m k t v z hv => ?_⟩
  have hFree : (movingOrderedFreeGroup E).U t v = (movingOrderedFreeGroup x.F.energy).U t v :=
    congrArg (fun T : Op x.H => T v) (orderedShell_sectorEnergy_bounded x.F (waveBB t))
  dsimp only [E] at hFree
  simpa only [hFree] using hWait m k t hv

end QG.Scalar.Fields
