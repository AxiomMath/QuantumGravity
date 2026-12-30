import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact

/-! The signed Cartesian one-to-two contact with the full incident spin fibre. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Removal
open QG.Boson.TensorTests (screenCoordinate)
open private cartesianShellContact from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private wickVertexCubeKernelSpin wickVertexCubeKernelWave from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeKernel
open private raw_two_empty raw_one_empty wickShellPairEquiv wickShell_pair_projection
  wickShell_single_pullback from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose
open private orderedPlaneCoefficient uncontractedPlaneCoefficient contract_plane_screens from
  QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact

variable {H : Hilbert}

/-- The ordered daughter row at a single scheduled gap shell. -/
def datedGapRow (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (v : Sector 1) (k : Shell 2) (b : Spins 2) : ℂ :=
  (Real.sqrt 2 : ℂ) * ∑ t : Component,
    orderedPlaneCoefficient c cut D n (k 0, k 1) (b 0) (b 1) t *
      v (fun _ => k 0 + k 1) (fun _ => t)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem datedGap_contact_ae (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n)) (u v : H.E) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    ∀ᵐ p ∂relativeEntry_wickShellMeasure 0,
      (Real.sqrt s : ℂ) * cartesianShellContact c R D.rho ℓ s (S.wave 2 u) (S.wave 1 v) p =
        (Complex.I * (c.hbar : ℂ)) *
          (conj (S.wave 2 u (regularPairChart p.2).1 (regularPairChart p.2).2) *
            datedGapRow c cut D n (S.wave 1 v) (regularPairChart p.2).1
              (regularPairChart p.2).2) := by
  intro s ℓ
  have hSingle := (volume_preserving_funUnique (Fin 1) Space3).symm
    (MeasurableEquiv.funUnique (Fin 1) Space3)
  have hScreen := wickShell_single_pullback.ae
    (hSingle.quasiMeasurePreserving.ae (S.valid 1 v).2.2)
  filter_upwards [wickVertexCube_contact_ae QG.Boson.ae_momentum_ne_zero 0, hScreen] with p hn hs
  let x := regularPairChart p.2
  let z := (x.1 0, x.1 1)
  let f : Fibre := fun t => S.wave 1 v (fun _ => z.1 + z.2) (fun _ => t)
  have hTotal : z.1 + z.2 = p.2.1 := regularPairChart_total p.2
  have hLeg : wickVertexContactMomenta p = wickVertexPlane z :=
    wickVertexContactMomenta_plane p
  rw [hLeg] at hn
  have hf : Screen (z.1 + z.2) f := by
    have hUpdate (t : Component) :
        Function.update (fun _ : Fin 1 => sc) 0 t = fun _ => t := by
      funext i
      rw [Subsingleton.elim i 0, Function.update_self]
    change ∀ b : Spins 1, ∀ j : Fin 1,
      Screen p.2.1 (fun t => S.wave 1 v (fun _ => p.2.1) (Function.update b j t)) at hs
    simpa only [f, hTotal, hUpdate] using hs (fun _ => sc) 0
  have h₀ : z.1 ≠ 0 := hn 0
  have h₁ : z.2 ≠ 0 := hn 1
  have h₂ : z.1 + z.2 ≠ 0 := hn 2
  let w := conj (S.wave 2 u x.1 x.2)
  have hRaw (t : Spins 1) :
      wickVertexCubeKernelWave (m := 0) (S.wave 2 u) (S.wave 1 v) t p =
        ((Real.sqrt 2 : ℂ) * w) * f (t 0) := by
    unfold wickVertexCubeKernelWave
    rw [raw_two_empty, raw_one_empty]
    have ht : (fun _ : Fin 1 => t 0) = t := by
      funext i
      rw [Subsingleton.elim i 0]
    simp only [w, x, f, hTotal, ht, map_mul, Complex.conj_ofReal]
  have hSpin (t : Spins 1) : wickVertexCubeKernelSpin t p = ![x.2 0, x.2 1, t 0] := rfl
  let q := wickVertexPlane z
  let J : ℂ := Complex.I * (c.hbar : ℂ)
  let V (a : Fin 3 → Component) :=
    (relativeEntry_wickShellGapCutoff R D.rho c.hbar ℓ 1 (s • q) : ℂ) *
      (Complex.I * relativeEntry_wickShell_physicalVertex c (a 0) (a 1) (a 2) (s • q))
  let T (a : Fin 3 → Component) (t : Spins 1) :=
    ∏ l, screenCoordinate (a l) (wickVertexMomenta q l) (![x.2 0, x.2 1, t 0] l)
  have hEntry (a : Fin 3 → Component) :
      (Real.sqrt s : ℂ) * V a =
        J * orderedPlaneCoefficient c cut D n z (a 0) (a 1) (a 2) := by
    simpa only [V, J, q, mul_assoc] using
      uncontractedPlaneCoefficient c cut D n R hR hStage z h₀ h₂ (a 0) (a 1) (a 2)
  calc
    _ = (Real.sqrt s : ℂ) * ∑ a : Fin 3 → Component, ∑ t : Spins 1,
      V a * (T a t * (((Real.sqrt 2 : ℂ) * w) * f (t 0))) := by
      simp only [cartesianShellContact, hLeg, hSpin, hRaw, V, T, q]
    _ = (J * ((Real.sqrt 2 : ℂ) * w)) * ∑ a : Fin 3 → Component, ∑ t : Spins 1,
        orderedPlaneCoefficient c cut D n z (a 0) (a 1) (a 2) * (T a t * f (t 0)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro t _
      rw [← mul_assoc (Real.sqrt s : ℂ), hEntry]
      ring
    _ = _ := by
      have hContract := contract_plane_screens c cut D n z h₀ h₁ h₂ (x.2 0) (x.2 1) f hf
      change (∑ a : Fin 3 → Component, ∑ t : Spins 1,
        orderedPlaneCoefficient c cut D n z (a 0) (a 1) (a 2) * (T a t * f (t 0))) =
        ∑ t : Component, orderedPlaneCoefficient c cut D n z (x.2 0) (x.2 1) t * f t at hContract
      rw [hContract]
      change _ = J * (w * datedGapRow c cut D n (S.wave 1 v) x.1 x.2)
      change _ = J * (w * ((Real.sqrt 2 : ℂ) * ∑ t : Component,
        orderedPlaneCoefficient c cut D n z (x.2 0) (x.2 1) t * f t))
      ring

/-- The signed Cartesian contact on the zero-spectator measure is the
matrix of the ordered gap row on the two-mode measure. -/
theorem datedGap_contact (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n)) (u v : H.E) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    (Real.sqrt s : ℂ) * (∫ p, cartesianShellContact c R D.rho ℓ s (S.wave 2 u) (S.wave 1 v) p
      ∂relativeEntry_wickShellMeasure 0) =
        (Complex.I * (c.hbar : ℂ)) *
          ∫ x : Modes 2, conj (S.wave 2 u x.1 x.2) *
            datedGapRow c cut D n (S.wave 1 v) x.1 x.2 ∂dm 2 := by
  intro s ℓ
  rw [← integral_const_mul,
    integral_congr_ae (datedGap_contact_ae S c cut D n R hR hStage u v), integral_const_mul]
  let F (x : Modes 2) := conj (S.wave 2 u x.1 x.2) * datedGapRow c cut D n (S.wave 1 v) x.1 x.2
  have hMP : MeasurePreserving wickShellPairEquiv (relativeEntry_wickShellMeasure 0) (dm 2) :=
    wickShell_pair_projection
  rw [show (∫ p : RegularWickShellCoordinates 0, F (regularPairChart p.2)
        ∂relativeEntry_wickShellMeasure 0) = ∫ x, F x ∂dm 2 from hMP.integral_comp' F]

end QG.Scalar.Scattering
