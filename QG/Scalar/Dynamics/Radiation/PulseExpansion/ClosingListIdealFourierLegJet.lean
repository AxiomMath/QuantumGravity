import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealFourier
import QG.Boson.Symbol.PlaneJet
import QG.Geometry.Hamiltonian.VertexFields
import QG.Scalar.Fields.Returns.Laws.MixedScalarFourier

/-! The finite Schwartz coordinates of the physical cubic jet. -/

noncomputable section

open MeasureTheory
open scoped Classical Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Geometry
open private transform_testD from QG.Scalar.Fields.Returns.Laws.MixedScalarFourier

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The spatial metric, its first and second derivatives, and the momentum. -/
def pulseRealJet (z : Label) (x : Space3) : CubicJet :=
  ((tensorAt z.1.1 x).map Complex.ofReal,
    (fun d => (matD (tensorAt z.1.1) d x).map Complex.ofReal),
    (fun e d => (matD (matD (tensorAt z.1.1) d) e x).map Complex.ofReal),
    (tensorAt z.2.1 x).map Complex.ofReal)

/-- The angular Fourier transform of the four spatial jet components. -/
def pulseFourierJet (z : Label) (k : Space3) : CubicJet :=
  let Q := tensorEntries (fourierSlice z.1 k)
  (Q, (fun d => (Complex.I * (k d : ℂ)) • Q),
    (fun e d => ((Complex.I * (k e : ℂ)) * (Complex.I * (k d : ℂ))) • Q),
    tensorEntries (fourierSlice z.2 k))

private abbrev PulseJetIndex := (Axis × Axis) ⊕
  ((Axis × Axis × Axis) ⊕ ((Axis × Axis × Axis × Axis) ⊕ (Axis × Axis)))

private def pulseJetLinear : (PulseJetIndex → ℂ) →ₗ[ℂ] CubicJet where
  toFun a :=
    (Matrix.of (fun i j => a (.inl (i,j))),
      (fun d => Matrix.of (fun i j => a (.inr (.inl (d,i,j))))),
      (fun e d => Matrix.of (fun i j => a (.inr (.inr (.inl (e,d,i,j)))))),
      Matrix.of (fun i j => a (.inr (.inr (.inr (i,j))))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def pulseJetTest (z : Label) : PulseJetIndex → Test
  | .inl (i,j) => z.1.1.val i j
  | .inr (.inl (d,i,j)) => testD d (z.1.1.val i j)
  | .inr (.inr (.inl (e,d,i,j))) => testD e (testD d (z.1.1.val i j))
  | .inr (.inr (.inr (i,j))) => z.2.1.val i j

private theorem pulseJet_expand (a : PulseJetIndex → ℂ) :
    (∑ i, a i • pulseJetLinear (Pi.single i 1)) = pulseJetLinear a := by
  simp only [← map_smul, ← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

private theorem pulseJet_real (z : Label) (x : Space3) :
    pulseJetLinear (fun i => (pulseJetTest z i x : ℂ)) = pulseRealJet z x := rfl

private theorem pulseJet_fourier (z : Label) (k : Space3) :
    pulseJetLinear (fun i => transform (pulseJetTest z i) k) = pulseFourierJet z k := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext d
      ext i j
      change transform (testD d (z.1.1.val i j)) k =
        (Complex.I * (k d : ℂ)) * transform (z.1.1.val i j) k
      exact transform_testD _ _ _
    · apply Prod.ext
      · funext e d
        ext i j
        change transform (testD e (testD d (z.1.1.val i j))) k =
          ((Complex.I * (k e : ℂ)) * (Complex.I * (k d : ℂ))) * transform (z.1.1.val i j) k
        simp only [transform_testD, mul_assoc]
      · rfl

/-- The spatial cubic jet and the signed plane jet have the same integral
after the angular Fourier normalization. -/
theorem pulseFourierJet_integral (z : Label) :
    let D := symmetrizedTrilinear cubicJetDifferential
    Integrable (fun x => D (fun _ => pulseRealJet z x)) ∧
      Integrable (fun p => D (fun j => pulseFourierJet z (planeTriple p j))) ∧
      (∫ x, D (fun _ => pulseRealJet z x)) =
        (((2 * Real.pi)^(-3/2 : ℝ) : ℝ) : ℂ) *
          ∫ p, D (fun j => pulseFourierJet z (planeTriple p j)) := by
  dsimp only
  let D := symmetrizedTrilinear cubicJetDifferential
  have h := pulseFourier_multilinear (fun i => pulseJetLinear (Pi.single i 1)) (pulseJetTest z) D
  dsimp only at h
  simpa only [pulseJet_expand, pulseJet_real, pulseJet_fourier] using h

end QG.Scalar.Dynamics.Radiation
