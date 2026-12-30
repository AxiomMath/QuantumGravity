import QG.Scalar.Laboratory.Communication.Probes.SignSplit

/-! The transfer to two blocks of momenta is just a permutation of
Cartesian factors. Each spin and sign keeps its original slot. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

namespace SignSplit

variable {m d e : ℕ} {a : Fin m → Bool} (P : SignSplit a d e)

def chart : Shell d × Shell e ≃ᵐ Shell m :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin e => Space3)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Space3) P.order)

theorem chart_apply (q : Shell d × Shell e) : P.chart q = P.collect q := by
  funext i
  obtain ⟨j,rfl⟩ := P.order.surjective i
  simp only [chart, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply,
    collect, Equiv.symm_apply_apply]
  cases j <;> rfl

theorem chart_preserving : MeasurePreserving P.chart volume volume :=
  (measurePreserving_piCongrLeft (fun _ : Fin m => (volume : Measure Space3)) P.order).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ => (volume : Measure Space3)))

theorem integral (F : Shell m → ℂ) :
    (∫ q, F q) = ∫ p : Shell d × Shell e, F (P.collect p) := by
  simp_rw [← P.chart_apply]
  exact (P.chart_preserving.integral_comp' F).symm

def left (s : Spins m) : Spins d := fun i => s (P.order (.inl i))

def right (s : Spins m) : Spins e := fun i => s (P.order (.inr i))

/-- Apply the cut factors after sorting the two signs. -/
def ordered (R : Smoothing) (F : Shell m → ℂ) (ρ : ℝ) (r : Space3)
    (p : Shell d × Shell e) : ℂ :=
  labSplitTimeFactor R ρ ((∑ i, ‖p.1 i‖) - ∑ i, ‖p.2 i‖) *
    labSplitCenterFactor R ρ r ((∑ i, p.1 i) - ∑ i, p.2 i) * F (P.collect p)

theorem average (R : Smoothing) (F : Shell m → ℂ) (ρ : ℝ) (r : Space3)
    (p : Shell d × Shell e) :
    signedAverage R a F ρ r (P.collect p) = P.ordered R F ρ r p := by
  rw [signedAverage, P.frequency, P.vector]
  rfl

theorem entry (R : Smoothing) (s : Spins m) (F : ℕ → Shell m → ℂ)
    (ρ : ℝ) (r : Space3) (n : ℕ) (f g : Amp) :
    signedEntry R a s F ρ r n f g = ∫ p,
      P.ordered R (F n) ρ r p * conj (modeProd f (p.1, P.left s)) *
        modeProd g (p.2, P.right s) := by
  rw [signedEntry, P.integral]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [P.average, P.inputs, mul_assoc]
  rfl

end SignSplit

end QG.Scalar.Measurements.Laboratory
