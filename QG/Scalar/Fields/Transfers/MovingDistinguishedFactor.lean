import QG.Scalar.Fields.Transfers.MovingDistinguishedTransfer
import QG.Boson.Removal.Normal

/-! Separating unchanged spectators from a translated midpoint row. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel
open private movingTransferMomentum_preserving movingTransferOrder_preserving
  from QG.Scalar.Fields.Transfers.MovingDistinguishedTransfer

variable {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]

theorem movingDistinguishedTransfer_congr (μ : Measure A) (ν : Measure B) (ρ : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    {q : A × B → Space3} (hq : Measurable q)
    (K : (A × (Space3 × X)) × B → ℂ) {v v' : B × (Space3 × X) → ℂ}
    (hv : v =ᵐ[ν.prod (volume.prod ρ)] v') :
    movingDistinguishedTransfer ν q K v =ᵐ[μ.prod (volume.prod ρ)]
      movingDistinguishedTransfer ν q K v' := by
  let η := (volume : Measure Space3).prod ρ
  have hP := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν.prod η)).comp
    ((measurePreserving_prodAssoc μ ν η).quasiMeasurePreserving.comp
      ((movingTransferMomentum_preserving (ν := μ.prod ν) (ρ := ρ) hq).quasiMeasurePreserving.comp
        (movingTransferOrder_preserving μ ν η).quasiMeasurePreserving))
  have hEq := Measure.ae_ae_of_ae_prod (hP.ae hv)
  filter_upwards [hEq] with p hp
  apply integral_congr_ae
  exact hp.mono fun b hb => congrArg (K (p,b) * ·) hb

/-- For a midpoint row independent of the untouched spectators, a
pair with separated spectator factors is their exact pairing times
the active coefficient with the same momentum transfer. -/
theorem movingDistinguishedTransfer_factor (μ : Measure A) (ν : Measure B) (ρ : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (q : A × B → Space3) (K : (A × Space3) × B → ℂ)
    (u : A × Space3 → ℂ) (v : B × Space3 → ℂ) (s t : X → ℂ) :
    (∫ p, conj (u (p.1,p.2.1) * s p.2.2) *
      movingDistinguishedTransfer ν q (fun z => K ((z.1.1,z.1.2.1),z.2))
        (fun z => v (z.1,z.2.1) * t z.2.2) p ∂μ.prod (volume.prod ρ)) =
    (∫ p : A × Space3, conj (u p) * (∫ b, K (p,b) * v (b,p.2+q (p.1,b)) ∂ν)
      ∂μ.prod volume) * (∫ x, conj (s x) * t x ∂ρ) := by
  let F (p : A × Space3) := conj (u p) * (∫ b, K (p,b) * v (b,p.2+q (p.1,b)) ∂ν)
  let G (p : X) := conj (s p) * t p
  calc
    _ = ∫ p : A × (Space3 × X), F (p.1,p.2.1) * G p.2.2 ∂μ.prod (volume.prod ρ) := by
      apply integral_congr_ae
      filter_upwards with p
      have he :
          (∫ b, K ((p.1,p.2.1),b) * (v (b,p.2.1+q (p.1,b)) * t p.2.2) ∂ν) =
            (∫ b, K ((p.1,p.2.1),b) * v (b,p.2.1+q (p.1,b)) ∂ν) * t p.2.2 := by
        simp_rw [← mul_assoc,integral_mul_const]
      simp only [movingDistinguishedTransfer,he,F,G,map_mul]
      ring
    _ = ∫ p : (A × Space3) × X, F p.1 * G p.2 ∂(μ.prod volume).prod ρ :=
      ((measurePreserving_prodAssoc μ (volume : Measure Space3) ρ).integral_comp'
        (fun p : A × (Space3 × X) => F (p.1,p.2.1) * G p.2.2)).symm
    _ = _ := integral_prod_mul F G

end QG.Scalar.Fields
