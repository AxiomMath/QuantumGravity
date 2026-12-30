import QG.Scalar.Scattering.DatedPackets.DatedTensorVector
import QG.Scalar.Scattering.DatedPackets.FastTensorBranch
import QG.Scalar.Fields.Returns.Closing.RareReturnPairTransport

/-! Free flight of a dated tensor join with a spectator in the other slot. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private freeFlight_cis from QG.Scalar.Fields.Returns.Closing.RareReturnPairTransport

def datedTensorAxes (d : Component) : Axis × Axis :=
  Sum.elim id (fun _ => (0,0)) d

def datedTensorWeight (s : Spins 2) (α : ℂ) : ℂ :=
  if ∃ l, s l = sc then 0 else α

def datedTensorIntegral (c : Constants) (cut : ShearCut) (D : RareGapCut) (L τ : ℝ)
    (b : Fin 2) (s : Spins 2) (α β : ℂ) (a d : Axis × Axis) (G : Sector 3) (q : Shell 2) : ℂ :=
  ∫ y : Space3, cis (-τ * rareSplitGap (y,q b-y)) *
    fastTensorBranch b
      (fastTensorKernel c cut D a d (datedTensorAxes (s b))
        (datedTensorWeight s α) (datedTensorWeight s β) L)
      G ![tt a.1 a.2,tt d.1 d.2,s (Fin.rev b)] (q,y)

private theorem tt_datedTensorAxes {d : Component} (h : d ≠ sc) :
    tt (datedTensorAxes d).1 (datedTensorAxes d).2 = d := by
  rcases d with ⟨i,j⟩ | ⟨⟩
  · rfl
  · exact (h rfl).elim

private theorem datedTensorIntegral_zero (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L τ : ℝ) (b : Fin 2) (s : Spins 2) (α β : ℂ) (a d : Axis × Axis) (G : Sector 3)
    (q : Shell 2) (hs : ∃ l, s l = sc) :
    datedTensorIntegral c cut D L τ b s α β a d G q = 0 := by
  simp only [datedTensorIntegral, datedTensorWeight, ite_eq_left hs, fastTensorBranch,
    fastTensorKernel, zero_mul, zero_add, mul_zero, integral_zero]

private theorem datedTensorIntegral_eq (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L τ : ℝ) (b : Fin 2) (s : Spins 2) (α β : ℂ) (a d : Axis × Axis) (f g u : Amp)
    (q : Shell 2) (hs : ¬ ∃ l, s l = sc) :
    cis (τ * ‖q b‖) *
        (∫ y, datedTensorFibre c cut D L α β (freeFlight τ f) (freeFlight τ g)
          (datedTensorAxes (s b)) a d (q b) y) *
        u (q (Fin.rev b)) (s (Fin.rev b)) =
      datedTensorIntegral c cut D L τ b s α β a d (productLabel ![f,g,u]) q := by
  rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
  unfold datedTensorIntegral
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have cis_add (r t : ℝ) : cis (r + t) = cis r * cis t := by
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hPhase : cis (-τ * rareSplitGap (y,q b-y)) =
      cis (τ * ‖q b‖) * cis (-τ * ‖y‖) * cis (-τ * ‖q b-y‖) := by
    rw [← cis_add, ← cis_add, rareSplitGap]
    simp only [add_sub_cancel]
    congr 1
    ring
  simp only [datedTensorFibre, datedTensorWeight, ite_eq_right hs, fastTensorBranch, productLabel,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, freeFlight_cis, hPhase]
  ring

/-- The flown tensor wave with a tensor spectator has the splitting-gap
phase in both orders of the daughter amplitudes. -/
theorem DatedTensorWave.phase {c : Constants} {x : Realized c}
    {cut : ShearCut} {D : RareGapCut} {L τ : ℝ} {α γ β : ℂ} {f g : Amp} {v : x.H.E}
    (h : DatedTensorWave x cut D L α γ β (freeFlight τ f) (freeFlight τ g) v)
    {u : Amp} (hu : TensorOnly u) (b : Fin 2) :
    ∀ᵐ q : Shell 2 ∂volume, ∀ s : Spins 2,
      cis (τ * ‖q b‖) * x.F.wave 1 v (fun _ => q b) (fun _ => s b) *
          u (q (Fin.rev b)) (s (Fin.rev b)) =
        (∑ a, ∑ d, datedTensorIntegral c cut D L τ b s α β a d (productLabel ![f,g,u]) q) +
          (∑ a, ∑ d, datedTensorIntegral c cut D L τ b s γ β a d (productLabel ![g,f,u]) q) := by
  obtain ⟨hScalar, hTensor⟩ := h
  have hSingle : MeasurePreserving (fun (k : Space3) (_ : Fin 1) => k) volume volume :=
    (volume_preserving_funUnique (Fin 1) Space3).symm (MeasurableEquiv.funUnique (Fin 1) Space3)
  have hParent : Measure.QuasiMeasurePreserving (fun (q : Shell 2) (_ : Fin 1) => q b) volume volume :=
    hSingle.quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure Space3)) b)
  have hSpectator : ∀ᵐ q : Shell 2 ∂volume, u (q (Fin.rev b)) sc = 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure Space3))
      (Fin.rev b)).ae hu
  filter_upwards [hParent.ae hScalar, hParent.ae (ae_all_iff.mpr hTensor), hSpectator]
    with q hsc htt huq s
  by_cases hs : ∃ l, s l = sc
  · have hZero (η : ℂ) (a d : Axis × Axis) (G : Sector 3) :
        datedTensorIntegral c cut D L τ b s η β a d G q = 0 :=
      datedTensorIntegral_zero c cut D L τ b s η β a d G q hs
    simp only [hZero, Finset.sum_const_zero, add_zero]
    obtain ⟨l, hl⟩ := hs
    have hSlot : l = b ∨ l = Fin.rev b := by
      fin_cases l <;> fin_cases b <;> decide
    rcases hSlot with rfl | rfl
    · rw [hl, hsc, mul_zero, zero_mul]
    · rw [hl, huq, mul_zero]
  · have hComponent := tt_datedTensorAxes (fun he => hs ⟨b,he⟩)
    have hRead := (htt (datedTensorAxes (s b))).1
    rw [hComponent] at hRead
    rw [hRead]
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
      datedTensorIntegral_eq c cut D L τ b s _ β _ _ _ _ u q hs]

end QG.Scalar.Scattering
