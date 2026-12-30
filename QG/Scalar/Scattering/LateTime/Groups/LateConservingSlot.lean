import QG.Scalar.Scattering.LateTime.Groups.LateRadialColumn
import QG.Scalar.Scattering.Transport.FieldSlotDecay
import QG.Scalar.Scattering.LowerClock.LowerClockSlotLimit

/-! The local radial multiplier commutes through the exact conservation
measure. The two orders contribute the same signed half of the slot. -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

open private lowerClock_cartesianMeasure from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_rawColumn lowerClock_conjugateColumn
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_rawColumn_ae from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private LowerClockSlotBound lowerClock_slotMeasure lowerClock_slotTerm
  lowerClock_slotLeft lowerClock_slotRight lowerClock_slot_coords_quasi
  lowerClock_slotForm lowerClock_slotForm_apply from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_slotGenerator lowerClock_slotGenerator_free_inner
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotLimit
open private star_lateRadialSymbol from QG.Scalar.Scattering.LateTime.Groups.LateRadialProduct

variable {c : Constants} {x : Realized c} {m l n : ℕ}

private theorem lateRadialColumn_ae (ϑ : Cutoff) (w : ℝ) (m n : ℕ)
    (a : Spins n) (i : Spins (2+m)) (u : x.H.E) (t : ℝ) :
    lateRadialColumn ϑ w m n a i t u =ᵐ[lowerClock_cartesianMeasure m n] fun z =>
      let P := total (c.hbar • z.2)
      lateRadialSymbol ϑ w (t/c.hbar) (invariantMass P ^ 2 / P.1) *
        lowerClock_rawColumn ϑ m n a i u z := by
  refine (lateRadialScreen_return ϑ w m n a i u t).trans ?_
  filter_upwards [lowerClock_rawColumn_ae ϑ m n a i u] with z h
  rw [h]

/-- The multiplier uses the active four-momentum and leaves the
spectators unchanged. -/
def lateKernel (c : Constants) (ϑ : Cutoff) (w t : ℝ) {r s : ℕ}
    (K : KernelRS r s) : KernelRS r s := fun p q i j =>
  -lateRadialSymbol ϑ w (t/c.hbar) (invariantMass (total p) ^ 2 / (total p).1) / 2 * K p q i j

variable (p : Packets x) (K : KernelRS (2+m) (2+l)) (ϑ : Cutoff)
  (w : ℝ) (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l))
  {C : ℝ} (hC : LowerClockSlotBound p K n i j C) (t : ℝ)

private theorem lateSlot_flip (u v : x.H.E) :
    let Q := lowerClock_slotForm p K n i j hC
    Q (lowerClock_rawColumn ϑ m n a i u) (lateRadialColumn ϑ w l n a j t v) =
      -Q (lateRadialColumn ϑ w m n a i t u) (lowerClock_rawColumn ϑ l n a j v) := by
  let μ := p.measure (2+m) (2+l)
  have hμ := p.coarea (2+m) (2+l) (by omega) (by omega)
  let := conservation_sigmaFinite hμ
  obtain ⟨hL,hR⟩ := lowerClock_slot_coords_quasi p m l n
  have hc := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n))) (ν := μ)).ae hμ.1
  dsimp only
  rw [lowerClock_slotForm_apply, lowerClock_slotForm_apply, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hc, hL.ae (lateRadialColumn_ae ϑ w m n a i u t),
    hR.ae (lateRadialColumn_ae ϑ w l n a j v t)] with z hz hu hv
  unfold lowerClock_slotTerm
  rw [hu,hv]
  simp only [lowerClock_slotLeft,lowerClock_slotRight,smul_inv_smul₀ c.quantum.ne',
    hz.2.2,map_mul]
  have hs : ∀ r, conj (lateRadialSymbol ϑ w (t/c.hbar) r) =
      -lateRadialSymbol ϑ w (t/c.hbar) r := star_lateRadialSymbol ϑ w (t/c.hbar)
  rw [hs]
  ring

def lateSlot : Op x.H :=
  (-1/2 : ℂ) • (lowerClock_rawColumn ϑ l n a j).adjoint.comp
    ((fieldSlotOperator p K n i j hC).comp (lateRadialColumn ϑ w m n a i t))

theorem lateSlot_inner (u v : x.H.E) :
    ⟪v,lateSlot p K ϑ w a i j hC t u⟫_ℂ =
      (-1/2 : ℂ) * lowerClock_slotForm p K n i j hC (lateRadialColumn ϑ w m n a i t u)
        (lowerClock_rawColumn ϑ l n a j v) := by
  rw [lateSlot,smul_apply,inner_smul_right,comp_apply,comp_apply,adjoint_inner_right,
    fieldSlotOperator_inner]

theorem lateSlot_entry (u v : x.H.E) :
    let F := lowerClock_slotTerm c (lateKernel c ϑ w t K) i j
      (lowerClock_rawColumn ϑ m n a i u) (lowerClock_rawColumn ϑ l n a j v)
    Integrable F (lowerClock_slotMeasure p m l n) ∧
      ⟪v,lateSlot p K ϑ w a i j hC t u⟫_ℂ = ∫ z, F z ∂lowerClock_slotMeasure p m l n := by
  intro F
  let G := lowerClock_slotTerm c K i j (lateRadialColumn ϑ w m n a i t u)
    (lowerClock_rawColumn ϑ l n a j v)
  have he : (fun z => (-1/2 : ℂ) * G z) =ᵐ[lowerClock_slotMeasure p m l n] F := by
    filter_upwards [(lowerClock_slot_coords_quasi p m l n).1.ae
      (lateRadialColumn_ae ϑ w m n a i u t)] with z hz
    dsimp only [G,F,lowerClock_slotTerm,lateKernel]
    rw [hz]
    simp only [lowerClock_slotLeft,smul_inv_smul₀ c.quantum.ne']
    ring
  refine ⟨((hC _ _).1.const_mul (-1/2 : ℂ)).congr he,?_⟩
  rw [lateSlot_inner,lowerClock_slotForm_apply,← integral_const_mul]
  exact integral_congr_ae he

/-- Both differences are tested on the untransformed angular row.
The output difference can be moved to the angular density by duality. -/
theorem lateSlot_error_inner (hw : WidthValid (some w)) (u v : x.H.E) :
    let Q := lowerClock_slotForm p K n i j hC
    ⟪v,delayFreeConjugate x (lowerClock_slotGenerator p K ϑ w a i j hC) t u -
      lateSlot p K ϑ w a i j hC t u⟫_ℂ =
      (Q (lowerClock_rawColumn ϑ m n a i u)
        (lowerClock_conjugateColumn ϑ w l n a j t v - lateRadialColumn ϑ w l n a j t v) -
      Q (lowerClock_conjugateColumn ϑ w m n a i t u - lateRadialColumn ϑ w m n a i t u)
        (lowerClock_rawColumn ϑ l n a j v)) / 4 := by
  dsimp only
  rw [inner_sub_right, lowerClock_slotGenerator_free_inner p K ϑ hw a i j hC t u v,
    lateSlot_inner,map_sub,map_sub,sub_apply,lateSlot_flip p K ϑ w a i j hC t u v]
  ring

end QG.Scalar.Scattering
