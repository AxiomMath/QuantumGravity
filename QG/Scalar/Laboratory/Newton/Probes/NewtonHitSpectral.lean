import QG.Scalar.Laboratory.Newton.Probes.NewtonHitColumns
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitRays
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitVisible

/-! Moving additive spectral rays and the fixed visible carrier preserve
bounded families of high-occupation columns on the original count cut. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory.NewtonHitColumns

open ScalarModel ScalarModel.BH Boson Fields Scattering

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- An additive spectral ray preserves the column estimates uniformly in
the threshold, which may vary with each member of the family. -/
theorem ray {ι : Type} {V : Set Space3} {n k : ℕ} {X : ι → Op completedHilbert}
    (hX : NewtonHitColumns V n k X) (A : ShellObservable ℝ) (h : Space3 → ℝ) (hh : Measurable h)
    (hA : ∀ n (p : Shell 1) (q : Shell n), A.value (1+n) (Fin.append p q) = h (p 0) + A.value n q)
    (hV : (∃ a, ∀ p ∈ V, h p = a) ∨ ∀ t : ℝ, ∀ᵐ p ∂volume, p ∈ V → h p ≠ t)
    (a : ι → ℝ) : NewtonHitColumns V n k (fun i => (A.spectral completedSectors).P (Iic (a i)) * X i) := by
  let E := A.spectral completedSectors
  refine hX.left (B := 1) one_pos (fun i => ?_) (fun i => ?_) (fun R hR => ?_)
  · let D := Iic (a i)
    have hD : MeasurableSet D := measurableSet_Iic
    have hP : IsStarProjection (E.P D) :=
      ⟨(E.inter D D hD hD).symm.trans (congrArg E.P (inter_self D)), E.symm D hD⟩
    exact hP.norm_le
  · have hQ : Commute (newtonHitQ n) (E.P (Iic (a i))) :=
      shell_commute completedSectors ShellObservable.number A measurableSet_Iic measurableSet_Iic
    change newtonHitQ n * (E.P (Iic (a i)) * newtonHitQ n) = E.P (Iic (a i)) * newtonHitQ n
    rw [← mul_assoc, hQ.eq, mul_assoc, (newtonHitQ_mul (le_refl n)).1]
  · exact (newton_hit_ray A h hh hA hV n hR).reindex a

/-- The physical visible carrier preserves the same boundedness, count
and uniform high-occupation conditions as the individual ray tests. -/
theorem visible {ι : Type} {V : Set Space3} {n k : ℕ} {X : ι → Op completedHilbert}
    (hX : NewtonHitColumns V n k X) (c : Constants) (first i : ℕ) (stage : ℕ → ℕ)
    (hV : ∀ p ∈ V, (r i ^ 4)⁻¹ ≤ frequency c p) :
    NewtonHitColumns V n k (fun t => outerVisibleCarrierProjection completedSectors c first i stage * X t) := by
  let P (A : Op completedHilbert) : Prop :=
    ∀ {Y : ι → Op completedHilbert}, NewtonHitColumns V n k Y →
      NewtonHitColumns V n k (fun t => A * Y t)
  have hOne : P 1 := by
    intro Y hY
    simpa only [one_mul] using hY
  have hMul (A B : Op completedHilbert) (hA : P A) (hB : P B) : P (A * B) := by
    intro Y hY
    simpa only [mul_assoc] using hA (hB hY)
  have hCompl (A : Op completedHilbert) (hA : P A) : P (1 - A) := by
    intro Y hY
    simpa only [sub_mul, one_mul] using hY.sub (hA hY)
  have hCarrier : P (outerVisibleCarrierProjection completedSectors c first i stage) :=
    newton_hit_visible c first i stage hV P hOne hMul hCompl (by
      intro A h hh hAdd hProfile s Y hY
      exact hY.ray A h hh hAdd hProfile (fun _ => s))
  exact hCarrier hX

end QG.Scalar.Laboratory.NewtonHitColumns
