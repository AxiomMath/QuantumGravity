import QG.Scalar.Laboratory.Controls.LabFrameSynthesis
import QG.Scalar.Laboratory.Controls.LabFrameInsertion
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini

/-! Square integrability and sector validity of the literal labelled slice. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson
open private splitHigh_pull from QG.Scalar.Laboratory.Controls.LabFrameSynthesis
open private tailPerm tailPerm_high tailPerm_low from QG.Scalar.Laboratory.Controls.LabFrameInsertion

set_option autoImplicit false

variable {c : Constants}

private theorem labelHigh_measurable (c : Constants) (j : ℕ) :
    MeasurableSet {p : Forty | highSupport c j p} := by
  rw [show {p : Forty | highSupport c j p} = ⋂ i : Fin 40,
    {p : Forty | |c.length * ‖p i‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ)} by
      ext p
      delta highSupport
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt ((measurable_pi_apply i).norm.const_mul _ |>.sub_const _ |>.abs) measurable_const

/-- Each fixed low spin of the labelled slice is square integrable in the joint variables. -/
theorem splitHigh_joint (x : Realized c) (j : ℕ) (v : x.H.E) (m : ℕ) (a : Spins m) :
    MemLp (fun y : Forty × Shell m => splitHigh x j v y.1 m y.2 a) 2 (volume.prod volume) := by
  let z : ℂ := Real.sqrt (((40 + m).factorial : ℝ) / m.factorial)
  let f (q : Shell (40 + m)) := x.F.wave (40 + m) v q (Fin.append (fun _ : Fin 40 => sc) a)
  let g (y : Forty × Shell m) := z * f (Fin.append y.1 y.2)
  let E : Set (Forty × Shell m) := Prod.fst ⁻¹' {p : Forty | highSupport c j p}
  have hf : MemLp f 2 volume := (x.F.valid (40 + m) v).1 _
  have hg : MemLp g 2 (volume.prod volume) :=
    (hf.comp_measurePreserving (Scattering.fin_append_volume_preserving 40 m)).const_smul z
  have hE : MeasurableSet E := measurable_fst (labelHigh_measurable c j)
  exact hg.indicator hE.nullMeasurableSet

private theorem append_comp_tailPerm {T : Type} {m : ℕ} (p : Fin 40 → T) (k : Fin m → T)
    (σ : Equiv.Perm (Fin m)) : Fin.append p (k ∘ σ) = Fin.append p k ∘ tailPerm σ := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp only [Function.comp_apply, tailPerm_high σ l, Fin.append_left]
  · simp only [Function.comp_apply, tailPerm_low σ l, Fin.append_right]

private theorem append_update_right {T : Type} {m : ℕ} (p : Fin 40 → T) (k : Fin m → T)
    (l : Fin m) (b : T) : Fin.append p (Function.update k l b) =
      Function.update (Fin.append p k) (Fin.natAdd 40 l) b := by
  funext i
  refine Fin.addCases (fun d => ?_) (fun d => ?_) i
  · have hd : Fin.castAdd m d ≠ Fin.natAdd 40 l := by
      intro h
      have he := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at he
      omega
    rw [Fin.append_left, Function.update_of_ne hd, Fin.append_left]
  · simp only [Fin.append_right, Function.update_apply, (Fin.natAdd_injective m 40).eq_iff]

/-- Almost every high position in momentum space leaves a valid symmetric low sector. -/
theorem splitHigh_valid (x : Realized c) (j : ℕ) (v : x.H.E) (m : ℕ) :
    ∀ᵐ p : Forty ∂volume, SymmetricSector (splitHigh x j v p m) := by
  let z : ℂ := Real.sqrt (((40 + m).factorial : ℝ) / m.factorial)
  let head : Spins 40 := fun _ => sc
  have hLp := ae_all_iff.mpr fun a : Spins m =>
    QG.Scalar.Binding.BindingSourceFubini.ae_memLp_fibreSection (splitHigh_joint x j v m a)
  have hPerm := ae_all_iff.mpr fun σ : Equiv.Perm (Fin m) =>
    splitHigh_pull ((x.F.valid (40 + m) v).2.1 (tailPerm σ))
  have hScreen := splitHigh_pull ((x.F.valid (40 + m) v).2.2)
  filter_upwards [hLp, hPerm, hScreen] with p hpLp hpPerm hpScreen
  refine ⟨hpLp, fun σ => ?_, ?_⟩
  · filter_upwards [hpPerm σ] with k hk a
    delta splitHigh
    rw [append_comp_tailPerm, append_comp_tailPerm, hk]
  · filter_upwards [hpScreen] with k hk a l
    delta splitHigh
    by_cases hHigh : highSupport c j p
    · have hs := screen_smul z (hk (Fin.append head a) (Fin.natAdd 40 l))
      change Screen ((Fin.append p k) (Fin.natAdd 40 l)) (fun b =>
        z * x.F.wave (40 + m) v (Fin.append p k)
          (Function.update (Fin.append head a) (Fin.natAdd 40 l) b)) at hs
      simpa only [hHigh, ite_true, z, head, append_update_right, Fin.append_right] using hs
    · simp only [hHigh, ite_false]
      exact screen_zero (k l)

end QG.Scalar.Measurements.Laboratory
