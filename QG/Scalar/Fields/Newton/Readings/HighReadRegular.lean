import QG.Scalar.Fields.Newton.Readings.NewtonReadWords
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous

/-! Graph regularity of each reading layer along a continuous path. -/

noncomputable section

open Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open private broad_regular_add broad_regular_mul broad_regular_smul
  from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A reading layer of degree `i` varies continuously on each core
vector and costs `i` graph orders uniformly on the compact path. -/
theorem high_read_regular {H : Hilbert} {J : Spectrum H} (_hJ : J.nonnegative)
    {I : Set ℝ} (hI : IsCompact I) {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    {x : ℝ → Fin d → ℝ} (hx : ContinuousOn x I)
    (T : Fin d → ℝ → Module.End ℂ (movingEnergyCore J))
    (hT : ∀ j, BroadRegular J I 1 (T j))
    (hPower : ∀ j v m, ContinuousOn (fun s => movingCorePower J m (T j s v)) I) :
    ∀ i, BroadRegular J I i (fun s => newtonReadLayer g (x s) (fun j => T j s) i) := by
  have hOne : BroadRegular J I 0 (fun _ => (1 : Module.End ℂ (movingEnergyCore J))) := by
    refine ⟨fun _ => continuousOn_const, fun m => ⟨1,zero_le_one,fun s hs v => ?_⟩⟩
    simp
  have hWord (i : ℕ) (a : Fin i → Fin d) :
      BroadRegular J I i (fun s => newtonReadWord (fun j => T j s) a) := by
    induction i with
    | zero => simpa [newtonReadWord] using hOne
    | succ i ih =>
      have hSplit (s : ℝ) : newtonReadWord (fun j => T j s) a =
          newtonReadWord (fun j => T j s) (fun k => a k.castSucc) * T (a (Fin.last i)) s := by
        simp only [newtonReadWord, List.ofFn_succ', List.concat_eq_append,
          List.prod_append, List.prod_singleton]
      simpa only [hSplit] using
        broad_regular_mul (ih (fun k => a k.castSucc)) (hT (a (Fin.last i))) (hPower (a (Fin.last i)))
  intro i
  let term (a : Fin i → Fin d) (s : ℝ) :=
    (newtonReadCoefficient g (x s) i a : ℂ) • newtonReadWord (fun j => T j s) a
  have hTerm (a : Fin i → Fin d) : BroadRegular J I i (term a) := by
    apply broad_regular_smul hI _ (hWord i a)
    have hEval : Continuous (fun y => iteratedFDeriv ℝ i g y (fun j => Pi.single (a j) 1)) :=
      (continuous_eval_const _).comp (hg.continuous_iteratedFDeriv (by simp))
    exact Complex.continuous_ofReal.comp_continuousOn ((hEval.comp_continuousOn hx).div_const _)
  have hSum (A : Finset (Fin i → Fin d)) : BroadRegular J I i (fun s => ∑ a ∈ A, term a s) := by
    classical
    induction A using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨fun _ => continuousOn_const, fun m => ⟨0,le_rfl,fun s hs v => ?_⟩⟩
      simp
    | insert a A hNot ih =>
      simpa only [Finset.sum_insert hNot] using broad_regular_add (hTerm a) ih
  exact hSum Finset.univ

end QG.Scalar.Fields
