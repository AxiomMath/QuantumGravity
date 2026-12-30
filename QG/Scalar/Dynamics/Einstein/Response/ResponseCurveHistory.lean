import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveLinear
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveStep
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
import Mathlib.Data.List.MinMax

/-! Iterating a signed response step on the histories of a fixed list of marks. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private toEnergy_zero from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

set_option autoImplicit false
set_option maxHeartbeats 350000

private theorem response_history_cut_start (c : Constants) (Y : ℕ → History → ℝ → Amp)
    (b : ℕ → ℝ) {d : History} {i : ℕ} (hi : i < d.length) :
    scaleCutStart c d i Y b = fun n t =>
      Y n (d.take i) (b n+t) + energyData c ((b n+t) • d[i].1) := by
  funext n t
  simp only [scaleCutStart, scaled, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]

/-- The chosen step determines one curve per history, and the finitely many
marked steps share a single particle price. -/
theorem response_curve_history {c : Constants} {w : Realized c} {A : Shear c}
    {S : Sectors w.H} {U : Unitary w.H w.H} {G L r : ℕ → ℝ}
    (a : TestsAtMarks) (hG : ∀ n, 1 ≤ G n)
    (labels : ∀ x, ResponseCurve G x → ∀ b : ℕ → ℝ, (∀ᶠ n in atTop, |b n| ≤ r n) →
      let g := fun n t => toAmp c (toEnergy c (x n (b n+t)))
      ScaleLabelJet L g ∧
        ∀ j, Tendsto (fun n => normAmp (weightAmp (labelWeight j) (g n 0))) atTop (𝓝 0))
    (step : ∀ x, ResponseCurve G x → ∀ z T,
      ∃ y, ResponseCurve G y ∧ ResponseCurveStep w A S U L r x z T y) :
    ∃ X : History → ℕ → ℝ → Amp, (∀ d, ResponseCurve G (X d)) ∧
      ∃ K ≥ (0 : ℝ), ResponseRotations w A S U a L r K (fun n d u => toEnergy c (X d n u)) := by
  let Curve := {x : ℕ → ℝ → Amp // ResponseCurve G x}
  let advance (q : Curve) (e : Label × ℝ) : Curve :=
    ⟨(step q.1 q.2 e.1 e.2).choose, (step q.1 q.2 e.1 e.2).choose_spec.1⟩
  let path (d : History) : Curve := d.foldl advance ⟨fun _ _ => 0, ResponseCurve.zero hG⟩
  let X (d : History) : ℕ → ℝ → Amp := (path d).1
  have hNext (d : History) (i : ℕ) (hi : i < d.length) :
      path (d.take (i+1)) = advance (path (d.take i)) d[i] := by
    simp only [path, List.take_succ_eq_append_getElem hi, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  have hStep (d : History) (i : ℕ) (hi : i < d.length) :
      ResponseCurveStep w A S U L r (X (d.take i)) d[i].1 d[i].2 (X (d.take (i+1))) := by
    change ResponseCurveStep w A S U L r (path (d.take i)).1 d[i].1 d[i].2
      (path (d.take (i+1))).1
    rw [hNext d i hi]
    exact (step (path (d.take i)).1 (path (d.take i)).2 d[i].1 d[i].2).choose_spec.2
  let price (d : History) (i : Fin d.length) : ℝ := (hStep d i i.isLt).choose
  let prices : List ℝ := 0 :: a.flatMap fun mark => List.ofFn (price mark.1)
  let K := prices.foldr max 0
  have hK : 0 ≤ K := List.le_max_of_le' 0 (List.mem_cons_self ..) le_rfl
  have hPrice (mark : History × Label) (hm : mark ∈ a) (i : Fin mark.1.length) :
      price mark.1 i ≤ K := by
    apply List.le_max_of_le' 0 (l := prices) (x := price mark.1 i) _ le_rfl
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨mark, hm, List.mem_ofFn.mpr ⟨i, rfl⟩⟩)
  refine ⟨X, (fun d => (path d).2), K, hK, (fun _ _ => toEnergy_zero c), ?_⟩
  intro mark hm d b hb
  refine ⟨fun i _ => labels (X (d.take i)) (path (d.take i)).2 b hb, ?_⟩
  intro i hi
  obtain ⟨p, hp, hSmall, hSize, hStart, hEnd⟩ := (hStep d i hi).choose_spec.2 b hb
  refine ⟨p, hp, hSmall, hSize.mono (fun n hn => hn.trans
    (mul_le_mul_of_nonneg_right (hPrice mark hm ⟨i, hi⟩) (abs_nonneg (b n)))), ?_, ?_⟩
  · rw [response_history_cut_start _ _ _ hi]
    exact hStart
  · have hTime : waitTime d i = d[i].2 := by
      simp only [waitTime, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hTime]
    exact hEnd

end QG.Scalar.Dynamics.Einstein
