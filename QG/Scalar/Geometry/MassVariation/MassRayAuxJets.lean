import QG.Scalar.Geometry.MassVariation.ContinuationAuxBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Pointwise parameter jets and their separate spatial norm bounds. -/

noncomputable section
open MeasureTheory
open scoped Topology ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical

set_option synthInstance.maxSize 2048

/-- The parameter jet of the physical auxiliary fields, centered at any ray date. -/
def parameterJetAux (f : ℝ → Aux) (k : ℕ) (t : ℝ) : Aux :=
  jetAux (fun s => f (t + s)) k

theorem parameterJetAux_apply (f : ℝ → Aux) (k : ℕ) (t : ℝ)
    (i : AuxiliarySlot) (x : Space3) :
    auxiliarySlot (parameterJetAux f k t) i x =
      iteratedDeriv k (fun s => auxiliarySlot (f s) i x) t := by
  have he : auxiliarySlot (parameterJetAux f k t) i x =
      iteratedDeriv k (fun s => auxiliarySlot (f (t + s)) i x) 0 := by
    rcases i with ⟨(_ | _), (_ | _)⟩ <;> rfl
  rw [he]
  simpa only [add_zero] using congrFun
    (iteratedDeriv_comp_const_add k (fun s => auxiliarySlot (f s) i x) t) 0

/-- After shifting the parameter to a point in the chart, each auxiliary
value is smooth in that one parameter at each spatial point. -/
theorem onBranch_aux_value_contDiffAt {y : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    {v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v)
    {t : ℝ} (hnear : xNorm 6 (y + t • v - y) < d)
    (i : AuxiliarySlot) (x : Space3) (k : ℕ) :
    ContDiffAt ℝ k (fun s : ℝ => auxiliarySlot (solve (y + s • v)) i x) t := by
  obtain ⟨j, rfl⟩ := coordinateSlot_surjective i
  let u := y + t • v
  have hu : SmoothEnergy u := fun m => x_add (hy m) (x_smul t (hv m))
  have hplane := (h.2 u hu hnear).2.1 1 (fun _ => v) (fun _ => hv) x k j.val
  have hs : ContDiffAt ℝ k (fun s : ℝ =>
      ((auxFields (solve (y + s • v)))[j.val]?.getD (0 : Function3)) x) t := by
    have hc : ContDiffAt ℝ k (fun s : ℝ => fun _ : Fin 1 => s - t) t :=
      (contDiff_pi.mpr fun _ => contDiff_id.sub contDiff_const).contDiffAt
    have he : (fun _ : Fin 1 => t - t) = 0 := funext fun _ => sub_self t
    have hcomp := ContDiffAt.comp t (he.symm ▸ hplane) hc
    have htime (s : ℝ) : t + (s - t) = s := by abel
    simpa only [Function.comp_def, Fin.sum_univ_one, u, add_assoc, ← add_smul,
      htime] using hcomp
  simpa only [auxiliarySlot_coordinateSlot] using hs

/-- The spatial derivatives of the pointwise parameter jet are bounded in
Lebesgue L² along normalized directions. The assertion uses the same
spatial derivatives as the continuation's order-six jet envelope. -/
theorem onBranch_parameterJet_spatial_memLp {y : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    {v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm 6 v ≤ 1)
    {t : ℝ} (hnear : xNorm 6 (y + t • v - y) < d)
    (k : ℕ) (q : SmallBranch.AuxCoordinate) :
    let f := fun s => solve (y + s • v)
    let J := parameterJetAux f k t
    MemLp (SmallBranch.derivative J q) 2 volume ∧
      eLpNorm (SmallBranch.derivative J q) 2 volume ≤ ENNReal.ofReal (B k) := by
  intro f J
  let u := y + t • v
  have hu : SmoothEnergy u := fun m => x_add (hy m) (x_smul t (hv m))
  have hb := ((h.2 u hu hnear).2.2 v hv hn k).2
  have hJ : J = jetAux (fun s => solve (u + s • v)) k := by
    have he : (fun s => f (t + s)) = fun s => solve (u + s • v) := by
      funext s
      simp only [f, u, add_smul, add_assoc]
    change jetAux (fun s => f (t + s)) k = _
    rw [he]
  have hbound := (derivative_eLpNorm_le_constraintsNorm J q).trans (hJ.symm ▸ hb)
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top, hbound⟩


end QG.Scalar.Geometry.Dirichlet
