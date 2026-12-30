import QG.Scalar.Measurements.Stations.Readout.StationSharpMoment
import QG.Spectral.Calculus

/-! The selected physical quadrature on the sharp image of the actual
encoded writer, including its maximal graph domain. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral QG.Canonical.StationFlags
open private changeNumber_other from QG.Scalar.Laboratory.Controls.LabOpeningLocality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
variable {N : ℕ} {k : Scale N}
variable {lab : Apparatus x} {T : OscFrame w k.Ports}
variable {R : Columns lab.equipment (RegisterIndex k)}
variable {I : Finset k.Ports} {key : Key k} {F : Unitary lab.H lab.H}
variable {encode : Iso k.Message lab.equipment}

def stationWave {H : Hilbert} (A : Spectrum H) (t : ℝ) : Unitary H H :=
  unitaryPhase A (waveBB t) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])

theorem stationWave_stone {H : Hilbert} (A : Spectrum H) : Stone A (stationWave A) :=
  stoneOfGroup _ (fun _ _ => rfl)

private theorem stationPair_raising
    (hF : Sharp lab T R I key F) (j : AxisIndex ↥I)
    (a b : k.Ports → ℕ) (y : Key k → Bool) (u : T.rem.E) (v : R.rem.E) (m : ℕ) :
    F (lab.split.pair (T.V a u) (R.V (changeNumber b j.1.val m,y) v)) =
      lab.split.pair (T.V (changeNumber (maskReplace a b I) j.1.val m) u)
        (R.V (maskReplace b a I, @Function.update (Key k) (fun _ => Bool) (Classical.decEq _) y key (!y key)) v) := by
  rw [hF]
  have hLeft : maskReplace a (changeNumber b j.1.val m) I =
      changeNumber (maskReplace a b I) j.1.val m := by
    funext i
    by_cases hi : i = j.1.val
    · subst i
      simp [maskReplace, changeNumber]
    · simp only [maskReplace, changeNumber_other _ m hi]
      by_cases hj : i ∈ I <;> simp [hj]
  have hRight : maskReplace (changeNumber b j.1.val m) a I = maskReplace b a I := by
    funext i
    by_cases hi : i = j.1.val
    · subst i
      simp [maskReplace]
    · simp only [maskReplace, changeNumber_other _ m hi]
      by_cases hj : i ∈ I <;> simp [hj]
  rw [hLeft, hRight]

private theorem stationSharp_on_columns (M : LetterMoments R encode)
    (hF : Sharp lab T R I key F) (j : AxisIndex ↥I) (A : Spectrum lab.H)
    (hA : ∀ a b z, Graph (w.Φ (axis T (j.1.val,j.2))).operator a z →
      Graph A.operator (lab.split.pair a b) (lab.split.pair z b))
    (a b : k.Ports → ℕ) (y : Key k → Bool) (u : T.rem.E) (v : R.rem.E) :
    ∃ z, Graph (M.quad (j.1.val,j.2)).operator (R.V (b,y) v) z ∧
      Graph A.operator (F (lab.split.pair (T.V a u) (R.V (b,y) v)))
        ((Real.sqrt 2)⁻¹ • F (lab.split.pair (T.V a u) z)) := by
  let i := j.1.val
  let a' := maskReplace a b I
  let b' := maskReplace b a I
  let y' := @Function.update (Key k) (fun _ => Bool) (Classical.decEq _) y key (!y key)
  let p := fun m => R.V (changeNumber b i m,y) v
  let l := pairWith (QG.Scalar.Records.swapLegs lab.split) (T.V a u)
  let r := pairWith lab.split (R.V (b',y') v)
  have hCount : a' i = b i := by simp [a', i, maskReplace]
  have hShift (m : ℕ) : F (l (p m)) = r (T.V (changeNumber a' i m) u) :=
    stationPair_raising hF j a b y u v m
  have hGraph := M.ladder (i,j.2) b y v
  dsimp only at hGraph
  refine ⟨_, hGraph, ?_⟩
  have hPhys := T.numbers i a' u
  dsimp only at hPhys
  have hSource := hF a b y u v
  rw [hSource]
  change Graph A.operator (r (T.V a' u))
    ((Real.sqrt 2)⁻¹ • F (l (if j.2 then
      Complex.I • ((Real.sqrt ((b i : ℝ)+1)) • p (b i+1) -
        (Real.sqrt (b i)) • p (b i-1)) else
      (Real.sqrt ((b i : ℝ)+1)) • p (b i+1) +
        (Real.sqrt (b i)) • p (b i-1))))
  rcases j with ⟨j,s⟩
  cases s
  · have h := hA _ (R.V (b',y') v) _ hPhys.1
    change Graph A.operator (r (T.V a' u)) (r _) at h
    convert h using 1
    simp only [Bool.false_eq_true, ite_false, map_add, map_smul, hShift, hCount,
      ← Complex.coe_smul, Complex.ofReal_inv]
  · have h := hA _ (R.V (b',y') v) _ hPhys.2
    change Graph A.operator (r (T.V a' u)) (r _) at h
    convert h using 1
    simp only [ite_true, map_smul, map_sub, hShift, hCount, ← Complex.coe_smul,
      Complex.ofReal_inv, smul_smul, div_eq_mul_inv, mul_comm Complex.I]

/-- The exchanged scaled physical axis acts as the incoming equipment
quadrature. The field input is arbitrary, including the installed vacuum. -/
theorem stationSharp_axis_graph (M : LetterMoments R encode)
    (hF : Sharp lab T R I key F) (j : AxisIndex ↥I) (A : Spectrum lab.H)
    (hA : ∀ a b z, Graph (w.Φ (axis T (j.1.val,j.2))).operator a z →
      Graph A.operator (lab.split.pair a b) (lab.split.pair z b))
    (a : x.H.E) {β : Type} [Fintype β]
    (n : β → k.Ports → ℕ) (y : β → Key k → Bool) (v : β → R.rem.E) (d : β → ℂ)
    {z : lab.equipment.E}
    (hz : Graph (M.quad (j.1.val,j.2)).operator (∑ b, d b • R.V (n b,y b) (v b)) z) :
    Graph A.operator (F (lab.split.pair a (∑ b, d b • R.V (n b,y b) (v b))))
      ((Real.sqrt 2)⁻¹ • F (lab.split.pair a z)) := by
  let f : lab.equipment.E →L[ℂ] lab.H.E :=
    F.toContinuousLinearEquiv.toContinuousLinearMap.comp (pairWith (QG.Scalar.Records.swapLegs lab.split) a)
  suffices hCol : ∀ n y v, ∃ p, Graph (M.quad (j.1.val,j.2)).operator (R.V (n,y) v) p ∧
      Graph A.operator (f (R.V (n,y) v)) ((Real.sqrt 2)⁻¹ • f p) by
    choose p hp hF' using fun b : β => hCol (n b) (y b) (v b)
    have hsum := stationLetterGraph_sum _ _ d hp
    have he := QG.Spectral.graphUnique hz hsum
    change Graph A.operator (f _) ((Real.sqrt 2)⁻¹ • f z)
    rw [he, map_sum, map_sum]
    simp only [map_smul, Finset.smul_sum, smul_comm ((Real.sqrt 2)⁻¹)]
    exact stationLetterGraph_sum _ _ d hF'
  intro n y v
  let p (m : ℕ) := R.V (changeNumber n j.1.val m,y) v
  let q := if j.2 then
      Complex.I • ((Real.sqrt ((n j.1.val : ℝ)+1) : ℂ) • p (n j.1.val+1) -
        (Real.sqrt (n j.1.val) : ℂ) • p (n j.1.val-1)) else
      (Real.sqrt ((n j.1.val : ℝ)+1) : ℂ) • p (n j.1.val+1) +
        (Real.sqrt (n j.1.val) : ℂ) • p (n j.1.val-1)
  have hq : Graph (M.quad (j.1.val,j.2)).operator (R.V (n,y) v) q := M.ladder _ _ _ _
  refine ⟨q, hq, ?_⟩
  let C : x.H.E →L[ℂ] lab.H.E × lab.H.E :=
    (F.toContinuousLinearEquiv.toContinuousLinearMap.comp (pairWith lab.split (R.V (n,y) v))).prod
      (((Real.sqrt 2)⁻¹ : ℝ) • (F.toContinuousLinearEquiv.toContinuousLinearMap.comp (pairWith lab.split q)))
  let D := A.operator.graph.comap C.toLinearMap
  have hclosed : IsClosed (D : Set x.H.E) :=
    (multClosed A (by fun_prop : Measurable (fun e : ℝ => (e : ℂ)))).preimage C.continuous
  apply graphMem.mpr
  change a ∈ D
  apply hclosed.closure_subset_iff.mpr _ (T.total a)
  apply Submodule.span_le.mpr
  intro b hb
  obtain ⟨m,u,rfl⟩ := Set.mem_iUnion.mp hb
  obtain ⟨p,hp,hg⟩ := stationSharp_on_columns M hF j A hA m n y u v
  rw [QG.Spectral.graphUnique hp hq] at hg
  exact graphMem.mp hg

end QG.Scalar.Measurements.Stations
