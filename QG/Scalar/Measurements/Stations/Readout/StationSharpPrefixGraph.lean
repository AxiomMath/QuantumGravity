import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixTransport

/-! Exact graph on entangled inputs with a bound only on the selected
incoming occupation. No restrictions on the field or other occupations. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Spectral
open QG.Canonical.StationFlags

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {H K : Hilbert} {α : Type}

/-- A closed spectral graph contains the bounded image of the whole carrier
once it contains that image on a total family. -/
theorem stationGraph_onTotal {A : Spectrum H} {f : α → K.E} (hf : Total f)
    (U V : Between K H) (h : ∀ i, Graph A.operator (U (f i)) (V (f i))) (v : K.E) :
    Graph A.operator (U v) (V v) := by
  let C := U.prod V
  let D := A.operator.graph.comap C.toLinearMap
  have hClosed : IsClosed (D : Set K.E) :=
    (multClosed A (by fun_prop : Measurable (fun e : ℝ => (e : ℂ)))).preimage C.continuous
  apply graphMem.mpr
  change v ∈ D
  apply hClosed.closure_subset_iff.mpr _ ((totalSpan _).mp hf v)
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact graphMem.mp (h i))

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}

private theorem stationMask_change_inside (j : ↥I) (a b : ι → ℕ) (m : ℕ) :
    maskReplace a (changeNumber b j.val m) I = changeNumber (maskReplace a b I) j.val m ∧
    maskReplace (changeNumber b j.val m) a I = maskReplace b a I := by
  constructor <;> funext i <;> by_cases hi : i = j.val
  · subst i
    simp [maskReplace, changeNumber]
  · simp [maskReplace, changeNumber, Function.update_of_ne hi]
  · subst i
    simp [maskReplace]
  · simp [maskReplace, changeNumber, Function.update_of_ne hi]

private theorem stationSharpPrefix_column_graph
    (hF : StationSharpColumns (T := T) (R := R) (I := I) (key := key) F)
    (j : AxisIndex ↥I) (A : Spectrum lab.H)
    (hA : ∀ a b z, Graph (w.Φ (axis T (j.1.val,j.2))).operator a z →
      Graph A.operator (lab.split.pair a b) (lab.split.pair z b))
    (cap : ℕ) (a b : ι → ℕ) (y : Key → Bool) (u : T.rem.E) (v : R.rem.E)
    (hb : b j.1.val ≤ cap) :
    Graph A.operator (F (lab.split.pair (T.V a u) (R.V (b,y) v)))
      ((Real.sqrt 2)⁻¹ • F (lab.split.pair (T.V a u)
        (stationBoundedQuadrature R cap (j.1.val,j.2) (R.V (b,y) v)))) := by
  obtain ⟨ρ,hρ⟩ := hF
  let a' := maskReplace a b I
  let b' := maskReplace b a I
  let y' := @Function.update Key (fun _ => Bool) (Classical.decEq _) y key (!y key)
  let p (m : ℕ) := R.V (changeNumber b j.1.val m,y) v
  let l := pairWith (QG.Scalar.Records.swapLegs lab.split) (T.V a u)
  let r := pairWith lab.split (R.V (b',y') (ρ y v))
  have hCount : a' j.1.val = b j.1.val := by simp [a', maskReplace]
  have hShift (m : ℕ) : F (l (p m)) = r (T.V (changeNumber a' j.1.val m) u) := by
    change F (lab.split.pair (T.V a u) (R.V (changeNumber b j.1.val m,y) v)) = _
    rw [hρ, (stationMask_change_inside j.1 a b m).1, (stationMask_change_inside j.1 a b m).2]
    rfl
  rw [stationBoundedQuadrature_apply, ite_eq_left hb, hρ]
  change Graph A.operator (r (T.V a' u))
    ((Real.sqrt 2)⁻¹ • F (l (if j.2 then
      Complex.I • (Real.sqrt ((b j.1.val : ℝ)+1) • p (b j.1.val+1) -
        Real.sqrt (b j.1.val : ℝ) • p (b j.1.val-1)) else
      Real.sqrt ((b j.1.val : ℝ)+1) • p (b j.1.val+1) +
        Real.sqrt (b j.1.val : ℝ) • p (b j.1.val-1))))
  have hPhys := T.numbers j.1.val a' u
  dsimp only at hPhys
  rcases j with ⟨j,_|_⟩
  · have h := hA _ (R.V (b',y') (ρ y v)) _ hPhys.1
    change Graph A.operator (r (T.V a' u)) (r _) at h
    convert h using 1
    simp only [Bool.false_eq_true, ite_false, map_add, map_smul, hShift, hCount,
      ← Complex.coe_smul, Complex.ofReal_inv]
  · have h := hA _ (R.V (b',y') (ρ y v)) _ hPhys.2
    change Graph A.operator (r (T.V a' u)) (r _) at h
    convert h using 1
    simp only [ite_true, map_smul, map_sub, hShift, hCount, ← Complex.coe_smul,
      Complex.ofReal_inv, smul_smul, div_eq_mul_inv, mul_comm Complex.I]

/-- The maximal lifted physical graph on the sharp image of any vector
supported in the selected incoming occupation band. -/
theorem stationSharpPrefix_axis_graph
    (hF : StationSharpColumns (T := T) (R := R) (I := I) (key := key) F)
    (j : AxisIndex ↥I) (A : Spectrum lab.H)
    (hA : ∀ a b z, Graph (w.Φ (axis T (j.1.val,j.2))).operator a z →
      Graph A.operator (lab.split.pair a b) (lab.split.pair z b))
    (cap : ℕ) (v : lab.H.E)
    (hv : lab.split.right.pull (stationColumnProjection R {b | b.1 j.1.val ≤ cap}) v = v) :
    Graph A.operator (F v)
      ((Real.sqrt 2)⁻¹ • F (lab.split.right.pull
        (stationBoundedQuadrature R cap (j.1.val,j.2)) v)) := by
  let P := lab.split.right.pull (stationColumnProjection R {b | b.1 j.1.val ≤ cap})
  let B := lab.split.right.pull (stationBoundedQuadrature R cap (j.1.val,j.2))
  have h := stationGraph_onTotal (A := A) (stationPairColumn_total lab.split T.toColumns R)
    ((unitaryOp F).comp P) (((Real.sqrt 2)⁻¹ : ℝ) • ((unitaryOp F).comp (B.comp P))) ?_ v
  · change Graph A.operator (F (P v)) ((Real.sqrt 2)⁻¹ • F (B (P v))) at h
    rw [show P v = v from hv] at h
    exact h
  · rintro ⟨⟨a,b,y⟩,u,z⟩
    let p := lab.split.pair (T.V a u) (R.V (b,y) z)
    change Graph A.operator (F (P p)) ((Real.sqrt 2)⁻¹ • F (B (P p)))
    have hp : P p = if b j.1.val ≤ cap then p else 0 := by
      change lab.split.right.pull (stationColumnProjection R {b | b.1 j.1.val ≤ cap})
        (lab.split.pair (T.V a u) (R.V (b,y) z)) = _
      rw [lab.split.second, stationColumnProjection_apply]
      change pairWith (QG.Scalar.Records.swapLegs lab.split) (T.V a u) _ = _
      simp only [Set.mem_ofPred_eq]
      split_ifs
      · rfl
      · exact map_zero (pairWith (QG.Scalar.Records.swapLegs lab.split) (T.V a u))
    rw [hp]
    split_ifs with hb
    · change Graph A.operator (F p) ((Real.sqrt 2)⁻¹ • F
        (lab.split.right.pull (stationBoundedQuadrature R cap (j.1.val,j.2)) p))
      rw [show p = lab.split.pair (T.V a u) (R.V (b,y) z) from rfl, lab.split.second]
      exact stationSharpPrefix_column_graph hF j A hA cap a b y u z hb
    · simp only [map_zero, smul_zero]
      exact graphMem.mpr (A.operator.graph.zero_mem)

end QG.Scalar.Measurements.Stations
