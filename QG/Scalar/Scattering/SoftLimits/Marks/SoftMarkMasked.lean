import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkEnvelope

/-! Two cubic vertices between enlarged hard supports. The mask on
the incident side acts on the hard momenta after the raising. Thus the
two copies of a sum contraction have exactly the same total. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Fields
open private trialWaveSupport_compact trialWaveSupport_at
  from QG.Scalar.Scattering.Collision.Generators.FullHardStationary
open private softMark_square_bound from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkEnvelope

variable {P Q : Set (Shell 2)} {a : ℕ → ℝ}

/-- Cartesian observation region including both orders. -/
def softMarkPairCut (c : Constants) (P : Set (Shell 2)) : Set (Shell 2) :=
  {q | c.hbar • q ∈ permutedShellSet P}

theorem softMarkPairCut_compact (c : Constants) (hP : IsCompact P) :
    IsCompact (softMarkPairCut c P) := by
  have h := trialWaveSupport_compact (c := c) hP 2
  rw [trialWaveSupport_at] at h
  exact h

/-- Both contractions pull null sets of the hard argument back to null
sets in either copy of the doubled integration variable. -/
theorem softMark_input_pull (cross : Bool) (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    Measure.QuasiMeasurePreserving
      (fun k : Shell 4 => softMarkInput cross ![k 0,k 1] (k i)) volume volume := by
  let T : Shell 4 →ₗ[ℝ] Shell 2 :=
    { toFun := fun k => softMarkInput cross ![k 0,k 1] (k i)
      map_add' := by
        intro k l
        cases cross <;> funext j <;> fin_cases j <;> simp [softMarkInput] <;> abel
      map_smul' := by
        intro r k
        cases cross <;> funext j <;> fin_cases j <;> simp [softMarkInput,smul_add,smul_sub] }
  have hT : Function.Surjective T := by
    intro q
    obtain ⟨p,q',he⟩ : ∃ p q', softMarkInput cross q' p = q := by
      cases cross
      · refine ⟨q 0,![q 0+q 1,0],?_⟩
        funext b
        fin_cases b
        · rfl
        · change q 0 + q 1 + 0 - q 0 = q 1
          abel
      · refine ⟨0,![q 1,q 0],?_⟩
        funext b
        fin_cases b <;> simp [softMarkInput]
    refine ⟨![q' 0,q' 1,p,p],?_⟩
    have hpair : ![q' 0,q' 1] = q' := by funext b; fin_cases b <;> rfl
    rw [← hpair] at he
    rcases hi with rfl | rfl <;> exact he
  change Measure.QuasiMeasurePreserving T volume volume
  refine ⟨T.continuous_of_finiteDimensional.measurable,?_⟩
  obtain ⟨d,_,hd⟩ := T.exists_map_addHaar_eq_smul_addHaar volume volume hT
  rw [hd]
  exact Measure.AbsolutelyContinuous.rfl.smul_left d

def softMarkMasked (cross : Bool) (X Y : SoftMarkArrow) (c : Constants) (D : RareGapCut)
    (P Q : Set (Shell 2)) (j : ℕ) (b : ℝ) (q : Shell 2) (p : Space3) : ℂ :=
  (softMarkPairCut c Q).indicator (fun _ => (1 : ℂ)) q *
    ((softMarkPairCut c P).indicator (fun _ => (1 : ℂ)) (softMarkInput cross q p) *
      softMarkProduct cross X Y c D j b q p)

/-- A single integrable bound for the two copies, before inserting
the moving input. In particular it is independent of the soft label. -/
theorem softMark_masked (cross : Bool) (X Y : SoftMarkArrow) (c : Constants) (D : RareGapCut)
    (hard : Hard P Q) (ha : Tendsto a atTop (𝓝[>] 0)) :
    let f := fun j => softMarkMasked cross X Y c D P Q j (a j)
    FastTreeMoving (fun j => softMarkSquare (f j)) ∧
      ∃ M, Integrable M ∧ ∀ j, ∀ᵐ k ∂volume, ‖softMarkSquare (f j) k‖ ≤ M k := by
  intro f
  have hP := softMarkPairCut_compact c hard.1
  have hQ := softMarkPairCut_compact c hard.2.1
  have hslot (i : Fin 4) (hi : i = 2 ∨ i = 3) :
      FastTreeMoving (fun j k => f j ![k 0,k 1] (k i)) := by
    have hχ (A : Set (Shell 2)) (hA : IsCompact A) {T : Shell 4 → Shell 2} (hT : Measurable T) :
        FastTreeMoving (fun _ k => A.indicator (fun _ => (1 : ℂ)) (T k)) :=
      ⟨fun _ => ((measurable_const.indicator hA.measurableSet).comp hT).aemeasurable,
        fun _ _ => ⟨id,strictMono_id,_,ae_of_all _ fun _ => tendsto_const_nhds⟩⟩
    exact (hχ _ hQ (measurable_fst.comp (softMark_slot_pull i hi).measurable)).mul
      ((hχ _ hP (softMark_input_pull cross i hi).measurable).mul
        (softMark_moving cross X Y c D ha i hi))
  refine ⟨(hslot 2 (.inl rfl)).mul (hslot 3 (.inr rfl)).star,?_⟩
  obtain ⟨B,_,R,_,hbound⟩ := softMark_bound c D hard
  refine softMark_square_bound hQ (B := B) (R := R) f ?_
  intro j q p hne hn
  have hq : q ∈ softMarkPairCut c Q := by
    by_contra hq
    exact hn (by simp [f,softMarkMasked,hq])
  have hp : softMarkInput cross q p ∈ softMarkPairCut c P := by
    by_contra hp
    exact hn (by simp [f,softMarkMasked,hp])
  simp only [f,softMarkMasked,indicator_of_mem hq,indicator_of_mem hp,one_mul]
  exact ⟨hq,hbound cross X Y j (a j) q p hne hp hq⟩

end QG.Scalar.Scattering
