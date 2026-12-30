import QG.Scalar.Fields.Occupation.FockBlocks
import QG.Scalar.Fields.Occupation.TripleSeries
import QG.Scalar.Fields.Occupation.TripleSum
import QG.Scalar.Fields.Operators.SpectralUnion

/-! The positive triple selector on the full Fock space. The finite blocks
agree on all bounded particle sectors and commute with the joint data. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical
namespace QG.Scalar.Fields
open ScalarModel BH Boson Recognition

variable {H : Hilbert} (c : Constants) (s : Schedule) (w : ℝ → ℝ)
  (hw : Monotone w ∧ (∀ t, 1 ≤ w t) ∧ Tendsto w atTop atTop ∧ subpower atTop id w 0)

theorem weighted_coord (n : ℕ) (v : Sector n) (hv : SymmetricSector v) (l : Spins n) :
    ⇑(guardWeightedTriplesOp n c s w hw l ((hv.1 l).toLp (fun k => v k l))) =ᵐ[volume]
      fun k => weightedTriples c s w v k l := by
  filter_upwards [guardWeightedTriplesOp_hasSum_ae n c s w hw l v (hv.1 l)] with k hk
  exact hk.unique (weightedTriples_hasSum c s w v k l)

def weightedAction : ShellAction where
  act _ := weightedTriples c s w
  coord n := guardWeightedTriplesOp n c s w hw
  positive n := guardWeightedTriplesOp_positive n c s w hw
  valid n v hv := ⟨fun l => (Lp.memLp _).ae_eq (weighted_coord c s w hw n v hv l),
    weightedTriples_symmetry c s w hv⟩
  exact_coord := weighted_coord c s w hw

/-- The conserved data in a shell include the rounded energy of every spectator. -/
def jointMultiplier (S : Sectors H) (D : Op H) : Prop :=
  ∀ n, ∃ f : GuardData → ℝ → (Fin n → ℝ) → Spins n → ℂ, ∀ v,
    S.wave n (D v) =ᵐ[volume] fun k l =>
      f ((guardObservable c s).value n k) (ShellObservable.number.value n k)
        (fun i => Guard.leg c (k i)) l * S.wave n v k l

variable {c s} {S : Sectors H} {D E : Op H}

theorem jointMultiplier.commute (hD : jointMultiplier c s S D) (hE : jointMultiplier c s S E) :
    Commute D E := by
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  obtain ⟨f,hf⟩ := hD n
  obtain ⟨g,hg⟩ := hE n
  filter_upwards [hf (E v), hg (D v), hf v, hg v] with k h₁ h₂ h₃ h₄
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h₁, h₂, h₃, h₄]
  funext l
  exact mul_left_comm _ _ _

theorem jointMultiplier.blocks (hD : jointMultiplier c s S D) (N : ℕ) :
    Commute D ((weightedAction c s w hw).finite S N) := by
  let A := weightedAction c s w hw
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  obtain ⟨f,hf⟩ := hD n
  have hcongr := weightedTriples_congr_ae c s w (hf v)
  filter_upwards [hf (A.finite S N v), A.finite_wave S N n v,
    A.finite_wave S N n (D v), hcongr] with k h₁ h₂ h₃ h₄
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h₁, h₂, h₃]
  by_cases hn : n ≤ N
  · rw [ite_eq_left hn, ite_eq_left hn]
    funext l
    exact ((congrFun h₄ l).trans (weightedTriples_joint_mul c s w f (S.wave n v) k l)).symm
  funext l
  simp [hn]

theorem ShellAction.finite_on_cut (A : ShellAction) {N : ℕ} {v : H.E}
    (hv : particleCut S N v = v) (n : ℕ) :
    S.wave n (A.finite S N v) =ᵐ[volume] A.act n (S.wave n v) := by
  refine (A.finite_wave S N n v).trans ?_
  by_cases hn : n ≤ N
  · rw [ite_eq_left hn]
  have hz := particleCut_wave S N n v
  rw [hv, ite_eq_right hn] at hz
  rw [ite_eq_right hn]
  exact ((A.agree n (S.valid _ _) (empty_sector n) hz).trans (A.zero n)).symm

def selectorCommutes (c : Constants) (s : Schedule) (S : Sectors H) (M : Spectrum H) : Prop :=
  ∀ D, jointMultiplier c s S D → ∀ {f : ℝ → ℂ}, IsBoundedBorel f → Commute D (M.bounded f)

variable {x : Realized c}

include hw in
/-- A single spectral measure works at all particle cutoffs, with the
ordered-injection Haar series as its actual operator on those ranges. -/
theorem selector_exists (s : Schedule) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ M : Spectrum x.H, Guard.selector x s w M ∧ selectorCommutes c s S M := by
  let A := weightedAction c s w hw
  obtain ⟨M, hM, hgraph, hcomm⟩ := spectralUnion (particleCut S) (A.finite S)
    (particleCut_star S) (particleCut_mono S) (particleCut_strong S)
    (A.finite_positive S) (A.finite_consistent S)
  refine ⟨M, ⟨hM, frameMeasure, frameMeasure_frames, ?_⟩,
    fun D hD => hcomm D (hD.blocks w hw)⟩
  intro N v hv
  rw [hF] at hv
  refine ⟨A.finite S N v, hgraph N v hv, fun n => ?_⟩
  rw [hF]
  filter_upwards [A.finite_on_cut (S := S) (N := N) (v := v) hv n] with k hk l
  change HasSum _ (S.wave n (A.finite S N v) k l)
  rw [hk]
  exact weightedTriples_hasSum c s w (S.wave n v) k l

end QG.Scalar.Fields
