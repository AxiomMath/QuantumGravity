import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBefore
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkColumnOne

/-! Choose the incoming representative before expanding the raising.
The finite linear combination has a single set of coefficients for
the whole sequence of incident packets. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition
open private BranchSpan BranchSpan.atom FastTreeWalk.branchSpan from QG.Scalar.Scattering.Trees.Expansion.FastTreeSpinSum

variable {c : Constants} {D : RareGapCut} {r : ℕ → ℝ} {U : ℕ → Sector 2}
    {x : Realized c} {S : Sectors x.H}

def softMarkOneSpan (c : Constants) (D : RareGapCut) (r : ℕ → ℝ) (U : ℕ → Sector 2) :
    Submodule ℂ (ℕ → Shell 3 → ℂ) :=
  Submodule.span ℂ {w | SoftMarkWord c D r U 1 w}

private theorem strip_span {i : Spins 3} {v : ℕ → Shell 3 → ℂ}
    (h : BranchSpan (fun _ => True) c D r r U 1 false i v) :
    ∃ w ∈ softMarkOneSpan c D r U, ∀ j, softMarkStrip r v j =ᵐ[volume] w j := by
  induction h with
  | atom h _ => exact ⟨_,Submodule.subset_span (softMark_word h),fun _ => .rfl⟩
  | zero =>
    refine ⟨0,Submodule.zero_mem _,fun j => .of_forall fun k => ?_⟩
    simp only [softMarkStrip,mul_zero,Pi.zero_apply]
  | add _ _ hv hw =>
    obtain ⟨v,hv,he⟩ := hv
    obtain ⟨w,hw,hf⟩ := hw
    refine ⟨v+w,Submodule.add_mem _ hv hw,fun j => ?_⟩
    filter_upwards [he j,hf j] with k hk hl
    rw [Pi.add_apply,Pi.add_apply,← hk,← hl,softMarkStrip,mul_add]
    rfl
  | smul z _ hv =>
    obtain ⟨v,hv,he⟩ := hv
    refine ⟨z • v,Submodule.smul_mem _ z hv,fun j => ?_⟩
    filter_upwards [he j] with k hk
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,← hk,softMarkStrip,softMarkStrip,mul_left_comm]
  | congr _ he hv =>
    obtain ⟨v,hv,hv'⟩ := hv
    refine ⟨v,hv,fun j => ?_⟩
    filter_upwards [he j,hv' j] with k hk hl
    rw [← hl,softMarkStrip,softMarkStrip,hk]

/-- An actual representative of the wave at the one-spectator raising. -/
theorem softMark_single_input (hF : x.F = S.fock c.hbar) (hu : ∀ j, FastTreeL2 (U j))
    (X : ℕ → x.H.E)
    (hX : FastTreeWalk c D (fun j (_ : Unit) => labTimedSector (r j) (U j)) 1
      (fun j _ => S.wave 3 (x.F.free (r j) (X j)))) :
    ∃ V : ℕ → Sector 3, (∀ j, x.F.wave 3 (X j) =ᵐ[volume] V j) ∧
      ∀ i, (fun j k => V j k i) ∈ softMarkOneSpan c D r U := by
  have hstart (i : Spins 2) :
      BranchSpan (fun _ => True) c D r r U 0 false i
        (fun j k => labTimedSector (r j) (U j) k i) :=
    BranchSpan.atom (.start i trivial) (fun j => fastTreeClock_l2 (r j) (hu j) i)
  have hspan := FastTreeWalk.branchSpan hX (fun _ i => hstart i) ()
  choose v hv he using fun i => strip_span (hspan i)
  refine ⟨fun j k i => v i j k,fun j => ?_,hv⟩
  rw [show x.F.wave = S.wave by rw [hF]; rfl]
  filter_upwards [fastTreeClock_wave hF (r j) 3 (X j),ae_all_iff.mpr (fun i => he i j)]
    with k hk hi
  funext i
  have h := hi i
  rw [softMarkStrip,hk] at h
  exact (congrFun (congrFun (softMarkStrip_start r (fun j => S.wave 3 (X j)) i) j) k).symm.trans h

/-- One incoming step from two to three legs is necessarily a split. -/
theorem softMark_single_split {w : ℕ → Shell 3 → ℂ} (h : SoftMarkWord c D r U 1 w) :
    ∃ (X : SoftMarkArrow) (π : Equiv.Perm (Fin 3)) (i : Spins 2) (σ : Equiv.Perm (Fin 2)),
      w = softMarkPerm π (softMarkSplit c D X r (softMarkStart U i σ)) := by
  cases h with
  | split h X π =>
    cases h with
    | start i σ => exact ⟨X,π,i,σ,rfl⟩
  | join h => cases h

/-- The transposed outgoing step from four to three legs is a join. -/
theorem softMark_single_join {V : ℕ → Sector 4} {w : ℕ → Shell 3 → ℂ}
    (h : SoftMarkWord c D r V 1 w) :
    ∃ (Y : SoftMarkArrow) (ρ : Equiv.Perm (Fin 3)) (l : Spins 4) (η : Equiv.Perm (Fin 4)),
      w = softMarkPerm ρ (softMarkJoin c D Y r (softMarkPerm η (fun j y => V j y l))) := by
  cases h with
  | split h => cases h
  | join h Y ρ =>
    cases h with
    | start l η => exact ⟨Y,ρ,l,η,rfl⟩

end QG.Scalar.Scattering
