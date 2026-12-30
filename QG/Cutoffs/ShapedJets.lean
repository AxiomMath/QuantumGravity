import QG.Cutoffs.PaddedRaw
import QG.Oscillator.SolvedFamily

/-! The canonical Taylor symbols are continuous families on every
shape box. Differentiate the whole solved germ through arity d,
at every order ≤ d and without collecting repeated words. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Construction Oscillator QG.Geometry QG.Approximation

variable {c : Constants} {n : ℕ} {Ω : Type} [TopologicalSpace Ω]

theorem liftedContinuous {g s : ℕ} (B : Ω → Resolution g s)
    (hc : ∀ i, Continuous (fun θ => (B θ).frame i)) (x : Phase (g+s)) :
    Continuous (fun θ => liftLinear (B θ) x) := by
  change Continuous fun θ => liftLabel (B θ) x
  exact (continuous_finsetSum _ fun i _ => (hc i).const_smul (x.1 i)).prodMk
    (continuous_finsetSum _ fun i _ => (hc i).const_smul (x.2 i))

set_option maxHeartbeats 500000 in
theorem solvedMixed {g s : ℕ} (C : Chart c) (b : Series) (d : ℕ)
    (B : Ω → Resolution g s) (hc : ∀ i, Continuous (fun θ => (B θ).frame i)) :
    ∀ k v, Continuous fun θ => iteratedFDeriv ℝ k
      (fun x => b.germ C d (liftLabel (B θ) x)) 0 v := by
  obtain ⟨_,hg⟩ := (series_germ_eventually C b d).exists
  intro k v
  obtain ⟨M,hM⟩ := hg.mixed k
  have he (θ) : iteratedFDeriv ℝ k (fun x => b.germ C d (liftLabel (B θ) x)) 0 v =
      M (fun i => liftLinear (B θ) (v i)) := hM (liftLinear (B θ)) v
  rw [funext he]
  exact M.cont.comp (continuous_pi fun i => liftedContinuous B hc (v i))

theorem taylorNorm {f : Ω → Phase n → ℝ}
    (h : ∀ k x, Continuous (fun θ => iteratedFDeriv ℝ k (f θ) 0 x)) (d : ℕ) :
    Continuous fun θ => coeffNorm (taylorList (f θ) d) := by
  induction d with
  | zero => exact continuous_const
  | succ d ih =>
    simp only [taylorList,coeffNorm,List.map_append,List.sum_append]
    refine ih.add ?_
    simp only [homogeneous,List.map_map,Finset.sum_map_toList,Function.comp_apply]
    exact continuous_finsetSum _ fun a _ =>
      ((h d (fun i => phaseBasis (a i))).div_const _).abs

theorem solvedNorm {g s : ℕ} (C : Chart c) (b : Series) (d : ℕ)
    (B : Ω → Resolution g s) (hc : ∀ i, Continuous (fun θ => (B θ).frame i)) :
    Continuous (fun θ => coeffNorm (jetList C b (B θ) d)) :=
  taylorNorm (solvedMixed C b d B hc) _

theorem continuousFrame (F : WeightedAxes) (A : Counts) (j : ℕ) (i : Fin (A.g+A.s)) :
    Continuous fun θ : Shape j × Shape j => (F.basis (boxSite A.hg A.hs θ)).frame i := by
  let S := F.direction.action
  change Continuous fun θ : Shape j × Shape j =>
    (S.basis F.modes F.split A.g A.s (boxParameters θ)).frame i
  simp_rw [ShapeAction.frame_eq]
  exact ((S.continuous_tensor j _).comp continuous_fst).prodMk
    ((S.continuous_scalar j _).comp continuous_snd)

def ContinuousJets (p : Plan c) : Prop :=
  ∀ A j d, SymbolFamily (jetSymbols p A j d)

theorem continuousJets (F : WeightedAxes) (C : Chart c) (b : Series)
    (hp : ∀ a, PlaneBounds C (liftLinear (F.basis a))) : ContinuousJets (F.plan C b hp) :=
  fun A j d => jet_family C b d (B := fun θ => F.basis (boxSite A.hg A.hs θ))
    (continuousFrame F A j)

end QG.Cutoffs
