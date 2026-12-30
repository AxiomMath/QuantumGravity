import QG.Scalar.Measurements.NullFaces.Flux.FaceHalfDensity
import QG.Scalar.Fields.Peierls.WaitPhaseDensity

/-! Extend the real graph of signed-source pairs to the full half completion. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}

open QG.Boson QG.Scalar.Fields
open scoped InnerProductSpace

variable {B C : ℝ} {F G : Profile} {ι : Type} {r : ι → Profile} {y : ι → Amp}

theorem faceLimit_of_dist {E Z : Type*} [PseudoMetricSpace E] [MetricSpace Z] [CompleteSpace Z]
    {X : ℕ → E} {Y : ℕ → Z} {x : E} (ht : Tendsto X atTop (𝓝 x))
    (hC : 0 < C) (h : ∀ m n, dist (Y m) (Y n) ≤ C * dist (X m) (X n)) :
    ∃ y, Tendsto Y atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε/C) (by positivity)
  refine ⟨N,fun m hm n hn => (h m n).trans_lt ?_⟩
  exact (lt_div_iff₀' hC).mp (hN m hm n hn)

/-- The span retains the measured source pairs. No linear dependence of a
choice of Green representatives on the source enters the definition. -/
def faceHalfSourceSpan (hr : ∀ i, energyDomain positive B (r i)) (y : ι → Amp) :
    Submodule ℝ (FaceHalfSpace × RealFrameAmbient) :=
  Submodule.span ℝ (range fun i => (faceHalf (hr i).1,ampLp (y i)))

private theorem faceHalfSource_dist (hr : ∀ i, energyDomain positive B (r i))
    (hu : ∀ p ∈ faceHalfSourceSpan hr y, ‖p.2‖ ≤ C * ‖p.1‖) (i j : ι) :
    dist (ampLp (y i)) (ampLp (y j)) ≤ C * dist (faceHalf (hr i).1) (faceHalf (hr j).1) := by
  have hm (k : ι) : (faceHalf (hr k).1,ampLp (y k)) ∈ faceHalfSourceSpan hr y :=
    Submodule.subset_span (mem_range_self k)
  rw [dist_eq_norm,dist_eq_norm]
  exact hu _ ((faceHalfSourceSpan hr y).sub_mem (hm i) (hm j))

private theorem faceHalfSource_limit (hb : 0 < B) (hC : 0 < C)
    (hr : ∀ i, energyDomain positive B (r i)) (hy : ∀ i, Amplitude (y i))
    (hd : ∀ G, energyDomain positive B G → ∀ ε > (0:ℝ),
      ∃ i, energyForm positive B (r i-G) < ENNReal.ofReal ε)
    (hu : ∀ p ∈ faceHalfSourceSpan hr y, ‖p.2‖ ≤ C * ‖p.1‖)
    (hF : completed B F) :
    ∃ g, Amplitude g ∧ ∀ i : ℕ → ι,
      Tendsto (fun n => faceHalf (hr (i n)).1) atTop (𝓝 (faceHalf hF)) →
      Tendsto (fun n => ampLp (y (i n))) atTop (𝓝 (ampLp g)) := by
  obtain ⟨j,hj⟩ := faceHalf_approx hb hr hd hF
  obtain ⟨v,hv⟩ := faceLimit_of_dist (Y := fun n => ampLp (y (j n))) hj hC
    (fun m n => faceHalfSource_dist hr hu _ _)
  have hs : v ∈ screenSpace :=
    screen_closed.mem_of_tendsto hv (Eventually.of_forall fun n => ampLp_mem_screenSpace (hy (j n)))
  let a : screenSpace := ⟨v,hs⟩
  refine ⟨frameRep v,screen_valid a,?_⟩
  intro i hi
  rw [show ampLp (frameRep v) = v from screen_rep a]
  rw [tendsto_iff_dist_tendsto_zero]
  have h₁ := (hi.dist hj).const_mul C
  have h₂ := h₁.add (tendsto_iff_dist_tendsto_zero.mp hv)
  rw [dist_self,mul_zero,add_zero] at h₂
  apply squeeze_zero (fun _ => dist_nonneg) _ h₂
  exact fun n => (dist_triangle _ (ampLp (y (j n))) _).trans
    (add_le_add (faceHalfSource_dist hr hu _ _) le_rfl)

private theorem faceHalfSource_linear {f : Profile → Amp}
    (hr : ∀ i, energyDomain positive B (r i))
    (hu : ∀ p ∈ faceHalfSourceSpan hr y, ‖p.2‖ ≤ C * ‖p.1‖)
    (hf : ∀ F, completed B F → Amplitude (f F))
    (hl : ∀ F, ∀ hF : completed B F, (faceHalf hF,ampLp (f F)) ∈
      (faceHalfSourceSpan hr y).topologicalClosure)
    (hF : completed B F) (hG : completed B G) (a : ℝ) :
    f (a • F + G) =ᵐ[volume] a • f F + f G := by
  let T := faceHalfSourceSpan hr y
  have hb : (T.topologicalClosure : Set (FaceHalfSpace × RealFrameAmbient)) ⊆
      {p | ‖p.2‖ ≤ C * ‖p.1‖} :=
    closure_minimal (fun p hp => hu p hp)
      (isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm))
  have h := completed_mul_add hF hG a
  have hD := hb (T.topologicalClosure.sub_mem (hl _ h)
    (T.topologicalClosure.add_mem (T.topologicalClosure.smul_mem a (hl _ hF)) (hl _ hG)))
  change ‖ampLp (f (a • F + G)) - (a • ampLp (f F) + ampLp (f G))‖ ≤
    C * ‖faceHalf h - (a • faceHalf hF + faceHalf hG)‖ at hD
  rw [faceHalf_mul_add hF hG a,sub_self,norm_zero,mul_zero] at hD
  have he := sub_eq_zero.mp (norm_le_zero_iff.mp hD)
  have hrep := (frameRep_ampLp (hf _ h)).symm
  rw [he] at hrep
  refine hrep.trans ((frameRep_add _ _).trans (EventuallyEq.add ?_ (frameRep_ampLp (hf _ hG))))
  exact (frameRep_smul (a : ℂ) _).trans ((frameRep_ampLp (hf _ hF)).const_smul (a : ℂ))

/-- The source bounds extend to a single choice of Lebesgue representatives.
The lower bound is needed only on individual sources. -/
theorem faceHalfSource_extension (hb : 0 < B) (hC : 0 < C)
    (hr : ∀ i, energyDomain positive B (r i)) (hy : ∀ i, Amplitude (y i))
    (hd : ∀ G, energyDomain positive B G → ∀ ε > (0:ℝ),
      ∃ i, energyForm positive B (r i-G) < ENNReal.ofReal ε)
    (hu : ∀ p ∈ faceHalfSourceSpan hr y, ‖p.2‖ ≤ C * ‖p.1‖)
    (hl : ∀ i, halfNorm (r i) / C ≤ normAmp (y i)) :
    ∃ f : Profile → Amp, (∀ F, ¬completed B F → f F = 0) ∧
      (∀ i, f (r i) =ᵐ[volume] y i) ∧
      (∀ F G, completed B F → completed B G → ∀ a : ℝ,
        f (a • F + G) =ᵐ[volume] a • f F + f G) ∧
      (∀ F, completed B F → Amplitude (f F) ∧
        halfNorm F / C ≤ normAmp (f F) ∧ normAmp (f F) ≤ C * halfNorm F) ∧
      ∀ F, ∀ hF : completed B F, ∀ i : ℕ → ι,
        Tendsto (fun n => faceHalf (hr (i n)).1) atTop (𝓝 (faceHalf hF)) →
        Tendsto (fun n => ampLp (y (i n))) atTop (𝓝 (ampLp (f F))) := by
  have hx := fun F (hF : completed B F) => faceHalfSource_limit hb hC hr hy hd hu hF
  let f (F : Profile) := if hF : completed B F then (hx F hF).choose else 0
  have hf (F : Profile) (hF : completed B F) : Amplitude (f F) := by
    rw [show f F = (hx F hF).choose from dite_eq_left hF]
    exact (hx F hF).choose_spec.1
  have ht (F : Profile) (hF : completed B F) (i : ℕ → ι)
      (hi : Tendsto (fun n => faceHalf (hr (i n)).1) atTop (𝓝 (faceHalf hF))) :
      Tendsto (fun n => ampLp (y (i n))) atTop (𝓝 (ampLp (f F))) := by
    rw [show f F = (hx F hF).choose from dite_eq_left hF]
    exact (hx F hF).choose_spec.2 i hi
  have hm (i : ι) : (faceHalf (hr i).1,ampLp (y i)) ∈ faceHalfSourceSpan hr y :=
    Submodule.subset_span (mem_range_self i)
  have hg (F : Profile) (hF : completed B F) : (faceHalf hF,ampLp (f F)) ∈
      (faceHalfSourceSpan hr y).topologicalClosure := by
    obtain ⟨i,hi⟩ := faceHalf_approx hb hr hd hF
    exact isClosed_closure.mem_of_tendsto (hi.prodMk_nhds (ht F hF i hi))
      (Eventually.of_forall fun n => subset_closure (hm (i n)))
  refine ⟨f,fun _ h => dite_eq_right h,?_,fun _ _ => faceHalfSource_linear hr hu hf hg,?_,ht⟩
  · intro i
    have he : ampLp (f (r i)) = ampLp (y i) := tendsto_nhds_unique
      (ht _ (hr i).1 (fun _ => i) tendsto_const_nhds) tendsto_const_nhds
    have h := (frameRep_ampLp (hf _ (hr i).1)).symm
    rw [he] at h
    exact h.trans (frameRep_ampLp (hy i))
  · intro F hF
    obtain ⟨i,hi⟩ := faceHalf_approx hb hr hd hF
    have ha := ht F hF i hi
    refine ⟨hf _ hF,?_⟩
    rw [← ampLp_norm (hf _ hF),← faceHalf_norm hF]
    refine ⟨le_of_tendsto_of_tendsto' (hi.norm.div_const C) ha.norm ?_,
      le_of_tendsto_of_tendsto' ha.norm (hi.norm.const_mul C) fun n => hu _ (hm (i n))⟩
    intro n
    rw [faceHalf_norm,ampLp_norm (hy _)]
    exact hl _

end QG.Scalar.Measurements.Stations
