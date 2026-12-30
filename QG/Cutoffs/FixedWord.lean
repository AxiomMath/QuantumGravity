import QG.Cutoffs.FixedBound
import QG.Cutoffs.BoxLabels

/-! Uniform bounds for all suffixes of a mixed word at fixed degree,
on varying finite models. Neither the phase nor the bottom projection
has to be continuous in the shape parameter. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {H : Hilbert} {g s n d : ℕ} {hbar : ℝ} {hh : 0 < hbar}
    {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω] {b : Series} {w : Wall}

private theorem groundPower (D : Dynamics H hbar) (k : ℕ) :
    Graph (D.energy.power k) D.S.vacuum D.S.vacuum := by
  induction k with
  | zero => exact (energy_zero _ _ _).mpr rfl
  | succ k ih =>
    exact (energy_succ D.positive k _ _).mpr ⟨_,D.zero,by rwa [add_zero]⟩

namespace FiniteFamily

variable {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {q : Ω → SymbolPoly (g+s)}
    {A : Ω → ScalarModel.Oscillator H hbar g s} (F : FiniteFamily hh U b d w q A)
    {K : Set (Sample n)} {X : Ω → Values H}
    (h : ∀ θ, Runs (A θ).dyn (X θ)) (hn : 0 < g+s) (hK : IsCompact K)

omit [CompactSpace Ω] in
include F hK in
private theorem fieldStep {f : Sample n → Label} {Y V : Ω → Sample n → H.E}
    (hf : Continuous f)
    (hg : ∀ θ z, Graph ((A θ).dyn.field (f z)).operator (Y θ z) (V θ z))
    (hy : InGraphs (fun _ => numberOp hh U) Y K) :
    InGraphs (fun _ => numberOp hh U) V K := by
  intro k
  obtain ⟨M,hM,hm⟩ := hy (k+1)
  obtain ⟨R,hR,hr⟩ := projectLabels (g := g) (s := s) hf hK
  obtain ⟨θ₀⟩ := ‹Nonempty Ω›
  obtain ⟨C,hC,hb⟩ := uniformField hh U (F.model θ₀).choose k
  refine ⟨C*(R+R)*M,by positivity,fun θ z hz => ?_⟩
  obtain ⟨B,r,hf⟩ := F.model θ
  obtain ⟨y,hy,hy'⟩ := hm θ z hz
  obtain ⟨u,v,hu,hv,hv'⟩ := hb B (f z) _ _ hy
  have he := hg θ z
  rw [hf.field] at he
  rw [Spectral.graphUnique hu he] at hv
  have hp := hr B z hz
  exact ⟨v,hv,hv'.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (add_le_add hp.1 hp.2) hC.le) hy' (norm_nonneg _) (by positivity))⟩

include F h hn hK in
theorem word (u : Mixed n) :
    InGraphs (fun _ => numberOp hh U) (fun θ => X θ n u) K := by
  induction u with
  | nil =>
    refine (F.transfer hn).mpr fun k => ⟨1,zero_le_one,fun θ z _ => ?_⟩
    rw [(h θ).start]
    exact ⟨_,groundPower _ k,(vacuumNorm _).le⟩
  | cons m u ih =>
    have he := (F.transfer hn).mp ih
    cases m with
    | energy =>
      refine (F.transfer hn).mpr fun k => ?_
      obtain ⟨M,hM,hm⟩ := he (k+1)
      refine ⟨M+M,add_nonneg hM hM,fun θ z hz => ?_⟩
      obtain ⟨y,hy,hy'⟩ := hm θ z hz
      obtain ⟨v,hv,hv'⟩ := (energy_succ (A θ).dyn.positive k _ _).mp hy
      obtain ⟨x,hx,hx'⟩ := energy_mono (A θ).dyn.positive (Nat.le_succ k) hy
      have hg := graph_sub hv' hx
      rw [add_sub_cancel_left,Spectral.graphUnique hv ((h θ).step _ .energy u z)] at hg
      exact ⟨_,hg,(norm_sub_le _ _).trans (add_le_add hy' (hx'.trans hy'))⟩
    | heat i =>
      refine (F.transfer hn).mpr fun k => ?_
      obtain ⟨M,hM,hm⟩ := he k
      refine ⟨M,hM,fun θ z hz => ?_⟩
      obtain ⟨y,hy,hy'⟩ := hm θ z hz
      rw [(h θ).heat]
      obtain ⟨ht,ht'⟩ := flightPower (D := (A θ).dyn) hy (z.1 i).2.2 (z.2 i)
      exact ⟨_,ht,ht'.trans hy'⟩
    | disp i =>
      intro k
      obtain ⟨M,hM,hm⟩ := ih k
      have hf : Continuous fun z : Sample n => labelAt z i := by unfold labelAt; fun_prop
      obtain ⟨R,hR,hr⟩ := projectLabels (g := g) (s := s) hf hK
      obtain ⟨θ₀⟩ := ‹Nonempty Ω›
      obtain ⟨C,hC,hb⟩ := uniformDisp hh U (F.model θ₀).choose k R hR
      refine ⟨C*M,by positivity,fun θ z hz => ?_⟩
      obtain ⟨B,r,hf⟩ := F.model θ
      obtain ⟨y,hy,hy'⟩ := hm θ z hz
      have hp := hr B z hz
      obtain ⟨v,hv,hv'⟩ := hb B (labelAt z i) hp.1 hp.2 _ _ hy
      dsimp only
      rw [(h θ).disp,hf.displacement]
      exact ⟨_,hv,hv'.trans (mul_le_mul_of_nonneg_left hy' hC.le)⟩
    | gen i =>
      exact F.fieldStep hK (f := fun z => labelAt z i) (by unfold labelAt; fun_prop)
        (fun θ z => (h θ).step _ (.gen i) u z) ih
    | dir i =>
      exact F.fieldStep hK (f := fun z => (z.1 i).2.1) (by fun_prop)
        (fun θ z => (h θ).step _ (.dir i) u z) ih

end FiniteFamily
end QG.Cutoffs
