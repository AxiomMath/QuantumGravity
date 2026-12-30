import QG.Canonical.RadialGroup
import QG.Scalar.Scattering.Gram
import QG.Spectral.Calculus

/-! Same-order energy graph bounds for composition of radial end limits. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Canonical.RadialGroup
open ScalarModel Recognition

variable {c : Constants} {x : Realized c}

def freeTranslate (x : Realized c) (U : Unitary x.H x.H) (t : ℝ) : Op x.H :=
  x.F.free (-t) ∘L unitaryOp U ∘L x.F.free t

@[simp] theorem freeTranslate_apply (x : Realized c) (U : Unitary x.H x.H) (t : ℝ) (v : x.H.E) :
    freeTranslate x U t v = x.F.free (-t) (U (x.F.free t v)) := rfl

private theorem free_cancel (x : Realized c) (t : ℝ) (v : x.H.E) :
    x.F.free t (x.F.free (-t) v) = v := by
  change x.F.energy.bounded (forward c.hbar t) (x.F.energy.bounded (forward c.hbar (-t)) v) = v
  rw [forwardWave, forwardWave, boundedMul x.F.energy (waveBB _) (waveBB _), ← waveAdd]
  have hz : -t / c.hbar + - -t / c.hbar = 0 := by ring
  rw [hz, waveZero, boundedOne]

theorem freeTranslate_trans (U V : Unitary x.H x.H) (t : ℝ) (v : x.H.E) :
    freeTranslate x (U.trans V) t v = freeTranslate x V t (freeTranslate x U t v) := by
  simp only [freeTranslate_apply, free_cancel]
  rfl

theorem freeTranslate_norm (U : Unitary x.H x.H) (t : ℝ) (v : x.H.E) :
    ‖freeTranslate x U t v‖ = ‖v‖ := by
  rw [freeTranslate_apply, QG.Scalar.Scattering.free_norm, U.norm_map,
    QG.Scalar.Scattering.free_norm]

/-- The translating family is eventually bounded on each fixed positive power graph. -/
def UniformTranslateGraphBound (x : Realized c) (U : Unitary x.H x.H) (out : Bool) : Prop :=
  ∀ p > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ t in times out,
    ∀ v w, Graph (x.F.energy.power p) v w →
      x.F.energy.graphBound p (freeTranslate x U t v) (C * ‖w‖)

private theorem energy_power_free (x : Realized c) (p t : ℝ) {v w : x.H.E}
    (h : Graph (x.F.energy.power p) v w) :
    Graph (x.F.energy.power p) (x.F.free t v) (x.F.free t w) := by
  let f (e : ℝ) : ℂ := ((1 + e) ^ p : ℝ)
  have hf : Measurable f := by unfold f; fun_prop
  change Graph (x.F.energy.mult f) v w at h
  change Graph (x.F.energy.mult f) (x.F.free t v) (x.F.free t w)
  have ht := ((x.F.free t).continuous.tendsto w).comp ((graphCuts x.F.energy hf v w).mp h)
  apply (graphCuts x.F.energy hf _ _).mpr
  apply ht.congr
  intro n
  change x.F.energy.bounded (forward c.hbar t) (x.F.energy.bounded (cut f n) v) =
    x.F.energy.bounded (cut f n) (x.F.energy.bounded (forward c.hbar t) v)
  rw [boundedMul x.F.energy (forwardBB c.hbar t) (cutBB hf n),
    boundedMul x.F.energy (cutBB hf n) (forwardBB c.hbar t), mul_comm]

/-- Same-order graph bounds for the stationary unitary hold under free translation
with the identical constants and in each time direction. -/
theorem uniformTranslateGraphBound_of_graphBound (U : Unitary x.H x.H)
    (h : ∀ p > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ v w,
      Graph (x.F.energy.power p) v w → x.F.energy.graphBound p (U v) (C * ‖w‖))
    (out : Bool) : UniformTranslateGraphBound x U out := by
  intro p hp
  obtain ⟨C, hC, hU⟩ := h p hp
  refine ⟨C, hC, Eventually.of_forall fun t v w hw => ?_⟩
  obtain ⟨y, hy, hn⟩ := hU _ _ (energy_power_free x p t hw)
  refine ⟨x.F.free (-t) y, energy_power_free x p (-t) hy, ?_⟩
  rw [QG.Scalar.Scattering.free_norm] at hn
  simpa only [QG.Scalar.Scattering.free_norm] using hn

/-- The stationary limit preserves each fixed positive power domain. -/
def PreservesPowerDomains (x : Realized c) (T : Op x.H) : Prop :=
  ∀ p > (0 : ℝ), ∀ v : (x.F.energy.power p).domain, T v ∈ (x.F.energy.power p).domain

private theorem graph_add {A : PartialOp x.H} {v w a b : x.H.E}
    (h : Graph A v w) (h' : Graph A a b) : Graph A (v + a) (w + b) := by
  obtain ⟨hv, rfl⟩ := h
  obtain ⟨ha, rfl⟩ := h'
  exact ⟨A.domain.add_mem hv ha, A.map_add ⟨v, hv⟩ ⟨a, ha⟩⟩

private theorem graph_sub {A : PartialOp x.H} {v w a b : x.H.E}
    (h : Graph A v w) (h' : Graph A a b) : Graph A (v - a) (w - b) := by
  obtain ⟨hv, rfl⟩ := h
  obtain ⟨ha, rfl⟩ := h'
  exact ⟨A.domain.sub_mem hv ha, A.map_sub ⟨v, hv⟩ ⟨a, ha⟩⟩

private theorem times_neBot (out : Bool) : (times out).NeBot := by
  cases out
  · exact inferInstanceAs (atBot : Filter ℝ).NeBot
  · exact inferInstanceAs (atTop : Filter ℝ).NeBot

theorem translates_preservesPowerDomains {U : Unitary x.H x.H} {out : Bool} {T : Op x.H}
    (h : translates x U out T) (hU : UniformTranslateGraphBound x U out) :
    PreservesPowerDomains x T := by
  intro p hp v
  let _ := times_neBot out
  obtain ⟨C, _, hC⟩ := hU p hp
  obtain ⟨t, ht, he⟩ := (hC.and (h.2 p hp v 1 one_pos)).exists
  obtain ⟨z, hz, _⟩ := ht v (x.F.energy.power p v) ⟨v.property, rfl⟩
  obtain ⟨w, hw, _⟩ := he
  have hd := graph_sub hz hw
  have heq : freeTranslate x U t v - (freeTranslate x U t v - T v) = T v := by abel
  change Graph (x.F.energy.power p)
    (freeTranslate x U t v - (freeTranslate x U t v - T v)) (z - w) at hd
  rw [heq] at hd
  exact hd.choose

/-- Uniform bounds multiply when the inner and outer families preserve the same graph. -/
theorem UniformTranslateGraphBound.trans {U V : Unitary x.H x.H} {out : Bool}
    (hU : UniformTranslateGraphBound x U out) (hV : UniformTranslateGraphBound x V out) :
    UniformTranslateGraphBound x (U.trans V) out := by
  intro p hp
  obtain ⟨C, hC, hUp⟩ := hU p hp
  obtain ⟨D, hD, hVp⟩ := hV p hp
  refine ⟨D * C, mul_nonneg hD hC, ?_⟩
  filter_upwards [hUp, hVp] with t hu hv
  intro v w hw
  obtain ⟨a, ha, hna⟩ := hu v w hw
  obtain ⟨b, hb, hnb⟩ := hv _ a ha
  rw [freeTranslate_trans]
  exact ⟨b, hb, hnb.trans ((mul_le_mul_of_nonneg_left hna hD).trans_eq (mul_assoc _ _ _).symm)⟩

/-- The outer family needs uniform control at the same order as the inner error. -/
theorem translates_trans {U V : Unitary x.H x.H} {out : Bool} {S T : Op x.H}
    (hU : translates x U out S) (hV : translates x V out T)
    (hVb : UniformTranslateGraphBound x V out) (hS : PreservesPowerDomains x S) :
    translates x (U.trans V) out (T * S) := by
  constructor
  · intro v
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 (hU.1 v)) (ε / 2) (by positivity),
      (Metric.tendsto_nhds.1 (hV.1 (S v))) (ε / 2) (by positivity)] with t hu hv
    rw [dist_eq_norm] at hu hv ⊢
    change ‖freeTranslate x (U.trans V) t v - T (S v)‖ < ε
    rw [freeTranslate_trans]
    calc
      _ = ‖freeTranslate x V t (freeTranslate x U t v - S v) +
          (freeTranslate x V t (S v) - T (S v))‖ := by rw [map_sub]; congr 1; abel
      _ ≤ ‖freeTranslate x U t v - S v‖ + ‖freeTranslate x V t (S v) - T (S v)‖ := by
        simpa only [freeTranslate_norm] using norm_add_le
          (freeTranslate x V t (freeTranslate x U t v - S v)) (freeTranslate x V t (S v) - T (S v))
      _ < ε := by
        change ‖freeTranslate x U t v - S v‖ < ε / 2 at hu
        change ‖freeTranslate x V t (S v) - T (S v)‖ < ε / 2 at hv
        linarith
  · intro p hp v ε hε
    obtain ⟨C, hC, hVb⟩ := hVb p hp
    have hδ : 0 < ε / (2 * (C + 1)) := by positivity
    filter_upwards [hVb, hU.2 p hp v _ hδ, hV.2 p hp ⟨S v, hS p hp v⟩ _ (half_pos hε)]
      with t hVb hUt hVt
    obtain ⟨a, ha, hna⟩ := hUt
    obtain ⟨b, hb, hnb⟩ := hVb _ a ha
    obtain ⟨d, hd, hnd⟩ := hVt
    change x.F.energy.graphBound p (freeTranslate x (U.trans V) t v - T (S v)) ε
    rw [freeTranslate_trans]
    have he : freeTranslate x V t (freeTranslate x U t v) - T (S v) =
        freeTranslate x V t (freeTranslate x U t v - S v) +
          (freeTranslate x V t (S v) - T (S v)) := by rw [map_sub]; abel
    rw [he]
    refine ⟨b + d, graph_add hb hd, (norm_add_le _ _).trans ?_⟩
    have hc : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have hn : ‖b‖ ≤ ε / 2 :=
      hnb.trans ((mul_le_mul_of_nonneg_left hna hC).trans hc)
    linarith

/-- Composing two translates keeps both the end limit and the uniform graph estimate. -/
theorem translates_trans_controlled {U V : Unitary x.H x.H} {out : Bool} {S T : Op x.H}
    (hU : translates x U out S) (hV : translates x V out T)
    (hUb : UniformTranslateGraphBound x U out) (hVb : UniformTranslateGraphBound x V out) :
    translates x (U.trans V) out (T * S) ∧ UniformTranslateGraphBound x (U.trans V) out :=
  ⟨translates_trans hU hV hVb (translates_preservesPowerDomains hU hUb), hUb.trans hVb⟩

private theorem freeTranslate_symm_cancel (U : Unitary x.H x.H) (t : ℝ) (v : x.H.E) :
    freeTranslate x U.symm t (freeTranslate x U t v) = v := by
  simp only [freeTranslate_apply, free_cancel, LinearIsometryEquiv.symm_apply_apply]
  simpa only [neg_neg] using free_cancel x (-t) v

private theorem graph_neg {A : PartialOp x.H} {v w : x.H.E} (h : Graph A v w) :
    Graph A (-v) (-w) := by
  obtain ⟨hv, rfl⟩ := h
  exact ⟨A.domain.neg_mem hv, A.map_neg ⟨v, hv⟩⟩

/-- A prescribed right inverse of the limit is the inverse translate limit if it preserves
the target domain and the inverse family is uniformly bounded there. -/
theorem translates_symm {U : Unitary x.H x.H} {out : Bool} {T S : Op x.H}
    (hU : translates x U out T) (hTS : ∀ v, T (S v) = v)
    (hUb : UniformTranslateGraphBound x U.symm out) (hS : PreservesPowerDomains x S) :
    translates x U.symm out S := by
  have he (t : ℝ) (v : x.H.E) :
      freeTranslate x U.symm t v - S v = -freeTranslate x U.symm t (freeTranslate x U t (S v) - v) := by
    rw [map_sub, freeTranslate_symm_cancel, neg_sub]
  constructor
  · intro v
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 (hU.1 (S v))) ε hε] with t ht
    rw [dist_eq_norm, hTS] at ht
    rw [dist_eq_norm]
    change ‖freeTranslate x U.symm t v - S v‖ < ε
    rw [he, norm_neg, freeTranslate_norm]
    exact ht
  · intro p hp v ε hε
    obtain ⟨C, hC, hUb⟩ := hUb p hp
    have hδ : 0 < ε / (C + 1) := by positivity
    filter_upwards [hUb, hU.2 p hp ⟨S v, hS p hp v⟩ _ hδ] with t ht hw
    obtain ⟨a, ha, hna⟩ := hw
    change Graph (x.F.energy.power p) (freeTranslate x U t (S v) - T (S v)) a at ha
    rw [hTS] at ha
    obtain ⟨b, hb, hnb⟩ := ht _ a ha
    change x.F.energy.graphBound p (freeTranslate x U.symm t v - S v) ε
    rw [he]
    refine ⟨-b, graph_neg hb, ?_⟩
    rw [norm_neg]
    have hc : C * (ε / (C + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    exact hnb.trans ((mul_le_mul_of_nonneg_left hna hC).trans hc)

end QG.Canonical.RadialGroup
