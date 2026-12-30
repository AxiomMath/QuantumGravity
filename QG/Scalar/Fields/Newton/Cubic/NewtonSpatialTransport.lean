import QG.Canonical.RadialProduct
import QG.Scalar.Scattering.Radial.RadialMotionPulse
import QG.Scalar.Fields.Returns.Laws.ChargeGraph
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Raw spatial momentum graphs at the Newton entry. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

private theorem spatial_char (v : x.H.E) (t : Space3) :
    charFun ((marginal x.F.charge measurable_snd).spectral.law v) t =
      ⟪v, x.F.charge.bounded (character c.hbar (0, (-c.hbar) • t)) v⟫_ℂ := by
  let f : Space3 → ℂ := fun p => Complex.exp ((↑⟪p,t⟫_ℝ : ℂ) * Complex.I)
  have hf : IsBoundedBorel f := ⟨by unfold f; fun_prop, 1,
    fun p => (Complex.norm_exp_ofReal_mul_I ⟪p,t⟫_ℝ).le⟩
  have he : f ∘ (Prod.snd : Four → Space3) = character c.hbar (0, (-c.hbar) • t) := by
    funext p
    dsimp only [f, Function.comp_apply, character]
    simp only [zero_mul, zero_sub, real_inner_smul_left, neg_mul, neg_neg,
      mul_div_cancel_left₀ _ c.quantum.ne', real_inner_comm t p.2, mul_comm _ Complex.I]
  calc
    charFun ((marginal x.F.charge measurable_snd).spectral.law v) t =
        ⟪v, (marginal x.F.charge measurable_snd).spectral.bounded f v⟫_ℂ :=
      (boundedDiag _ hf v).symm
    _ = _ := by rw [marginalBounded _ measurable_snd hf, he]

private theorem spatial_graph_of_characters (U : Unitary x.H x.H)
    (hU : ∀ (a : Space3) (u : x.H.E), U (x.F.charge.bounded (character c.hbar (0,a)) u) =
      x.F.charge.bounded (character c.hbar (0,a)) (U u))
    {g : Space3 → ℂ} (hg : Measurable g) (v w : x.H.E) :
    Graph (x.F.charge.mult fun p => g p.2) v w →
      Graph (x.F.charge.mult fun p => g p.2) (U v) (U w) := by
  let S := (marginal x.F.charge measurable_snd).spectral
  have hLaw (u : x.H.E) : S.law (U u) = S.law u := by
    let := S.finite (U u)
    let := S.finite u
    apply Measure.ext_of_charFun
    funext t
    change charFun ((marginal x.F.charge measurable_snd).spectral.law (U u)) t =
      charFun ((marginal x.F.charge measurable_snd).spectral.law u) t
    rw [spatial_char, spatial_char, ← hU, U.inner_map_map]
  exact ((marginalGraph x.F.charge measurable_snd hg v w).symm.trans
    ((transferGraph hLaw hg v w).trans
      (marginalGraph x.F.charge measurable_snd hg (U v) (U w)))).mp

/-- The radial pulse and the regular map preserve every raw spatial
momentum multiplier graph. -/
theorem newton_spatial_transport {pack : Packets x} {collision : CollisionData} {F : Factors x}
    (R : Canonical.RadialProduct.Data pack collision F) {g : Space3 → ℂ} (hg : Measurable g)
    (v w : x.H.E) : Graph (x.F.charge.mult fun p => g p.2) v w →
      Graph (x.F.charge.mult fun p => g p.2) (R.pulse.apply v) (R.pulse.apply w) ∧
      Graph (x.F.charge.mult fun p => g p.2) (F.regular v) (F.regular w) := by
  intro hGraph
  have hRegular := F.symmetries F.regular (by simp)
  exact ⟨spatial_graph_of_characters R.pulse.apply
    (fun a u => Scattering.RadialMotion.pulse_commute (.spatial a) R.pulse u) hg v w hGraph,
    spatial_graph_of_characters F.regular hRegular.2.2.2.1 hg v w hGraph⟩

/-- A coordinate graph for the shell momentum divided by the dilation
scale transports to the undivided physical momentum after dilation. -/
theorem newton_spatial_scaling (c : Constants) {H : Hilbert} (S : Sectors H) (j : Fin 3)
    {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : Measurable g) (v w : H.E) :
    Graph (((sharpAdditiveObservable (fun k : Space3 => c.hbar * k j)
      (by fun_prop)).spectral S).mult fun t => g (t / L)) v w →
      Graph ((S.fock c.hbar).charge.mult fun p => g (p.2 j)) (S.scaling L v) (S.scaling L w) := by
  intro hGraph
  let C := (S.fock c.hbar).charge
  let U := S.scaling L
  let q (p : Four) := L • p
  have hq : Measurable q := by dsimp only [q]; fun_prop
  let f (p : Four) := g (p.2 j / L)
  have hf : Measurable f := hg.comp (by fun_prop)
  have hSource : Graph (C.mult f) v w := by
    apply (S.charge_graph hf v w).mpr
    let A := sharpAdditiveObservable (fun k : Space3 => c.hbar * k j) (by fun_prop)
    have hScaled : Measurable (fun t : ℝ => g (t / L)) := hg.comp (by fun_prop)
    intro n
    filter_upwards [(A.spectral_graph S hScaled v w).mp hGraph n] with k hk
    have hCoord : (freeTotal c.hbar k).2 j = ∑ i, c.hbar * k i j := by
      rw [freeTotal_space]
      change (∑ i, c.hbar • k i).ofLp j = _
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    change S.wave n w k = g ((freeTotal c.hbar k).2 j / L) • S.wave n v k
    rw [hCoord]
    exact hk
  have hLaw (u : H.E) : (marginal C hq).spectral.law (U u) = C.law u := by
    change (C.law (U u)).map q = C.law u
    rw [scaled_charge_law c S hL (U u), U.symm_apply_apply]
  have hTarget := (marginalGraph C hq hf (U v) (U w)).mp
    ((transferGraph hLaw hf v w).mp hSource)
  have hSymbol : f ∘ q = fun p : Four => g (p.2 j) := by
    funext p
    change g ((L • p.2) j / L) = g (p.2 j)
    rw [PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hL.ne']
  rwa [hSymbol] at hTarget

end QG.Scalar.Fields
