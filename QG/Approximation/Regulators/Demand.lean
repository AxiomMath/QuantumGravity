import QG.Approximation.Regulators.PerturbationCost
import QG.Approximation.Regulators.Observation
import QG.Approximation.Regulators.PairOrder

/-! A single precision request controls both word tests on their entire input sets as well as the difference between the two true minima. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

structure WordTest where
  k : ℕ
  m : ℕ
  α : ℝ
  R : ℝ
  pos : 0 < α
  radius : 0 ≤ R

structure Demand extends WordTest where
  ε : ℝ
  accuracy : 0 < ε

def largeTest (i : ℕ) : WordTest :=
  ⟨i,i,(max 1 (i:ℝ))⁻¹,i,by positivity,by positivity⟩

theorem dyadic_pos (i : ℕ) : 0 < Cutoffs.dyadic i := by
  unfold Cutoffs.dyadic
  positivity

structure Outcome (H : Hilbert) where
  bottom : ℝ
  energy : Spectrum H
  vacuum : H.E

variable {H : Hilbert} {g s : ℕ} {hbar κ Δ ε ε' : ℝ}
    {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}
    {r : Reference hh U} {T W : CoreOp (g+s)} {x y z : Outcome H} {t : WordTest}

def outcome (O : ScalarModel.Oscillator H hbar g s) : Outcome H :=
  ⟨O.bottom,O.dyn.energy,O.dyn.S.vacuum⟩

structure Charge (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    (t : WordTest) (x y : Outcome H) (ε : ℝ) : Prop where
  bottom : |x.bottom-y.bottom| ≤ ε
  products : MixedCost hh U x.energy y.energy x.vacuum y.vacuum t.k t.m t.α t.R ε

theorem Charge.trans (h : Charge hh U t x y ε) (h' : Charge hh U t y z ε') :
    Charge hh U t x z (ε+ε') :=
  ⟨(abs_sub_le _ y.bottom _).trans (add_le_add h.bottom h'.bottom), h.products.trans h'.products⟩

theorem Charge.mono (h : Charge hh U t x y ε) (he : ε ≤ ε') :
    Charge hh U t x y ε' := ⟨h.bottom.trans he,h.products.mono le_rfl le_rfl le_rfl he⟩

/-- Order the new jet before the inherited one. Every endpoint satisfying the
specified columns, core, trial and phase can be used in the next comparison. -/
def Pays (r : Reference hh U) (t : WordTest) (T W : CoreOp (g+s)) (ε : ℝ) :=
  ∀ O V : ScalarModel.Oscillator H hbar g s, r.Sees T O → r.Sees W V →
    Charge hh U t (outcome O) (outcome V) ε

variable {c C c' C' : ℝ} {d : Occupation (g+s) → ℝ}

theorem small_charge (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s)) (w w' j : ℕ)
    (hd : StepWeight d) (hc : 0 < c) (hC : 0 ≤ C) (hc' : 0 < c') (hC' : 0 ≤ C')
    (hκ : 0 ≤ κ) (Δ : ℝ) (t : WordTest) (he : 0 < ε) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ {r : Reference hh U} {T W : CoreOp (g+s)},
      r.κ = κ → r.Δ = Δ →
      WeightedOrder w c C d (translateEntries (coreEntry hh U T) 1) →
      WeightedOrder w' c' C' (occupationPower (g+s) j) (coreEntry hh U W) →
      Pays r t (T + μ • W) T ε := by
  obtain ⟨K,_,hk⟩ := perturbation_cost hh U w w' j t.k t.m hd hc hC hc' hC' hκ Δ t.pos t.radius
  have h1 : ∀ᶠ μ in 𝓝[>] (0:ℝ), μ ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,h1,small_cost he K] with μ hm hμ hK
  intro r T W hr hr' hT hW O V ho hv
  unfold Reference.Sees at ho hv
  rw [hr,hr',coreEntry_perturb] at ho
  rw [hr,hr'] at hv
  obtain ⟨hb,hp⟩ := hk ⟨(show 0 < μ from hm).le,hμ⟩ hT hW ho hv
  rw [mul_comm] at hK
  exact ⟨hb.trans hK.le,hp.mono le_rfl le_rfl le_rfl hK.le⟩

end QG.Approximation
