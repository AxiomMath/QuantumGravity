import QG.Canonical.MemoryReset

/-! Theorem 7 · Use a common phase convention for the physical Weyl operators and one error
per local arm. Both errors enter the same displacement. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Canonical
open ScalarModel

namespace Gate
open ScalarModel.Paths

abbrev Errors := Paths.Slot → Test

def ErrorClass (L : ℕ → ℝ) (e : ℕ → Errors) (b : ℕ → ℝ) : Prop :=
  Tendsto L atTop atTop ∧ Tendsto (fun n => L n * b n) atTop (𝓝 0) ∧
  (∃ (m : ℕ) (f : Fin m → Test), ∀ n i, e n i ∈ Submodule.span ℝ (Set.range f)) ∧
  ∀ i, Tendsto (fun n => e n i) atTop (𝓝 0)

def branch (e : Errors) (i : Paths.Path) : Label :=
  momentumPulse (e (false, i.1) + e (true, i.2))

theorem commutes (l : Layout) (r : ℝ) (e : Errors) (i : Paths.Path) :
    sigma (jointLoad l r i) (branch e i) = 0 := by
  simp [sigma, flat, jointLoad, branch, momentumPulse]

theorem unshift {hbar : ℝ} {H : Hilbert} (S : QG.System Label H.E hbar)
    (skew : S.sigma = sigma) (l : Layout) (r L : ℝ) (e : Errors) (i : Paths.Path) (v : H.E) :
    S.act (.disp (-(L • jointLoad l r i)))
      (S.act (.disp (L • jointLoad l r i + branch e i)) v) =
        S.act (.disp (branch e i)) v := by
  rw [S.weyl, skew, neg_add_cancel_left]
  simp [phase, sigma, flat, jointLoad, branch, momentumPulse]

def summed (e : Errors) (i : Paths.Path) : Test := e (false, i.1) + e (true, i.2)

theorem branch_eq_momentumPulse (e : Errors) (i : Paths.Path) :
    branch e i = momentumPulse (summed e i) := rfl

theorem summed_errorClass {L : ℕ → ℝ} {e : ℕ → Errors} {b : ℕ → ℝ}
    (h : ErrorClass L e b) : Paths.ErrorClass L (summed ∘ e) b := by
  obtain ⟨hL, hb, ⟨m, f, hf⟩, he⟩ := h
  refine ⟨hL, hb, ⟨m, f, ?_⟩, ?_⟩
  · intro n i
    exact Submodule.add_mem _ (hf n (false, i.1)) (hf n (true, i.2))
  · intro i
    simpa only [Function.comp_apply, summed, add_zero] using
      (he (false, i.1)).add (he (true, i.2))

private def interleave {α : Type*} (e f : ℕ → α) (n : ℕ) : α :=
  if n % 2 = 0 then e (n / 2) else f (n / 2)

private theorem interleave_even {α : Type*} (e f : ℕ → α) (n : ℕ) :
    interleave e f (2 * n) = e n := by
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  rw [interleave, ite_eq_left hmod, hdiv]

private theorem interleave_odd {α : Type*} (e f : ℕ → α) (n : ℕ) :
    interleave e f (2 * n + 1) = f n := by
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [interleave, ite_eq_right hmod, hdiv]

private theorem interleave_errorClass {L : ℕ → ℝ} {e f : ℕ → Errors} {b d : ℕ → ℝ}
    (he : ErrorClass L e b) (hf : ErrorClass L f d) :
    ErrorClass (L ∘ (· / 2)) (interleave e f) (interleave b d) := by
  obtain ⟨hL, hb, ⟨m, u, hu⟩, he⟩ := he
  obtain ⟨_, hd, ⟨n, v, hv⟩, hf⟩ := hf
  have hdiv : Tendsto (fun j : ℕ => j / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop (by decide)
  refine ⟨hL.comp hdiv, ?_, ⟨m + n, Fin.append u v, ?_⟩, ?_⟩
  · simpa only [Function.comp_apply, interleave, mul_ite] using
      (hb.comp hdiv).if' (p := fun j => j % 2 = 0) (hd.comp hdiv)
  · have hspan_u : Submodule.span ℝ (Set.range u) ≤
        Submodule.span ℝ (Set.range (Fin.append u v)) := by
      apply Submodule.span_mono
      rintro _ ⟨i, hi⟩
      exact ⟨Fin.castAdd n i, (Fin.append_left u v i).trans hi⟩
    have hspan_v : Submodule.span ℝ (Set.range v) ≤
        Submodule.span ℝ (Set.range (Fin.append u v)) := by
      apply Submodule.span_mono
      rintro _ ⟨i, hi⟩
      exact ⟨Fin.natAdd m i, (Fin.append_right u v i).trans hi⟩
    intro j i
    by_cases hj : j % 2 = 0
    · simpa only [interleave, ite_eq_left hj] using hspan_u (hu (j / 2) i)
    · simpa only [interleave, ite_eq_right hj] using hspan_v (hv (j / 2) i)
  · intro i
    simpa only [interleave, Function.comp_apply, ite_apply] using
      ((he i).comp hdiv).if' (p := fun j => j % 2 = 0) ((hf i).comp hdiv)

/-- Price all intermediate reset angles, coherent encodings and partial translations. The
free occupation is measured on the cut vector (Volume III). -/
def PrefixCost {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
    {w : Field x} {R : Reset l r c} (s : Paths.Stored w R L) (h : Paths.Path → Test) (B : ℝ) :=
  MemoryReset s B ∧ Paths.transfer s B ∧
    (∃ σ, Reduced s.J.left.pull s.blank σ ∧ MeanBound σ x.D.energy (B/L)) ∧
    ∀ i : Paths.Path, ∀ t, fractions t → ∀ e ∈ Set.Icc (0:ℝ) 1,
      let a := t false • legLoad l r (false,i.1) + t true • legLoad l r (true,i.2)
      ∃ ρ, Reduced (s.J.left.pull ∘ pullOp (w.W (dilate L
        (amplitude c.hbar (L • a + e • momentumPulse (h i)))))) s.blank ρ ∧
        MeanBound ρ x.D.energy (B*L) ∧
        ∃ ρ₀, Reduced (pullOp x.J.symm) ρ ρ₀ ∧ MeanBound ρ₀ x.F.number (B*L^2)

theorem cutCost {c : Constants} {x : Realized c} {l : Layout} {r L B : ℝ}
    {w : Field x} {R : Reset l r c} {s : Paths.Stored w R L} {h : Paths.Path → Test}
    (u : MemoryReset s B) (paid : Paths.PrefixCost s h B) : PrefixCost s h B := by
  obtain ⟨_, tr, blank, loads⟩ := paid
  refine ⟨u, tr, blank, ?_⟩
  intro i t ht e he
  obtain ⟨ρ, state, price, _, number⟩ := loads i t ht e he
  exact ⟨ρ,state,price,number⟩

def GateLimit {c : Constants} {x : Realized c} {l : Layout} {r : ℝ}
    (w : Field x) (R : Reset l r c) : Prop :=
  ∃ S : ∀ L > (8:ℝ), Paths.Stored w R L,
    ∀ L h b, Paths.ErrorClass L h b → ∀ T > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ p,
        let s := S (L n) p
        PrefixCost s (h n) B ∧ ∀ τ : ℝ, |τ| ≤ T → Paths.GateAt s (h n) (b n) τ B ε

theorem sharedGateLimit {c : Constants} {x : Realized c} {l : Layout} {r : ℝ}
    {w : Field x} {R : Reset l r c} (ok : GateLimit w R) :
    ∃ S : ∀ L > (8 : ℝ), Paths.Stored w R L,
      ∀ (L : ℕ → ℝ) (e f : ℕ → Errors) (b d : ℕ → ℝ),
        ErrorClass L e b → ErrorClass L f d → ∀ T > (0 : ℝ), ∃ B > (0 : ℝ),
          ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : 8 < L n,
            let s := S (L n) p
            (PrefixCost s (summed (e n)) B ∧
              ∀ τ : ℝ, |τ| ≤ T → Paths.GateAt s (summed (e n)) (b n) τ B ε) ∧
            (PrefixCost s (summed (f n)) B ∧
              ∀ τ : ℝ, |τ| ≤ T → Paths.GateAt s (summed (f n)) (d n) τ B ε) := by
  obtain ⟨S, hs⟩ := ok
  refine ⟨S, ?_⟩
  intro L e f b d he hf T hT
  let L' : ℕ → ℝ := L ∘ (· / 2)
  -- Use a single budget for the interleaved errors at the repeated sizes.
  obtain ⟨B, hB, paid⟩ := hs L' (summed ∘ interleave e f) (interleave b d)
    (summed_errorClass (interleave_errorClass he hf)) T hT
  refine ⟨B, hB, ?_⟩
  intro ε hε
  have even_top : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id
  have odd_top : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp even_top
  filter_upwards [even_top.eventually (paid ε hε), odd_top.eventually (paid ε hε)] with n hE hF
  intro p
  have dE : (2 * n) / 2 = n := by omega
  have dF : (2 * n + 1) / 2 = n := by omega
  rw [show L' (2 * n) = L n from congrArg L dE] at hE
  rw [show L' (2 * n + 1) = L n from congrArg L dF] at hF
  constructor
  · simpa only [Function.comp_apply, interleave_even] using hE p
  · simpa only [Function.comp_apply, interleave_odd] using hF p

end Gate

variable {c : Constants} {x : Realized c}

/-- The negative TT probe fixes the sign before squaring. The laboratory size tends to
infinity at fixed amplitude and time. -/
def signedTensor (w : Field x) : Prop :=
  ∀ p q f e, calibrationData p q f e →
    ∃ B > (0 : ℝ), ∀ᶠ y in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
      let a := y.1
      let t := y.2
      ∀ᶠ L in atTop, 0 < tensorContrast w f e a t L ∧
        |2*tensorContrast w f e a t L/(a^2*t*forcePair f e) - c.kappa| ≤ B*(a^2+t^2)

def Entanglement (w : Field x) (Gm : ℝ) : Prop :=
  MeasuredG w Gm ∧ signedTensor w ∧ ∃ b > (0 : ℝ), ∀ l : Paths.Layout,
    Paths.cross l = Paths.distanceCombination l ∧ 0 < Paths.cross l ∧
    big (𝓝[>] 0) (fun r => Paths.delta x l r + 7*Real.pi*Gm*r^4*Paths.cross l) (fun r => r^6) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Paths.SmallLoads x l r b ∧ Paths.delta x l r < 0 ∧
      Nonempty (Paths.Reset l r c) ∧ (∀ R : Paths.Reset l r c, Gate.GateLimit w R) ∧
      Paths.NoSeparableGain (Paths.witness x l r (Real.pi*c.hbar/|Paths.delta x l r|))

end QG.Canonical
