import QG.Approximation.Symbols.GramImage
import QG.Approximation.Symbols.Columns
import QG.Approximation.Symbols.Normalized

/-! Uniform limits of compactly supported rescaled responses yield every continuous Gram multiplier, with arbitrarily small absolute expense. No bound on the approximating polynomial is required. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry

variable {d g s a b A K m : ℕ} {L : ℝ} {D : Direction} {c : Constants}
  {G : Pattern (d+1)} {t : Fin (d+1) → Fin (d+1)}

abbrev Responses (d g s a b : ℕ) (L : ℝ) :=
  Grid (d+1) g s → C(Box a b × Window d L,ℂ)

def measured (F : Responses d g s a b L) :=
  moments (windowMeasure d L) (sample d L) F

def observation (D : Direction) (c : Constants) (G : Pattern (d+1))
    (t : Fin (d+1) → Fin (d+1)) (A K : ℕ) (R : ℝ) (p : Columns g s)
    (z : Grid (d+1) g s) (θ : Box a b) (k : Momenta d) :=
  G.response t c (G.scaled A K R (positions D p θ z)) (polygon k)

/-- The compact region is fixed before a polynomial approximant is chosen. -/
structure ObservationLimit (D : Direction) (c : Constants) (G : Pattern (d+1))
    (t : Fin (d+1) → Fin (d+1)) (A K : ℕ) (p : ℝ → Columns g s)
    (f : Responses d g s a b L) : Prop where
  supported : ∀ᶠ R in atTop, ∀ z, ∀ θ : Box a b, ∀ k : Momenta d, L < ‖k‖ →
    observation D c G t A K R (p R) z θ k = 0
  approximants : ∃ F : ℝ → Responses d g s a b L,
    (∀ᶠ R in atTop, ∀ z θ k, F R z (θ,k) = observation D c G t A K R (p R) z θ k.val) ∧
    ∀ z, Tendsto (fun R => F R z) atTop (𝓝 (f z))

variable {p : ℝ → Columns g s} {f : Responses d g s a b L}

theorem ObservationLimit.approach (h : ObservationLimit D c G t A K p f)
    (hn : 2 ≤ d+1) (hK : K ≤ 2*A) (hm : m ≤ 2*A) (w : Contraction (d+1) → ℝ)
    (u : C(Image d L,ℝ)) :
    measured f u ∈ approachable w m atTop (fun R => leadingTable D c hn a b (p R)) := by
  let M := approachable w m atTop (fun R => leadingTable D c hn a b (p R))
  change u ∈ M.comap (measured f).toLinearMap
  refine words_total ((approachable_closed ..).preimage (measured f).continuous) (fun l => ?_) u
  obtain ⟨ν,hν,he⟩ := G.scaled_realization t hn hK l
  refine approachable_single w m _ _ (ν := ν) (fun r hr => hm.trans (hν r hr))
    (G.coefficient_limit hK l) ?_
  obtain ⟨F,hF,hf⟩ := h.approximants
  refine (moments_tendsto (windowMeasure d L) (sample d L) (gramWord l) hf).congr' ?_
  filter_upwards [h.supported,hF,eventually_gt_atTop (0:ℝ)] with R hs hR hr
  ext z θ
  rw [moments_apply]
  simp_rw [hR]
  let Φ (k : Momenta d) := (wordValue l (gram (polygon k)) : ℂ) *
    observation D c G t A K R (p R) z θ k
  have hz : ∀ k, L < ‖k‖ → Φ k = 0 :=
    fun k hk => by unfold Φ; rw [hs z θ k hk,mul_zero]
  change (∫ k : Window d L, Φ k ∂windowMeasure d L).re =
    G.coefficient A K l R * flatIntegral c ν hn (positions D (p R) θ z)
  rw [window_integral hz, show (∫ k, Φ k) = _ from he R hr c (positions D (p R) θ z),
    Complex.ofReal_re]

theorem ObservationLimit.test (h : ObservationLimit D c G t A K p f)
    (hn : 2 ≤ d+1) (hK : K ≤ 2*A) (hm : m ≤ 2*A) (w : Contraction (d+1) → ℝ)
    {u : C(Image d L,ℝ)} {r : C(Window d L,ℝ)} {x : Table (d+1) g s a b}
    {ε : ℝ} (hε : 0 < ε)
    (hr : 0 < ∫ k, r k ∂windowMeasure d L)
    (hu : ∀ i θ k, ‖(u (sample d L k) : ℂ) * f i (θ,k) - ↑(r k * x i θ)‖ ≤ ε/2 * r k) :
    ∀ᶠ R in atTop, Feasible w m (leadingTable D c hn a b (p R)) x ε := by
  have ha := (approachable w m atTop (fun R => leadingTable D c hn a b (p R))).smul_mem
    (∫ k, r k ∂windowMeasure d L)⁻¹ (h.approach hn hK hm w u)
  have he := normalized_moments _ _ _ u r x (half_pos hε).le hr hu
  filter_upwards [ha _ (half_pos hε)] with R hR
  obtain ⟨l,hl,hp,hd⟩ := hR
  refine ⟨l,hl,hp.trans (half_lt_self hε),(dist_triangle _ ((∫ k, r k ∂windowMeasure d L)⁻¹ • measured f u) _).trans_lt ?_⟩
  exact (add_lt_add_of_lt_of_le hd he).trans_eq (add_halves _)

end QG.Approximation
