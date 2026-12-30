import QG.Approximation.Symbols.Annular
import QG.Approximation.Symbols.Dilate
import QG.Approximation.Symbols.Interior
import QG.Approximation.Symbols.LeadingTests

/-! Finite-profile criterion for leading interpolation. Scale order is chosen after entering an arbitrary open set, before the annular addition and its angular width. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {d g s a b A K : ℕ} {D : Direction} {c : Constants} {u : Modes}

def signalValue (c : Constants) (G : Pattern (d+1)) (t : Fin (d+1) → Fin (d+1))
    (f : Signals g s a b) (z : Grid (d+1) g s) (θ : Box a b) (k : Momenta d) : ℂ :=
  G.response t c (fun i v => f (G.field i) (z i) (θ,v)) (polygon k)

def Isolated (D : Direction) (c : Constants) (x : Table (d+1) g s a b) (ε : ℝ)
    (A : ℕ) : Prop :=
  ∃ (G : Pattern (d+1)) (t : Fin (d+1) → Fin (d+1)) (q : Columns g s), Annular q ∧
  ∀ᶠ L in atTop, ∃ (z : C(Image d L,ℝ)) (r : C(Window d L,ℝ)),
    (0 < ∫ k, r k ∂windowMeasure d L) ∧ ∀ i θ k,
      ‖(z (sample d L k) : ℂ) * signalValue c G t (ideal D A q) i θ k.val -
        ↑(r k * x i θ)‖ ≤ ε * r k

def Localizers (D : Direction) (c : Constants) :=
  ∀ d g s a b : ℕ, 5 ≤ d+1 → ∀ x ∈ basic D.flow (d+1) g s a b, ∀ ε : ℝ, 0 < ε →
    ∀ A, Isolated D c x ε A

theorem SignalLimit.enlarge {L L' : ℝ} {p : ℝ → Columns g s} {f : Signals g s a b}
    (h : SignalLimit D A K p f L) (hl : L ≤ L') : SignalLimit D A K p f L' := by
  refine ⟨h.continuous,h.limit,?_⟩
  filter_upwards [h.supported] with R hR
  exact fun j i θ k hk => hR j i θ k (hl.trans_lt hk)

theorem Isolated.dense {x : Table (d+1) g s a b} {ε : ℝ}
    (h : ∀ A, Isolated D c x (ε/2) A) (hε : 0 < ε) (hn : 2 ≤ d+1)
    (w : Contraction (d+1) → ℝ) (m : ℕ) :
    Dense {v : Variations u |
      Feasible w m (leadingTable D c hn a b (sectionColumns g s v)) x ε} := by
  refine dense_iff_inter_open.mpr fun U ho hne => ?_
  obtain ⟨V,hV,hv,he⟩ := columns_interior ho hne g s
  obtain ⟨p₀,hp₀⟩ := hv
  obtain ⟨B,hB,hv⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((truncated_limit p₀).eventually (hV.eventually_mem hp₀))).exists
  let p := truncated B p₀
  have ht := (tendsto_const_nhds (x := p)).add (enlarged_limit g s)
  rw [add_zero] at ht
  have hh := highFrequency_iff.mp (ht.eventually (hV.eventually_mem hv))
  obtain ⟨K,hK⟩ := hh.exists
  let A := K + m + 1
  have hl : K < 2*A := by unfold A; omega
  obtain ⟨G,t,q,hq,hqt⟩ := h A
  have hu : Dilates q K (enlarged q K) := fun _ hr => enlarged_apply hr q
  obtain ⟨L,hL,hs⟩ := hq.signal hu (truncated_band hB p₀) hl D a b
  obtain ⟨L',hl',z,r,hr,hz⟩ := ((eventually_ge_atTop L).and hqt).exists
  have H := (hs.enlarge hl').observe c G t (hL.trans hl')
  have ha := H.test hn hl.le (show m ≤ 2*A by unfold A; omega) w (x := x) (u := z)
    (r := r) hε hr hz
  obtain ⟨R,hR,hf⟩ := ((hK q).and ha).exists
  obtain ⟨v,hv,hve⟩ := he _ hR
  exact ⟨v,hv,by simp only [mem_ofPred_eq,hve]; exact hf⟩

theorem Localizers.density (h : Localizers D c) (w : Prices) (u : Modes) :
    OpenDensity D c w u := by
  intro n g s a b m hn x hx ε hε
  cases n with
  | zero => omega
  | succ d =>
    exact Isolated.dense (h d g s a b hn x hx _ (half_pos hε)) hε (by omega) (w _) m

theorem Localizers.axes (h : Localizers D c) (w : Prices) {u : Modes}
    (hu : Localized u) :
    ∃ (p : Modes) (P : WeightedAxes), LeadingTests D c w p ∧ P.direction = D ∧
      ∀ g s, P.modes.span g s = p.span g s :=
  choose_columns hu (h.density w u)

end QG.Approximation
