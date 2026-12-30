import QG.Approximation.FiniteNets.RegisterNet
import QG.Approximation.FiniteNets.LabelLists

/-! Select a placement on all finite matrix tests from Gram estimates on equal-time columns only. Both the placement and the error cover all the interleavings and dates. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {F H : Hilbert} {L : LabelLists} {k j : ℕ} {v : Fin k → H.E}
    {B : Snapshot H} {ε : ℝ}

abbrev SlotTest (L : LabelLists) (j k : ℕ) := {u // L.tested j u} × Fin k

def table (B : Snapshot H) (v : Fin k → H.E) (L : LabelLists) (j : ℕ) :
    SlotTest L j k → H.E := fun a => B.act a.1.val (v a.2)

def SmallTable (B : Snapshot H) (v : Fin k → H.E) (L : LabelLists) (j : ℕ) :=
  TotallyBounded (Set.range (table B v L j))

theorem place_lines (hH : ¬FiniteDimensional ℂ H.E)
    (hv : ∀ i, B.ReadyAt (v i)) (hc : SmallTable B v L j)
    (d : Levels k) (hε : 0 < ε) :
    ∃ η > 0, ∀ {F : Hilbert}, ¬FiniteDimensional ℂ F.E →
      ∀ {A : Snapshot F} {f : Fin k → F.E}, (∀ i, A.ReadyAt (f i)) →
      GramClose η (table A f L j) (table B v L j) →
        ∃ U : Unitary F H, ∀ w, L.mixed j w →
          dist (U (d.run A f w)) (d.run B v w) ≤ ε := by
  obtain ⟨D,hD⟩ := hc.isBounded.exists_norm_le
  let R := max 0 D + 1
  have hr : 1 ≤ R := le_add_of_nonneg_left (le_max_left ..)
  obtain ⟨M,hM,hm⟩ := d.compare j (zero_le_one.trans hr)
  let δ := min 1 (ε/(M+1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨η,hη,h⟩ := register_net hH hc hδ
  refine ⟨η,hη,?_⟩
  intro F hF A f hf hg
  obtain ⟨U,hU⟩ := h hF _ hg
  refine ⟨U,fun w hw => ?_⟩
  obtain ⟨n,hn,hw,hl⟩ := hw
  have he (u) (hu : Pack (L.sets n j) n u) (i) :
      Coupled δ R (U (A.act u (f i))) (B.act u (v i)) := by
    let a : SlotTest L j k := (⟨u,n,hn,hu⟩,i)
    have hd : ‖B.act u (v i)‖ ≤ max 0 D := le_max_of_le_right
      (hD _ (Set.mem_range_self (f := table B v L j) a))
    have hu' : dist (U (A.act u (f i))) (B.act u (v i)) ≤ δ := (hU a).le
    refine ⟨?_, hd.trans (le_add_of_nonneg_right zero_le_one),?_⟩
    · have hh := norm_sub_norm_le (U (A.act u (f i))) (B.act u (v i))
      rw [dist_eq_norm_sub] at hu'
      unfold R
      unfold δ at hu'
      linarith [min_le_left 1 (ε/(M+1))]
    rw [← dist_eq_norm_sub]
    exact hu'.trans (le_mul_of_one_le_right hδ.le hr)
  have eq := hm hδ.le hf hv he w (hw.trans hn) (fun l h => (hl l h).1) []
    (empty_pack ..) hw
  rw [dist_eq_norm_sub]
  apply eq.error.trans
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans
    ((le_div_iff₀ (by positivity : 0 < M+1)).mp (min_le_right _ _))

end QG.Approximation
