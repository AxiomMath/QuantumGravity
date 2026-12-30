import QG.Approximation.GramKernels.SplitReflection
import QG.Approximation.FiniteNets.MatrixCriteria
import QG.Approximation.GramKernels.WordReflections

/-! Pass from the reflected comparison to the original priced lists. Each Fourier weight is unchanged by both label reflections. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson

variable {c : Constants} {H : Hilbert} {D : Dynamics H c.hbar} {L : LabelLists}
    {l : ℕ → ℕ} {j : ℕ} {P : WeightedAxes}

theorem flip_row_le (p : ℕ) (u : Slice) :
    ‖row p (flipSlice u)‖ ≤ ‖row p u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  refine le_trans ?_ (norm_le_pi_norm (row p u) i)
  rcases i with _ | ⟨a,b⟩
  · have he : spectrum none (flipSlice u) = -spectrum none u :=
      map_neg (spectrum none) u
    change ‖readSpectrum p (spectrum none (flipSlice u))‖ ≤ ‖readSpectrum p (spectrum none u)‖
    rw [he,map_neg,norm_neg]
  exact le_rfl

theorem Mirror.gauge_le (m : Mirror) (p : ℕ) (z : Label) :
    ‖gauge p (m.act z)‖ ≤ ‖gauge p z‖ := by
  have hs (w : Label) : ‖gauge p (scalarLabel w)‖ ≤ ‖gauge p w‖ :=
    max_le_max (flip_row_le p w.1) (flip_row_le p w.2)
  have hr : ‖gauge p (reverseLabel z)‖ ≤ ‖gauge p z‖ := by
    change max ‖row p z.1‖ ‖row p (-z.2)‖ ≤ max ‖row p z.1‖ ‖row p z.2‖
    rw [map_neg,norm_neg]
  rcases m with ⟨_|_,_|_⟩
  · exact le_rfl
  · exact hr
  · exact hs z
  exact (hs _).trans hr

def LabelLists.orbit (L : LabelLists) : LabelLists where
  sets n j := ⋃ m : Mirror, m.act '' L.sets n j
  grows n _ _ h := iUnion_mono fun _ => image_mono (L.grows n h)
  cover n z := by
    obtain ⟨j,hj⟩ := L.cover n z
    exact ⟨j,mem_of_superset hj fun x hx => mem_iUnion.mpr ⟨(false,false),x,hx,rfl⟩⟩

theorem LabelLists.orbit_mirrors (L : LabelLists) : Mirrors L.orbit := by
  intro n j z hz
  obtain ⟨⟨a,b⟩,x,hx,rfl⟩ := mem_iUnion.mp hz
  refine ⟨mem_iUnion.mpr ⟨(!a,b),x,hx,?_⟩,mem_iUnion.mpr ⟨(a,!b),x,hx,?_⟩⟩ <;>
    cases a <;> cases b <;> simp [Mirror.act,scalarLabel,reverseLabel]
  rfl

theorem PricedLists.orbit (a : PricedLists (c := c) D L l) :
    PricedLists (c := c) D L.orbit l := by
  refine ⟨a.stable,a.words,fun n j => ?_⟩
  change TotallyBounded (gauge (l n) '' ⋃ m : Mirror, m.act '' L.sets n j)
  rw [image_iUnion]
  apply totallyBounded_iUnion.mpr
  intro m
  rw [image_image]
  refine tb_lipschitz (a.small n j) zero_lt_one (fun x _ y _ => ?_)
  rw [one_mul,dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,sub_eq_add_neg,
    ← m.neg,← m.add,← sub_eq_add_neg]
  exact m.gauge_le _ _

theorem LabelLists.orbit_test {u : List Pulse} (hu : L.tested j u) :
    L.orbit.tested j u := by
  obtain ⟨n,hn,hk,ha⟩ := hu
  exact ⟨n,hn,hk,fun e he => mem_iUnion.mpr ⟨(false,false),_,ha e he,rfl⟩⟩

theorem Simulates.ofOrbit {A : Snapshot H} {k : ℕ} {d : Levels k} {v : Fin k → H.E}
    (h : Simulates c P A L.orbit j d v) : Simulates c P A L j d v := by
  let ι : SlotTest L j k → SlotTest L.orbit j k :=
    fun i => (⟨i.1.val,LabelLists.orbit_test i.1.property⟩,i.2)
  intro ε he
  obtain ⟨N,hN⟩ := h ε he
  refine ⟨N,fun B hb => ?_⟩
  obtain ⟨r,f,hf,hg⟩ := hN B hb
  exact ⟨r,f,hf,fun θ i t => hg θ (ι i) (ι t)⟩

end QG.Approximation
