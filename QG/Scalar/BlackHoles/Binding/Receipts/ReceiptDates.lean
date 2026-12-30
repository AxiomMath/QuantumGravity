import QG.Scalar.BlackHoles.Binding.Receipts.TrainCells
import QG.Canonical.BlackHoles.Counts

/-! The complete address set for the early receipt. The same closed interval
is used for both arms, and an interior interval is filled once the worst
lattice spacing falls below its length. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Binding

open QG.ScalarModel.BH QG.ScalarModel.BH.Body

private def receiptSites {F : Barrier} (s : Span F) (R T a b : ℝ) :
    Finset (Fin s.n × ℕ) := by
  classical
  exact (Finset.univ.biUnion fun j : Fin s.n =>
    (Finset.range (⌊(T - a) / ((s.g j).sep / R ^ 2)⌋₊ + 1)).image (j, ·)).filter
    fun p => T - p.2 * (s.g p.1).sep / R ^ 2 ∈ Icc a b

private theorem mem_receiptSites {F : Barrier} (s : Span F) {R T a b : ℝ}
    (hR : R ≠ 0) (j : Fin s.n) (k : ℕ) :
    (j, k) ∈ receiptSites s R T a b ↔ T - k * (s.g j).sep / R ^ 2 ∈ Icc a b := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    have hd : 0 < (s.g j).sep / R ^ 2 := div_pos (s.g j).positive.1 (sq_pos_of_ne_zero hR)
    have hk : (k : ℝ) ≤ (T - a) / ((s.g j).sep / R ^ 2) := by
      apply (le_div_iff₀ hd).mpr
      have hh := h.1
      rw [mul_div_assoc] at hh
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hk)), rfl⟩⟩, h⟩

/-- Enumerate the entire receipt window, independently of the apparatus
and with endpoints included as required by the canonical `Catch`. -/
def receiptCatch {F : Barrier} (s : Span F) {R : ℝ} (hR : R ≠ 0) (T a b : ℝ) :
    Catch s R T a b := by
  classical
  let S := receiptSites s R T a b
  let e := (Fintype.equivFin ↥S).symm
  let address := e.toEmbedding.trans (Function.Embedding.subtype fun p => p ∈ S)
  refine ⟨Fintype.card ↥S, address, ?_⟩
  intro j k
  rw [← mem_receiptSites s hR j k]
  constructor
  · rintro ⟨p, hp⟩
    exact hp ▸ (e p).2
  · intro h
    exact ⟨e.symm ⟨_, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨_, h⟩)⟩

/-- Once the spacing is below the subinterval length, every band has an
address in the strict interval, for any complete enumeration. -/
theorem Catch.address_in_interval {F : Barrier} {s : Span F} {R T a b u v : ℝ}
    (l : Catch s R T a b) (hR : 0 < R) (hvT : v ≤ T) (hau : a ≤ u) (hvb : v ≤ b)
    (j : Fin s.n) (hgap : (s.g j).sep / R ^ 2 < v - u) :
    ∃ z : Fin l.count, (l.address z).1 = j ∧
      T - (l.address z).2 * (s.g j).sep / R ^ 2 ∈ Ioo u v := by
  obtain ⟨k, hk⟩ := train_site_in_interval (s.g j) hR hvT hgap
  change T - k * (s.g j).sep / R ^ 2 ∈ Ioo u v at hk
  obtain ⟨z, hz⟩ := (l.all j k).mpr ⟨hau.trans hk.1.le, hk.2.le.trans hvb⟩
  exact ⟨z, congrArg Prod.fst hz, by rw [congrArg Prod.snd hz]; exact hk⟩

/-- The date coverage clause of a receipt exhaustion follows from the
uniform mesh bound, including on bands outside any fixed compact set. -/
theorem datedExhaustion_of_uniformMesh {F : Barrier} {T a b : ℝ} (hb : b ≤ T)
    (s : ℝ → Span F) (hex : exhausts s)
    (hstage : ∃ (menu : ℕ → Span F) (stage : ℝ → ℕ),
      Monotone stage ∧ Tendsto stage atTop atTop ∧ ∀ᶠ R in atTop, s R = menu (stage R))
    (hmesh : ∀ δ > (0 : ℝ), ∀ᶠ R in atTop, ∀ j : Fin (s R).n,
      let band := (s R).edges j
      (band.B - band.A) / band.A < δ ∧ ((s R).g j).sep / R ^ 2 < δ) :
    QG.Canonical.BH.Body.datedExhaustion T a b s := by
  refine ⟨hex, hstage, hmesh, ?_⟩
  intro u v hu huv hv
  filter_upwards [eventually_gt_atTop (0 : ℝ), hmesh (v - u) (sub_pos.mpr huv)] with R hR hRmesh
  intro l j
  exact Catch.address_in_interval l hR (hv.le.trans hb) hu.le hv.le j (hRmesh j).2

end QG.Scalar.Binding
