import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct

/-! Exchanging the regional Fock factors to express an exterior action. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering QG.Scalar.Microscopic.BandFockProduct

set_option autoImplicit false

private theorem hit_join_swap {c : Constants} {x : Realized c} {V : Set Space3} (hV : MeasurableSet V)
    {v w : x.H.E} (hv : InRegion x Vᶜ v)
    (hw : InRegion x V w) (hw' : InRegion x (Vᶜ)ᶜ w) :
    join hV hv hw = join hV.compl hw' hv := by
  apply eq_of_coherent (x := x)
  intro f hf
  rw [join_coherent hV hv hw hf, join_coherent hV.compl hw' hv hf, mul_comm]

/-- Acting on the inside factor of the complementary split is the same
as acting on the outside factor of the original split. -/
theorem newton_hit_exterior_join {c : Constants} {x : Realized c} {V : Set Space3} (hV : MeasurableSet V)
    (R : Op x.H)
    (hJoin : ∀ {w v : x.H.E} (hw : InRegion x (Vᶜ)ᶜ w)
      (hv : InRegion x Vᶜ v),
      ∃ hz : InRegion x Vᶜ (R v), R (join hV.compl hw hv) = join hV.compl hw hz)
    {v w : x.H.E} (hv : InRegion x Vᶜ v) (hw : InRegion x V w) :
    ∃ hz : InRegion x Vᶜ (R v), R (join hV hv hw) = join hV hz hw := by
  have hw' : InRegion x (Vᶜ)ᶜ w := by simpa only [compl_compl] using hw
  obtain ⟨hz, hR⟩ := hJoin hw' hv
  exact ⟨hz, by rw [hit_join_swap hV hv hw hw', hR, ← hit_join_swap hV hz hw hw']⟩

end QG.Scalar.Laboratory
