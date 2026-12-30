import QG.Canonical.Stations

/-! The supported pilot axes and grazing endpoint quadratures are tensor-valued. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Stations QG.Canonical.StationSources

namespace QG.Scalar.Fields

set_option autoImplicit false

private theorem pilot_tensor_quadratures (hbar K : ℝ) (f : TT) (k : Space3) :
    (Real.sqrt (hbar / K) • amplitude hbar ((f, 0), 0)) k sc = 0 ∧
    (Real.sqrt (hbar * K) • amplitude hbar (0, f, 0)) k sc = 0 := by
  simp [Pi.smul_apply, amplitude, fourierSlice, sc, transform]

/-- Both pilot window cases use only tensor modes at the supported dates.
The grazing endpoint quadratures have zero scalar component at every momentum. -/
theorem flight_pilot_tensor {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {χ : Test} {b l C : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {N : ℕ} (T : Canonical.Stations.PilotPlan w P N l C)
    (i : Fin 6) (r : ScalarModel.Stations.Record) :
    (∀ t ∈ tsupport (T.arms i r).h, ∀ k, (T.arms i r).axis t k sc = 0) ∧
    match T.sites i r with
    | .rim _ _ _ => True
    | .grazing _ _ _ _ E =>
      ∀ d j k, (E d).q (T.K i) j k sc = 0 ∧ (E d).p (T.K i) j k sc = 0 := by
  have hWindow := (T.limits.2.2 i r).2.2
  unfold Window at hWindow
  obtain ⟨_, _, _, _, _, hWindow⟩ := hWindow
  cases hSite : T.sites i r with
  | rim f y p =>
    rw [hSite] at hWindow
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hAxis, _, _, _⟩ := hWindow
    refine ⟨fun t _ k => ?_, trivial⟩
    rw [hAxis t]
    split
    · exact (pilot_tensor_quadratures c.hbar (T.K i) f k).1
    · exact (pilot_tensor_quadratures c.hbar (T.K i) f k).2
  | grazing y p u date E =>
    rw [hSite] at hWindow
    obtain ⟨hEndpoint, _, _, hPair, _⟩ := hWindow
    have hQP (d : Bool) (j : Fin (E d).n) (k : Space3) :
        (E d).q (T.K i) j k sc = 0 ∧ (E d).p (T.K i) j k sc = 0 :=
      pilot_tensor_quadratures c.hbar (T.K i) ((E d).tensor j) k
    refine ⟨?_, hQP⟩
    intro t ht k
    have hSupport : tsupport (T.arms i r).h ⊆ bumpDates u (date false) ∪ bumpDates u (date true) := by
      rw [hPair.2.2.2.2]
      exact tsupport_sub (fun s => u (s - date false)) (fun s => u (s - date true))
    have hDate : ∃ d, t ∈ bumpDates u (date d) := by
      rcases hSupport ht with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨d, hd⟩ := hDate
    obtain ⟨_, _, _, _, _, hAxis, _⟩ := hEndpoint d
    rw [(hAxis t hd).2.2.1, Canonical.PilotSettings.synthesis]
    simp only [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    simp only [Pi.add_apply, Pi.smul_apply, (hQP d j k).1, (hQP d j k).2, smul_zero, add_zero]

end QG.Scalar.Fields
