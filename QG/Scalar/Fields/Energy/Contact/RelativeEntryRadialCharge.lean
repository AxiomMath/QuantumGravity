import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy
import QG.Scalar.Fields.Energy.Contact.RelativeEntrySmallCharge
import QG.Scalar.Fields.Returns.Laws.Concentration

/-! The fitted charge comparison in the installed particle coordinates. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

/-- Reading the comoving energy after the actual radial fit compares
    directly with the particle-frame energy. The applied defect acts
    on the particle vector with its vacuum removed. -/
theorem relativeEntry_radial_charge_bound {c : Constants} {x : Realized c}
    {f : Factors x} (hAssigned : Assigned x f) (w : Field x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {L : ℝ} (hL : 0 < L)
    (a : Label) :
    let y := w.W (L • dilate L (amplitude c.hbar a)) x.o
    let V := x.F.scaling L
    let v := V.symm (f.particle.symm y)
    let U := (V.trans f.radial).trans V.symm
    ∀ e k : x.H.E, Graph x.F.energy.operator (v-x.o) e →
      Graph x.F.energy.operator (U (v-x.o)) k →
        |L * rawMean x.D.energy y - rawMean x.F.energy v| ≤ ‖v-x.o‖ * ‖U.symm k-e‖ := by
  dsimp only
  let y := w.W (L • dilate L (amplitude c.hbar a)) x.o
  let V := x.F.scaling L
  let v := V.symm (f.particle.symm y)
  let U := (V.trans f.radial).trans V.symm
  change ∀ e k : x.H.E, Graph x.F.energy.operator (v-x.o) e →
    Graph x.F.energy.operator (U (v-x.o)) k →
      |L * rawMean x.D.energy y - rawMean x.F.energy v| ≤ ‖v-x.o‖ * ‖U.symm k-e‖
  have hAE := (freeOrbit x.F c.quantum).positive
  have ho : x.o = x.F.o := x.Q.vacuum
  have hV : V x.o = x.o := scaling_vacuum x hL
  have hFix : U x.o = x.o := by
    rw [show U x.o = V.symm (f.radial (V x.o)) from rfl, hV]
    have hf : f.radial x.o = x.o := by
      rw [ho]
      exact (f.symmetries f.radial (by simp)).1
    rw [hf]
    exact V.symm_apply_eq.mpr hV.symm
  have hVac : Graph x.F.energy.operator x.o 0 := by
    rw [ho]
    exact vacuum_energy x.F
  have hMap : U v = (x.F.scaling L).symm (x.energyMap y) := by
    simp only [U, v, hAssigned.1, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, V]
  have hMean : rawMean x.F.energy (U v) = L * rawMean x.D.energy y := by
    rw [hMap]
    change (∫ e, e ∂x.F.energy.law ((x.F.scaling L).symm (x.energyMap y))) =
      L * ∫ e, e ∂x.D.energy.law y
    rw [entry_comoving_energy_law x S hF hL y,
      integral_map (f := fun e : ℝ => e) (by fun_prop : Measurable (fun e : ℝ => L * e)).aemeasurable
        continuous_id.aestronglyMeasurable, integral_const_mul]
  intro e k he hk
  rw [← hMean]
  exact (relativeEntry_fitted_charge_of_subtracted_graph x.F.energy hAE U hVac hFix he hk).2

end QG.Scalar.Fields
