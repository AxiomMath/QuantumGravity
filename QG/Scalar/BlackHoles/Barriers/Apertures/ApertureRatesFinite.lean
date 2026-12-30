import QG.Canonical.BlackHoles.Aperture
import QG.Scalar.BlackHoles.Barriers.Apertures.Rates
import Mathlib.Order.Filter.AtTopBot.Finset

/-! The finite multiplet luminosities exhaust the full mode sum. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology Classical

namespace QG.Scalar.Barriers

private def liftApertureMode (L : Finset Multiplet)
    (hv : ∀ i ∈ L, validMode i.1 i.2) :
    (Σ i : {i // i ∈ L}, Fin (multiplicity i.1)) ↪ ModeIndex where
  toFun q := ⟨q.1.1.1, q.1.1.2, q.2, hv q.1.1 q.1.2⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    have hi : i = i' := Subtype.ext (congrArg spin he)
    subst i'
    have hj : j = j' := Fin.ext (congrArg (fun q : ModeIndex => q.component.val) he)
    subst j'
    rfl

private def apertureModes (L : Finset Multiplet) (hv : ∀ i ∈ L, validMode i.1 i.2) :
    Finset ModeIndex :=
  (L.attach.sigma (fun i => (Finset.univ : Finset (Fin (multiplicity i.1))))).map
    (liftApertureMode L hv)

private theorem mem_apertureModes (L : Finset Multiplet) (hv : ∀ i ∈ L, validMode i.1 i.2)
    (j : ModeIndex) : j ∈ apertureModes L hv ↔ spin j ∈ L := by
  constructor
  · intro hj
    obtain ⟨⟨i,c⟩, _, rfl⟩ := Finset.mem_map.mp hj
    exact i.property
  · intro hj
    refine Finset.mem_map.mpr ⟨⟨⟨spin j, hj⟩, j.component⟩, ?_, ?_⟩
    · exact Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩
    · cases j
      rfl

private theorem finiteRate_eq_sum_modes (F : Barrier) (L : Finset Multiplet)
    (hv : ∀ i ∈ L, validMode i.1 i.2) :
    QG.Canonical.Aperture.finiteRate F L =
      ∑ j ∈ apertureModes L hv, ∫ k in Ioi (0 : ℝ), k * occupation F j k / (2*Real.pi) := by
  classical
  unfold apertureModes
  rw [Finset.sum_map, Finset.sum_sigma]
  unfold QG.Canonical.Aperture.finiteRate
  rw [← Finset.sum_attach L]
  apply Finset.sum_congr rfl
  intro i hi
  change _ = ∑ _ : Fin (multiplicity (i : Multiplet)),
    ∫ k in Ioi (0 : ℝ), k * (Γ F (i : Multiplet).1 (i : Multiplet).2 k * thermal k) / (2*Real.pi)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Cofinal finite multiplet lists recover the full luminosity, with no monotonicity
assumption on the lists. -/
theorem finiteRate_tendsto {I : Type*} {f : Filter I} (F : Barrier) {L : I → Finset Multiplet}
    (hv : ∀ n, ∀ i ∈ L n, validMode i.1 i.2)
    (hc : ∀ i : Multiplet, validMode i.1 i.2 → ∀ᶠ n in f, i ∈ L n) :
    Tendsto (fun n => QG.Canonical.Aperture.finiteRate F (L n)) f (𝓝 (alpha F)) := by
  have hcofinal : Tendsto (fun n => apertureModes (L n) (hv n)) f atTop := by
    rw [Filter.atTop_finset_eq_iInf, tendsto_iInf]
    intro j
    exact tendsto_principal.mpr ((hc (spin j) j.high).mono fun n hn =>
      Finset.singleton_subset_iff.mpr ((mem_apertureModes _ _ j).mpr hn))
  have hmode : Tendsto
      (fun s : Finset ModeIndex => ∑ j ∈ s, ∫ k in Ioi (0 : ℝ), k * occupation F j k / (2*Real.pi))
      atTop (𝓝 (alpha F)) := hasSum_power F
  exact (hmode.comp hcofinal).congr' (Eventually.of_forall fun n =>
    (finiteRate_eq_sum_modes F (L n) (hv n)).symm)

theorem exists_finiteRate_close (F : Barrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Finset Multiplet, (∀ i ∈ L, validMode i.1 i.2) ∧
      alpha F - ε < QG.Canonical.Aperture.finiteRate F L := by
  let L (s : Finset ModeIndex) := s.image spin
  have hvalid (s : Finset ModeIndex) (i : Multiplet) (hi : i ∈ L s) : validMode i.1 i.2 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact j.high
  have hcofinal (i : Multiplet) (hi : validMode i.1 i.2) :
      ∀ᶠ s : Finset ModeIndex in atTop, i ∈ L s := by
    let j : ModeIndex := ⟨i.1, i.2, ⟨0, by omega⟩, hi⟩
    filter_upwards [eventually_ge_atTop ({j} : Finset ModeIndex)] with s hs
    exact Finset.mem_image.mpr ⟨j, hs (Finset.mem_singleton_self _), rfl⟩
  have h := finiteRate_tendsto F (L := L) hvalid hcofinal
  have he : ∀ᶠ s in atTop, alpha F - ε < QG.Canonical.Aperture.finiteRate F (L s) :=
    (tendsto_order.mp h).1 _ (by linarith only [hε])
  obtain ⟨s, h⟩ := he.exists
  exact ⟨L s, hvalid s, h⟩

end QG.Scalar.Barriers
