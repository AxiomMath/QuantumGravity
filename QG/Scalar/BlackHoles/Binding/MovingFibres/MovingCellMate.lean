import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellSections
import QG.Boson.Mate
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSectionSupport
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry

/-! Conjugate reflection on the full moving-cell coefficient space. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical.MovingProduct
open QG.ScalarModel.BH hiding Base
open scoped ComplexConjugate

set_option maxHeartbeats 1100000

namespace QG.Scalar.Binding.MovingCellMate

open MovingCellCoefficients

private def opposite (z : Base) : Base := (z.1, -z.2)

private theorem opposite_measure : MeasurePreserving opposite (volume : Measure Base) volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure Space3))

private theorem shellNeg (n : ℕ) : MeasurePreserving (fun k : Shell n => -k) volume volume :=
  volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
    (fun _ => Measure.measurePreserving_neg _)

private theorem jointOpposite (n : ℕ) :
    MeasurePreserving (fun z : Base × Shell n => (opposite z.1, -z.2)) volume volume :=
  opposite_measure.prod (shellNeg n)

private theorem support_mate (c : Constants) (a : Cell) (first n : ℕ) (z : Base) (k : Shell n) :
    (opposite z, -k) ∈ support a c first n ↔ (z, k) ∈ support a.mate c first n := by
  simp only [support, Set.mem_ofPred_eq, opposite, Cell.enlarged, Cell.mate, Cell.scale,
    Cell.scaleIndex, Cell.band, Cell.mid, edge, Body.momentum, Body.energy, frequency,
    Pi.neg_apply, Finset.sum_neg_distrib, smul_neg, ← neg_add, norm_neg]

private def reflectedRaw {a : Cell} {c : Constants} {first N : ℕ} (v : State a c first N)
    (n : ℕ) (i : Internal) (z : Base) : Sector n :=
  QG.Boson.mateSector (raw v n i (opposite z))

private theorem reflected_admissible {a : Cell} {c : Constants} {first N : ℕ}
    (v : State a c first N) : Admissible a.mate c first N (reflectedRaw v) := by
  have hv := raw_admissible v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n i hi
    funext z k σ
    simp only [reflectedRaw, QG.Boson.mateSector, hv.1 n i hi, Pi.zero_apply, map_zero]
  · intro n i
    filter_upwards [opposite_measure.quasiMeasurePreserving.ae (hv.2.1 n i)] with z hz
    refine ⟨QG.Boson.mateSector_valid hz.1, ?_⟩
    filter_upwards [(shellNeg n).quasiMeasurePreserving.ae hz.2] with k hk hcut
    have hzero : raw v n i (opposite z) (-k) = 0 := hk fun h => hcut ((support_mate c a first n z k).mp h)
    funext σ
    simp only [reflectedRaw, QG.Boson.mateSector, hzero, Pi.zero_apply, map_zero]
  · intro n i σ
    exact ((hv.2.2.1 n i σ).comp_measurePreserving (jointOpposite n)).star
  · apply hv.2.2.2.congr
    intro q
    let G (z : Base × Shell q.1) := ∑ σ, ‖raw v q.1 q.2 z.1 z.2 σ‖ ^ 2
    calc
      (∫ z, G z) = ∫ z : Base × Shell q.1, G (opposite z.1, -z.2) :=
        let e : Base × Shell q.1 ≃ᵐ Base × Shell q.1 :=
          ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg Space3)).prodCongr
            (MeasurableEquiv.neg (Shell q.1))
        have hm : MeasurePreserving e volume volume := jointOpposite q.1
        (hm.integral_comp' G).symm
      _ = ∫ z : Base × Shell q.1, ∑ σ, ‖reflectedRaw v q.1 q.2 z.1 z.2 σ‖ ^ 2 := by
        simp only [G, reflectedRaw, QG.Boson.mateSector, Complex.norm_conj]

/-- Reflect all momenta at the same hard energy and retain all internal labels. -/
def input {a : Cell} {c : Constants} {first N : ℕ} (v : State a c first N) :
    State a.mate c first N := ofAdmissible (reflected_admissible v)

theorem input_raw {a : Cell} {c : Constants} {first N : ℕ} (v : State a c first N)
    (n : ℕ) (i : Internal) (σ : Spins n) :
    (fun z : Base × Shell n => raw (input v) n i z.1 z.2 σ) =ᵐ[volume]
      fun z => conj (raw v n i (z.1.1, -z.1.2) (-z.2) σ) :=
  ofAdmissible_raw (reflected_admissible v) n i σ

open private literalFibre_read from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellCoefficients

/-- The mate coefficient law for the actual canonical fibre representatives. -/
theorem coefficient {a : Cell} {c : Constants} {first N : ℕ} (x : Realized c) (hN : 0 < N)
    (v : State a c first N) (n : ℕ) (i : Internal) :
    ∀ᵐ z : Base ∂volume, ∀ᵐ k : Shell n ∂volume, ∀ σ,
      let A := MovingCellSections.product (a := a) (first := first) x hN
      let B := MovingCellSections.product (a := a.mate) (first := first) x hN
      B.coefficient n (B.fibre (input v) z.1 (-z.2)) i (-k) σ =
        conj (A.coefficient n (A.fibre v z.1 z.2) i k σ) := by
  let A := MovingCellSections.product (a := a) (first := first) x hN
  let B := MovingCellSections.product (a := a.mate) (first := first) x hN
  have h (σ : Spins n) : ∀ᵐ zk : Base × Shell n ∂volume,
      B.coefficient n (B.fibre (input v) zk.1.1 (-zk.1.2)) i (-zk.2) σ =
        conj (A.coefficient n (A.fibre v zk.1.1 zk.1.2) i zk.2 σ) := by
    have ha := literalFibre_read (MovingCellSections.sections x hN) v n i σ
    have hb := literalFibre_read (MovingCellSections.sections x hN) (input v) n i σ
    have hr := (jointOpposite n).quasiMeasurePreserving.ae ((hb.trans (input_raw v n i σ)))
    filter_upwards [ha, hr] with zk h₁ h₂
    change B.coefficient n (B.fibre (input v) zk.1.1 (-zk.1.2)) i (-zk.2) σ =
      conj (raw v n i (zk.1.1, -(-zk.1.2)) (-(-zk.2)) σ) at h₂
    change A.coefficient n (A.fibre v zk.1.1 zk.1.2) i zk.2 σ =
      raw v n i zk.1 zk.2 σ at h₁
    rw [neg_neg, neg_neg] at h₂
    exact h₂.trans (congrArg (starRingEnd ℂ) h₁.symm)
  have h' : (fun zk : Base × Shell n => fun σ =>
      B.coefficient n (B.fibre (input v) zk.1.1 (-zk.1.2)) i (-zk.2) σ) =ᵐ[volume]
      fun zk σ => conj (A.coefficient n (A.fibre v zk.1.1 zk.1.2) i zk.2 σ) :=
    (ae_all_iff.mpr h).mono fun _ hk => funext hk
  exact (Measure.ae_ae_eq_curry_of_prod h').mono fun z hz =>
    hz.mono fun k hk σ => congrFun hk σ

open private coefficient_allowed travellingWave_ae from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellInternal
open MovingShellRepresentative (shellRepresentatives)

/-- The reflected Bochner section applies the physical Fock mate independently
at each allowed multiplicity label. -/
theorem curry_input {a : Cell} {c : Constants} {first N : ℕ} (x : Realized c) (hN : 0 < N)
    (v : State a c first N) :
    ∀ᵐ z : Base ∂volume, ∀ i : MovingCellInternal.Allowed N,
      MovingCellSections.curry x (input v) (opposite z) i =
        x.θ.boundary.symmetry.mate (MovingCellSections.curry x v z i) := by
  let A := MovingCellSections.product (a := a) (first := first) x hN
  let B := MovingCellSections.product (a := a.mate) (first := first) x hN
  let T := x.θ.boundary.symmetry
  have hc : ∀ᵐ z : Base ∂volume, ∀ (n : ℕ) (i : MovingCellInternal.Allowed N),
      ∀ᵐ k : Shell n ∂volume, ∀ σ,
        B.coefficient n (B.fibre (input v) z.1 (-z.2)) i.val (-k) σ =
          conj (A.coefficient n (A.fibre v z.1 z.2) i.val k σ) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => coefficient x hN v n i.val
  have ha := MovingSectionSupport.product_fibre_ae x hN v
  have hb := opposite_measure.quasiMeasurePreserving.ae (MovingSectionSupport.product_fibre_ae x hN (input v))
  filter_upwards [hc, ha, hb] with z hz hA hB i
  apply (RowTableSpectrum.sectors x).ext
  intro n
  change x.F.wave n (MovingCellSections.curry x (input v) (opposite z) i) =ᵐ[volume]
    x.F.wave n (T.mate (MovingCellSections.curry x v z i))
  let left := MovingCellSections.curry x (input v) (opposite z)
  let right := MovingCellSections.curry x v z
  have hh := hz n i
  change B.fibre (input v) z.1 (-z.2) = left at hB
  change A.fibre v z.1 z.2 = right at hA
  rw [hA, hB] at hh
  have hh' : ∀ᵐ k : Shell n ∂volume, ∀ σ,
      MovingCellInternal.coefficient x shellRepresentatives N n left i.val (-k) σ =
        conj (MovingCellInternal.coefficient x shellRepresentatives N n right i.val k σ) := hh
  rw [coefficient_allowed x shellRepresentatives (n := n) left i,
    coefficient_allowed x shellRepresentatives (n := n) right i] at hh'
  have hl := (shellNeg n).quasiMeasurePreserving.ae
    (travellingWave_ae x shellRepresentatives n (left i))
  have hr := travellingWave_ae x shellRepresentatives n (right i)
  have hm := (shellNeg n).quasiMeasurePreserving.ae (vacancyFock_wave_mate x.F T (right i) n)
  have he : ∀ᵐ k : Shell n ∂volume, x.F.wave n (left i) (-k) = x.F.wave n (T.mate (right i)) (-k) := by
    filter_upwards [hh', hl, hr, hm] with k hk hL hR hM
    funext σ
    simp only [← congrFun hL σ, congrFun hM σ, QG.Boson.mateSector, neg_neg]
    exact (hk σ).trans (congrArg (starRingEnd ℂ) (congrFun hR σ))
  filter_upwards [(shellNeg n).quasiMeasurePreserving.ae he] with k hk
  simpa only [neg_neg] using hk

end QG.Scalar.Binding.MovingCellMate
