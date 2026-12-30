import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularInput

/-! The normalized labelled annular restriction on the original Fock space. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

set_option maxHeartbeats 280000

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
variable {V : Set Space3} (hV : MeasurableSet V) (p q : ℕ)

private theorem trialAnnularInput_ae_all (v : H.E) :
    ∀ᵐ z ∂trialAnnularMeasure V p q, ∀ i,
      trialAnnularInput (V := V) (F.valid (p+q) v) z i = trialAnnularRestrict (F.wave (p+q) v) z i :=
  ae_all_iff.mpr (trialAnnularInput_ae_eq (V := V) (F.valid (p+q) v))

include hV in
private theorem ae_trialAnnularAppend {s : Shell (p+q) → Prop}
    (h : ∀ᵐ k ∂volume, s k) :
    ∀ᵐ z ∂trialAnnularMeasure V p q, s (Fin.append z.1 z.2) := by
  have h' := (trialAnnularAppend_measurePreserving hV p q).quasiMeasurePreserving.ae
    (h.filter_mono (ae_mono (Measure.restrict_le_self (μ := (volume : Measure (Shell (p+q))))
      (s := trialActivePattern V (trialAnnularPattern p q)))))
  simpa only [Function.comp_apply, trialAnnularAppend_apply, trialAnnularMeasure] using h'

private def trialAnnularFockLinear :
    H.E →ₗ[ℂ] Lp (EuclideanSpace ℂ (Spins p × Spins q)) 2 (trialAnnularMeasure V p q) where
  toFun v := trialAnnularInput (V := V) (F.valid (p+q) v)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [trialAnnularInput_ae_all (V := V) F p q (u+v),
      trialAnnularInput_ae_all (V := V) F p q u, trialAnnularInput_ae_all (V := V) F p q v,
      Lp.coeFn_add (trialAnnularInput (V := V) (F.valid (p+q) u)) (trialAnnularInput (V := V) (F.valid (p+q) v)),
      ae_trialAnnularAppend hV p q ((fockSectorCoordinates F).wave_add (p+q) u v)]
      with z huv hu hv hadd hw
    ext i
    change trialAnnularInput (V := V) (F.valid (p+q) (u+v)) z i =
      (trialAnnularInput (V := V) (F.valid (p+q) u) + trialAnnularInput (V := V) (F.valid (p+q) v)) z i
    rw [huv i, hadd, Pi.add_apply, PiLp.add_apply, hu i, hv i]
    change F.wave (p+q) (u+v) (Fin.append z.1 z.2) =
      (F.wave (p+q) u + F.wave (p+q) v) (Fin.append z.1 z.2) at hw
    simp only [trialAnnularRestrict, hw, Pi.add_apply, mul_add]
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [trialAnnularInput_ae_all (V := V) F p q (a • v),
      trialAnnularInput_ae_all (V := V) F p q v,
      Lp.coeFn_smul a (trialAnnularInput (V := V) (F.valid (p+q) v)),
      ae_trialAnnularAppend hV p q ((fockSectorCoordinates F).wave_smul (p+q) a v)]
      with z hav hv hsmul hw
    ext i
    change trialAnnularInput (V := V) (F.valid (p+q) (a • v)) z i =
      ((RingHom.id ℂ) a • trialAnnularInput (V := V) (F.valid (p+q) v)) z i
    rw [RingHom.id_apply, hav i, hsmul, Pi.smul_apply, PiLp.smul_apply, hv i]
    change F.wave (p+q) (a • v) (Fin.append z.1 z.2) =
      (a • F.wave (p+q) v) (Fin.append z.1 z.2) at hw
    simp only [trialAnnularRestrict, hw, Pi.smul_apply, smul_eq_mul]
    ac_rfl

include hV in
private theorem trialAnnularFockLinear_norm_le (v : H.E) :
    ‖trialAnnularFockLinear F hV p q v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖trialAnnularInput (V := V) (F.valid (p+q) v)‖ ^ 2 ≤ ‖v‖ ^ 2
  rw [trialAnnularInput_norm_sq hV, ← (fock_sector_diagonal_hasSum F v).tsum_eq]
  let : IsFiniteMeasure (Boson.sectorMass (F.wave (p+q) v)) := Boson.sectorMass_finite (F.valid _ v)
  calc
    _ ≤ (Boson.sectorMass (F.wave (p+q) v)).real univ :=
      measureReal_mono (subset_univ _) (measure_ne_top _ _)
    _ = (sectorInner (F.wave (p+q) v) (F.wave (p+q) v)).re := Boson.sectorMass_univ (F.valid _ v)
    _ ≤ _ := (fock_sector_diagonal_hasSum F v).summable.le_tsum _ (fun n _ => sectorInner_diag_nonneg _)

/-- Restrict the physical Fock wave to the normalized labelled annular product. -/
def trialAnnularFockLabelledInput :
    H.E →L[ℂ] Lp (EuclideanSpace ℂ (Spins p × Spins q)) 2 (trialAnnularMeasure V p q) :=
  let f := trialAnnularFockLinear F hV p q
  f.mkContinuous 1 (by
    intro v
    rw [one_mul]
    exact trialAnnularFockLinear_norm_le F hV p q v)

theorem trialAnnularFockLabelledInput_apply (v : H.E) :
    trialAnnularFockLabelledInput F hV p q v = trialAnnularInput (V := V) (F.valid (p+q) v) := by
  rw [trialAnnularFockLabelledInput, LinearMap.mkContinuous_apply]
  rfl

theorem trialAnnularFockLabelledInput_norm_sq (v : H.E) :
    ‖trialAnnularFockLabelledInput F hV p q v‖ ^ 2 =
      (Boson.sectorMass (F.wave (p+q) v)).real (trialActiveCountEvent V (p+q) p) := by
  rw [trialAnnularFockLabelledInput_apply, trialAnnularInput_norm_sq hV]

theorem trialAnnularFockLabelledInput_norm_le :
    ‖trialAnnularFockLabelledInput F hV p q‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, trialAnnularFockLabelledInput_apply]
  exact trialAnnularFockLinear_norm_le F hV p q v

end QG.Scalar.Scattering
