import QG.Scalar.Laboratory.Dials.DialPacketDensity
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry

/-! Physical conjugate reflection preserves finite packets and their number cutoff. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson QG.Scalar.Binding
open private dial_wave_count_iff from QG.Scalar.Laboratory.Dials.DialPacketDensity

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem mateRep_support {n : ℕ} (f : Sector n) :
    tsupport (mateSector f) ⊆ (Neg.neg : Shell n → Shell n) '' tsupport f := by
  have he : (Neg.neg : Shell n → Shell n) '' tsupport f =
      (Neg.neg : Shell n → Shell n) ⁻¹' tsupport f := by
    ext k
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa only [mem_preimage, neg_neg] using hp
    · intro hk
      exact ⟨-k, hk, neg_neg k⟩
  rw [he]
  apply closure_minimal _ ((isClosed_tsupport f).preimage continuous_neg)
  intro k hk
  by_contra hz
  apply hk
  funext a
  rw [mateSector, image_eq_zero_of_notMem_tsupport hz, Pi.zero_apply, map_zero]

/-- The actual Fock mate preserves any sharp particle-number cutoff. -/
theorem numberCutoff_mate {v : x.H.E} {N : ℕ}
    (hN : x.F.number.P (Iic (N : ℝ)) v = v) :
    x.F.number.P (Iic (N : ℝ)) (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate v := by
  apply (dial_wave_count_iff x _ _).mpr
  intro n hn
  exact (vacancyFock_wave_mate x.F x.θ.boundary.symmetry v n).trans
    ((mateSector_congr ((dial_wave_count_iff x _ _).mp hN n hn)).trans
      (Eventually.of_forall fun k => funext fun a => by simp [mateSector]))

/-- Reflection preserves all the compact smooth finite-packet representatives. -/
theorem finitePacket_mate {v : x.H.E} (hv : finitePacket x v) :
    finitePacket x (x.θ.boundary.symmetry.mate v) := by
  obtain ⟨N, hN, hRows⟩ := hv
  refine ⟨N, numberCutoff_mate hN, fun n => ?_⟩
  obtain ⟨f, hf, hfs, hfc, hfa⟩ := hRows n
  refine ⟨mateSector f, (vacancyFock_wave_mate x.F x.θ.boundary.symmetry v n).trans
    (mateSector_congr hf), ?_, ?_, ?_⟩
  · intro a m
    have h := Complex.conjCLE.contDiff.comp ((hfs a m).comp contDiff_neg)
    simpa only [Function.comp_def, Complex.conjCLE_apply, mateSector] using h
  · exact (hfc.image continuous_neg).of_isClosed_subset (isClosed_tsupport _) (mateRep_support f)
  · intro k hk i
    obtain ⟨p, hp, rfl⟩ := mateRep_support f hk
    simpa only [Pi.neg_apply, norm_neg] using hfa p hp i

end QG.Scalar.Measurements.Laboratory
