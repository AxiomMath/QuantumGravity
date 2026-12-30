import QG.Scalar.Scattering.Products.ResidueInverse
import QG.Scalar.Scattering.Products.PoleSpace

/-! Bounded operators prescribed on physical one-particle amplitudes. -/

noncomputable section
open Filter MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private single_wave_others from QG.Scalar.Scattering.Products.SingleRange
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

variable {c : Constants} {x : Realized c} (p : Packets x)

theorem single_linear {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (a : ℂ) :
    p.single (a • g + h) = a • p.single g + p.single h := by
  apply wave_extensionality x.F
  intro n
  let S := fockSectorCoordinates x.F
  have hWave : x.F.wave n (a • p.single g + p.single h) =ᵐ[volume]
      a • x.F.wave n (p.single g) + x.F.wave n (p.single h) :=
    (S.wave_add n _ _).trans ((S.wave_smul n a (p.single g)).add EventuallyEq.rfl)
  have hValid := amplitude_add (amplitude_smul a hg) hh
  by_cases hn : n = 1
  · subst n
    exact (single_wave p hValid).trans
      (hWave.trans (((single_wave p hg).const_smul a).add (single_wave p hh))).symm
  · have hZero : x.F.wave n (a • p.single g + p.single h) =ᵐ[volume] 0 := by
      simpa only [smul_zero, add_zero] using hWave.trans
        (((single_wave_others p hg n hn).const_smul a).add (single_wave_others p hh n hn))
    exact (single_wave_others p hValid n hn).trans hZero.symm

private theorem single_zero : p.single (0 : Amp) = 0 :=
  norm_eq_zero.mp ((single_norm p zero_amplitude).trans normAmp_zero)

theorem single_smul {g : Amp} (hg : Amplitude g) (a : ℂ) :
    p.single (a • g) = a • p.single g := by
  simpa only [single_zero p, add_zero] using single_linear p hg zero_amplitude a

private theorem countOne_idempotent (x : Realized c) :
    x.F.number.P {1} * x.F.number.P {1} = x.F.number.P {1} := by
  rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]

/-- Extend an amplitude prescription by zero on the orthogonal complement of count one. -/
theorem exists_singleOperator (d : Amp → x.H.E)
    (hl : ∀ g h, Amplitude g → Amplitude h → ∀ a : ℂ, d (a • g + h) = a • d g + d h)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ g, Amplitude g → ‖d g‖ ≤ C * normAmp g) :
    ∃ T : Op x.H, ‖T‖ ≤ C ∧ (∀ g, Amplitude g → T (p.single g) = d g) ∧
      ∀ v, T (x.F.number.P {1} v) = T v := by
  have hZero : d 0 = 0 := norm_eq_zero.mp (le_antisymm
    (by simpa only [normAmp_zero, mul_zero] using hb 0 zero_amplitude) (norm_nonneg _))
  have hCongr {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (he : p.single g = p.single h) :
      d g = d h := by
    have hSub : d (g - h) = d g - d h := by
      simpa only [neg_one_smul, sub_eq_neg_add] using hl h g hh hg (-1)
    have h := hb (g - h) (amplitude_sub hg hh)
    rw [hSub, ← single_norm p (amplitude_sub hg hh), single_sub p hg hh, he,
      sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  let P := x.F.number.P {1}
  have hPP (v : x.H.E) : P (P v) = P v := DFunLike.congr_fun (countOne_idempotent x) v
  have hRange (v : x.H.E) : ∃ g, Amplitude g ∧ P v = p.single g :=
    (single_range p (P v)).mp (hPP v)
  let D (v : x.H.E) : x.H.E := d (hRange v).choose
  have hD (v : x.H.E) {g : Amp} (hg : Amplitude g) (he : P v = p.single g) : D v = d g :=
    hCongr (hRange v).choose_spec.1 hg ((hRange v).choose_spec.2.symm.trans he)
  have hDZero : D 0 = 0 := by
    rw [hD 0 zero_amplitude (by rw [map_zero, single_zero p]), hZero]
  have hLinear (u v : x.H.E) (a : ℂ) : D (a • u + v) = a • D u + D v := by
    obtain ⟨g, hg, hu⟩ := hRange u
    obtain ⟨h, hh, hv⟩ := hRange v
    have he : P (a • u + v) = p.single (a • g + h) := by
      rw [map_add, map_smul, hu, hv, single_linear p hg hh]
    rw [hD _ (amplitude_add (amplitude_smul a hg) hh) he, hl g h hg hh a, hD u hg hu, hD v hh hv]
  let L : x.H.E →ₗ[ℂ] x.H.E :=
    { toFun := D
      map_add' := fun u v => by simpa only [one_smul] using hLinear u v 1
      map_smul' := fun a u => by simpa only [add_zero, hDZero, RingHom.id_apply] using hLinear u 0 a }
  have hProj : IsStarProjection P :=
    ⟨countOne_idempotent x, x.F.number.symm _ (measurableSet_singleton _)⟩
  have hBound (v : x.H.E) : ‖L v‖ ≤ C * ‖v‖ := by
    obtain ⟨g, hg, he⟩ := hRange v
    change ‖D v‖ ≤ _
    rw [hD v hg he]
    refine (hb g hg).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [← single_norm p hg, ← he]
    simpa only [one_mul] using P.le_of_opNorm_le (hProj.norm_le _) v
  refine ⟨L.mkContinuous C hBound, L.mkContinuous_norm_le hc hBound, ?_, ?_⟩
  · intro g hg
    change D (p.single g) = d g
    exact hD _ hg ((single_range p _).mpr ⟨g, hg, rfl⟩)
  · intro v
    change D (P v) = D v
    obtain ⟨g, hg, he⟩ := hRange v
    exact (hD _ hg ((hPP v).trans he)).trans (hD v hg he).symm

theorem singleOperator_spatial (T : Op x.H) (hT : ∀ v, T (x.F.number.P {1} v) = T v)
    (ht : ∀ y g, Amplitude g →
      T (freeTranslation x (0,y) (p.single g)) = freeTranslation x (0,y) (T (p.single g))) :
    ∀ y v, T (freeTranslation x (0,y) v) = freeTranslation x (0,y) (T v) := by
  intro y v
  let P := x.F.number.P {1}
  let U := freeTranslation x (0,y)
  have hComm : P (U v) = U (P v) := by
    have hmeas : MeasurableSet {q : Four | 0 < q.1 ∧ q.1 = ‖q.2‖} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_eq_fun measurable_fst measurable_snd.norm)
    dsimp only [P, U, freeTranslation]
    rw [← free_pole_eq_count x, ← boundedInd _ hmeas,
      boundedMul _ (indBB hmeas) (charBB _ _), boundedMul _ (charBB _ _) (indBB hmeas), mul_comm]
  have hPP : P (P v) = P v := DFunLike.congr_fun (countOne_idempotent x) v
  obtain ⟨g, hg, he⟩ := (single_range p (P v)).mp hPP
  change T (U v) = U (T v)
  calc
    _ = T (P (U v)) := (hT _).symm
    _ = T (U (p.single g)) := by rw [hComm, he]
    _ = U (T (p.single g)) := ht y g hg
    _ = _ := by rw [← he, hT]

end QG.Scalar.Scattering
