import QG.Scalar.BlackHoles.Records.Outgoing.HousingOpeningRemainder
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningColumnComparison

/-! Opening occupations on the ordinary high housing factor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Boson Recognition Witness
open QG.Canonical.CompactModes QG.Canonical.RelayBank QG.Scalar.Fields
open private housingSectors housingFrequencyBand_measurable from
  QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private axisOccupation_injective occupationCoefficient_axis
  occupationCoefficient_axis_zero installed_coherent_axis from
  QG.Scalar.BlackHoles.Records.OpticalTransport.CompactOccupationWaves
open private housingSectors_expVec from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit

private theorem opening_expVec_congr {c : Constants} {x : Realized c} {a b : Amp}
    (ha : Amplitude a) (hb : Amplitude b) (h : a =ᵐ[volume] b) :
    x.F.expVec a = x.F.expVec b := by
  rw [← housingSectors_expVec x ha, ← housingSectors_expVec x hb]
  exact (housingSectors x).expVec_congr ha hb h

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
  {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {H : Harmonics}
  {v : t.Port} {q y δ : ℝ}

private theorem pure_occupation_band {w : x.H.E} {n : ℕ} {a : Amp}
    (hz : ∀ m, m ≠ n → x.F.wave m w =ᵐ[volume] 0)
    (hw : x.F.wave n w =ᵐ[volume] productSector (fun _ : Fin n => a))
    (ha : ∀ᵐ k : Space3 ∂volume, 3 * bandwidth R < frequency c k → a k = 0) :
    ∀ m, ∀ᵐ k : Shell m ∂volume, (∃ i, 3 * bandwidth R < frequency c (k i)) →
      x.F.wave m w k = 0 := by
  intro m
  by_cases hm : m = n
  · subst m
    have hs (i : Fin n) :
        ∀ᵐ k : Shell n ∂volume, 3 * bandwidth R < frequency c (k i) → a (k i) = 0 :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) i).ae ha
    filter_upwards [hw, ae_all_iff.mpr hs] with k hk hs
    rintro ⟨i, hi⟩
    funext σ
    rw [hk]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by exact congrFun (hs i hi) (σ i))
  · filter_upwards [hz m hm] with k hk
    exact fun _ => hk

private theorem openingVacuum_occupation_band (A : Opening x H L v q y δ) (hR : 0 < R)
    (v₀ : A.frame.rem.E) (hv₀ : A.frame.V 0 v₀ = A.control.put x.F.o)
    (i : ↥d.list × Fin A.n) (n : ℕ) :
    ∀ m, ∀ᵐ k : Shell m ∂volume, (∃ j, 3 * bandwidth R < frequency c (k j)) →
      x.F.wave m (A.control.put.symm (A.frame.V (axisOccupation i n) v₀)) k = 0 :=
  pure_occupation_band (compactOccupation_axis_wave A.installed v₀ hv₀ i n).1
    (compactOccupation_axis_wave A.installed v₀ hv₀ i n).2 (opening_axis_housing_frequency A hR i)

/-- The ordinary low-frequency column of an opening occupation, extracted
from the installed vacuum and shared by all high housing vectors. -/
def housingOpeningLow (A : Opening x H L v q y δ) (hR : 0 < R)
    (v₀ : A.frame.rem.E) (hv₀ : A.frame.V 0 v₀ = A.control.put x.F.o)
    (i : ↥d.list × Fin A.n) (n : ℕ) : (housingLowFock x R).E :=
  ⟨A.control.put.symm (A.frame.V (axisOccupation i n) v₀),
    sharpOffBand_mem_of_wave (housingSectors x) (housingFrequencyBand_measurable R).compl
      (fun m => by
        filter_upwards [openingVacuum_occupation_band A hR v₀ hv₀ i n m] with k hk σ hσ j hj
        exact hσ (congrFun (hk ⟨j, lt_of_not_ge hj⟩) σ))⟩

/-- Pull a high housing vector back along the installed zero column. -/
def housingOpeningRemainder (A : Opening x H L v q y δ) :
    (housingHighFock x R).E →L[ℂ] A.frame.rem.E :=
  (A.frame.V 0).toContinuousLinearMap.adjoint.comp
    (A.control.put.toLinearIsometry.toContinuousLinearMap.comp
      (sharpOffBand (housingSectors x) (housingFrequencyBand (c := c) R)).subtypeL)

theorem housingOpeningRemainder_zero (A : Opening x H L v q y δ) (hR : 0 < R)
    (h : (housingHighFock x R).E) :
    A.frame.V 0 (housingOpeningRemainder A h) = A.control.put (h : x.H.E) := by
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := housingHighFock_opening_vacuum A hR h
  have he := congrArg A.control.put hr
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  change A.frame.V 0 ((A.frame.V 0).toContinuousLinearMap.adjoint
    (A.control.put (h : x.H.E))) = _
  rw [← he]
  congr 1
  exact DFunLike.congr_fun (LinearIsometry.adjoint_comp_self (A.frame.V 0)) r

private theorem openingOccupation_series {ι : Type} [Fintype ι]
    {C : Control x δ} {axes : ι → Amp} {U : Algebra x.H} {chart : Columns x.H (ι → ℕ)}
    (I : Installed C axes U chart) (r : chart.rem.E) (i : ι) (z : ℂ) :
    HasSum (fun n => (z ^ n / (Real.sqrt n.factorial : ℂ)) •
        C.put.symm (chart.V (axisOccupation i n) r))
      (Real.exp (‖z‖ ^ 2 / 2) • x.F.D (z • axes i)
        (C.put.symm (chart.V 0 r))) := by
  have hsum : (∑ j : ι, (Pi.single i z : ι → ℂ) j • axes j) = z • axes i := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_smul]
    · simp
  have hsq : (∑ j : ι, ‖(Pi.single i z : ι → ℂ) j‖ ^ 2) = ‖z‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hs := I.coherent (Pi.single i z) r
  dsimp only at hs
  rw [hsum, hsq] at hs
  have he := ((axisOccupation_injective i).hasSum_iff
    (fun a h => by rw [occupationCoefficient_axis_zero i z h, zero_smul])).mpr hs
  exact he.congr_fun fun n => by rw [Function.comp_apply, occupationCoefficient_axis]

private theorem opening_series_unique {u w : ℕ → x.H.E} {s : ℂ → x.H.E}
    (hu : ∀ z : ℂ, HasSum (fun n => (z ^ n / (Real.sqrt n.factorial : ℂ)) • u n)
      (s z))
    (hw : ∀ z : ℂ, HasSum (fun n => (z ^ n / (Real.sqrt n.factorial : ℂ)) • w n)
      (s z))
    (n : ℕ) : u n = w n := by
  apply ext_inner_left ℂ
  intro p
  let a (m : ℕ) := (Real.sqrt m.factorial : ℂ)⁻¹ * (⟪p, u m⟫_ℂ - ⟪p, w m⟫_ℂ)
  have hz (z : ℂ) : HasSum (fun m => a m * z ^ m) 0 := by
    have hs := (innerSL ℂ p).hasSum ((hu z).sub (hw z))
    rw [sub_self, map_zero] at hs
    refine hs.congr_fun fun m => ?_
    simp only [innerSL_apply_apply, inner_sub_right, inner_smul_right, a, div_eq_mul_inv]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (power_coeff_zero hz n)).resolve_left
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))))

/-- The same pulled-back high vector supplies the opening remainder at
every occupation, and the ordinary output is a physical frequency tensor. -/
theorem housingOpeningOccupation_pair (A : Opening x H L v q y δ) (hR : 0 < R)
    (v₀ : A.frame.rem.E) (hv₀ : A.frame.V 0 v₀ = A.control.put x.F.o)
    (i : ↥d.list × Fin A.n) (n : ℕ) (h : (housingHighFock x R).E) :
    A.control.put.symm (A.frame.V (axisOccupation i n) (housingOpeningRemainder A h)) =
      (housingFrequencySplit x R).pair h (housingOpeningLow A hR v₀ hv₀ i n) := by
  let low := housingOpeningLow A hR v₀ hv₀ i
  let T (n : ℕ) := A.control.put.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((A.frame.V (axisOccupation i n)).toContinuousLinearMap.comp (housingOpeningRemainder A))
  change T n h = pairWith (housingFrequencySplit x R) (low n) h
  apply DFunLike.congr_fun (onTotal (housingHighCoherent_total x R) ?_) h
  intro f
  let B := housingFrequencyBand (c := c) R
  let g := Bᶜ.indicator (f : Amp)
  have hg : Amplitude g := amplitude_offBand (housingFrequencyBand_measurable R) f.property
  let j := housingHighCoherent x R f
  have hj : (j : x.H.E) = x.F.expVec g := (housingFrequencySplit_coherent x R f f).1
  let P := (sharpOffBand (housingSectors x) Bᶜ).orthogonalProjectionOnto
  have hs (z : ℂ) :
      HasSum (fun m => (z ^ m / (Real.sqrt m.factorial : ℂ)) • T m j)
        (x.F.expVec (z • A.axis i + g)) := by
    have hf := amplitude_smul z (A.installed.orthogonal i i).1
    have hz : pairAmp (z • A.axis i) g = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [opening_axis_housing_frequency A hR i] with k hk
      by_cases hB : k ∈ B
      · have hgk : g k = 0 := indicator_of_notMem (notMem_compl_iff.mpr hB) _
        simp [hgk]
      · have hak := hk (lt_of_not_ge hB)
        simp [hak]
    have hpair : pairAmp (z • A.axis i) (z • A.axis i) = (‖z‖ ^ 2 : ℝ) := by
      rw [pair_smul_left, pair_smul_right, (A.installed.orthogonal i i).2, ite_eq_left rfl, mul_one]
      simpa only [Complex.ofReal_pow] using Complex.conj_mul' z
    have hcancel : ((‖z‖ ^ 2 / 2 : ℝ) : ℂ) + -((‖z‖ ^ 2 : ℝ) : ℂ) / 2 = 0 := by
      push_cast
      ring
    have hseries := openingOccupation_series A.installed (housingOpeningRemainder A j) i z
    rw [housingOpeningRemainder_zero A hR, LinearIsometryEquiv.symm_apply_apply, hj,
      x.F.ordinary _ _ hf hg, hpair, hz, sub_zero, ← Complex.coe_smul, Complex.ofReal_exp,
      smul_smul, ← Complex.exp_add, hcancel, Complex.exp_zero, one_smul] at hseries
    exact hseries
  let a (z : ℂ) : ValidAmp := ⟨z • A.axis i, amplitude_smul z (A.installed.orthogonal i i).1⟩
  have hmask (z : ℂ) : B.indicator (a z : Amp) =ᵐ[volume] (a z : Amp) := by
    filter_upwards [opening_axis_housing_frequency A hR i] with k hk
    by_cases hB : k ∈ B
    · exact indicator_of_mem hB _
    · rw [indicator_of_notMem hB]
      change 0 = z • A.axis i k
      rw [hk (lt_of_not_ge hB), smul_zero]
  have hvalid (z : ℂ) : Amplitude (B.indicator (a z : Amp)) := by
    simpa only [compl_compl] using
      amplitude_offBand (housingFrequencyBand_measurable (c := c) R).compl (a z).property
  have hlow (z : ℂ) : HasSum (fun m => (z ^ m / (Real.sqrt m.factorial : ℂ)) • low m)
      (housingLowCoherent x R (a z)) := by
    have he : (housingLowCoherent x R (a z) : x.H.E) = x.F.expVec (a z : Amp) :=
      (housingFrequencySplit_coherent x R f (a z)).2.1.trans
        (opening_expVec_congr (hvalid z) (a z).property (hmask z))
    have hp : P (x.F.expVec (a z : Amp)) = housingLowCoherent x R (a z) := by
      rw [← he]
      simp [P]
    have hi := P.hasSum (installed_coherent_axis A.installed v₀ hv₀ i z)
    change HasSum _ (P (x.F.expVec (a z : Amp))) at hi
    rw [hp] at hi
    refine hi.congr_fun fun m => ?_
    change (z ^ m / (Real.sqrt m.factorial : ℂ)) • low m =
      P ((z ^ m / (Real.sqrt m.factorial : ℂ)) • (low m : x.H.E))
    rw [map_smul]
    simp [P]
  have ht (z : ℂ) :
      HasSum (fun m => (z ^ m / (Real.sqrt m.factorial : ℂ)) •
        (housingFrequencySplit x R).pair j (low m)) (x.F.expVec (z • A.axis i + g)) := by
    have hi := (pairWith (swapLegs (housingFrequencySplit x R)) j).hasSum (hlow z)
    have he := (housingFrequencySplit_coherent x R f (a z)).2.2
    have hadd := opening_expVec_congr (x := x) (amplitude_add hg (hvalid z))
      (amplitude_add (a z).property hg)
      ((EventuallyEq.rfl.add (hmask z)).trans (ae_of_all _ fun k => add_comm _ _))
    change (housingFrequencySplit x R).pair j (housingLowCoherent x R (a z)) =
      x.F.expVec (g + B.indicator (a z : Amp)) at he
    simp only [map_smul] at hi
    exact (he.trans hadd) ▸ hi
  exact opening_series_unique hs ht n

end QG.Scalar.Records
