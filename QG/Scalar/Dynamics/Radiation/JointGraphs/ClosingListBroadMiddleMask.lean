import QG.Scalar.Integration.Splitting.RegisteredSubtractionMiddle
import QG.Scalar.Integration.LocalTests.RegisteredVisibleGuard
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadColumns

/-! The physical middle guard preserves selected columns at fixed band count. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle band)
open Scattering.RadialRegistration (base)
open private broad_signed_columns from QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadColumns
open private hit_sum_append hit_frequency_ae_ne from QG.Scalar.Laboratory.Newton.Probes.NewtonHitEvents
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private radialDyad_strictMono from QG.Scalar.Integration.Operations.DyadicStageSelection
open private outerVisibleCarrierObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {ι : Type} {U V : Set Space3} {n k : ℕ} {hV : MeasurableSet V}
    {X : ι → Op completedHilbert}

/-- A finite sum of bounded selected columns preserves the same band count. -/
theorem BroadColumns.sum {α : Type} (s : Finset α) (A : α → ι → Op completedHilbert)
    (h : ∀ a ∈ s, BroadColumns U hV n k (A a)) :
    BroadColumns U hV n k (fun i => ∑ a ∈ s, A a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨1, one_pos, fun _ => by rw [norm_zero]; exact zero_le_one⟩,
      fun _ => mul_zero _, NewtonHitUniform.zero⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- The endpoints of a physical closed energy interval may vary independently. -/
theorem BroadColumns.energyInterval (hX : BroadColumns U hV n k X) (hU : U ⊆ V)
    (c : Constants) (a b : ι → ℝ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    BroadColumns U hV n k (fun i => E.P (Icc (a i) (b i)) * X i) := by
  intro E
  have hFactor (i : ι) : E.P (Icc (a i) (b i)) = E.P (Iic (b i)) * E.P (Ici (a i)) := by
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Ici]
    congr 1
    ext e
    simp only [mem_Icc, mem_inter_iff, mem_Iic, mem_Ici, and_comm]
  have hLower (d : ℝ) : E.P (Iic d) =
      ((newtonHitSignedEnergy c 1).spectral completedSectors).P (Iic d) :=
    newton_hit_energy_lower_ray c d
  have hUpper (d : ℝ) : E.P (Ici d) =
      ((newtonHitSignedEnergy c (-1)).spectral completedSectors).P (Iic (-d)) :=
    newton_hit_energy_upper_ray c d
  simp only [hFactor, mul_assoc, hLower, hUpper]
  exact broad_signed_columns
    (broad_signed_columns hX hU c (σ := -1) (by norm_num) (fun i => -a i)) hU c one_ne_zero b

private theorem broad_middle_square {c : Constants} {j : ℕ}
    (hX : BroadColumns U (nearBand_measurable c j) n k X)
    (hU : U ⊆ nearBand c j) (p : ℝ) :
    BroadColumns U (nearBand_measurable c j) n k (fun i =>
      ((smallSquareObservable c (r j)).spectral completedSectors).P (Ioi p) * X i) := by
  let A := smallSquareObservable c (r j)
  let f (q : Space3) := if frequency c q ≤ (Real.sqrt (r j))⁻¹ then frequency c q ^ 2 else 0
  have hm : Measurable (frequency c) := measurable_const.mul continuous_norm.measurable
  have hf : Measurable f := (hm.pow_const 2).ite (measurableSet_le hm measurable_const) measurable_const
  have hAdd : ∀ m (u : Shell 1) (v : Shell m),
      A.value (1+m) (Fin.append u v) = f (u 0) + A.value m v := hit_sum_append f
  have hLevel (s : ℝ) : ∀ᵐ q ∂volume, q ∈ U → f q ≠ s := by
    filter_upwards [hit_frequency_ae_ne c (Real.sqrt s)] with q hNe hq hEq
    have hBound : frequency c q ≤ (Real.sqrt (r j))⁻¹ := (hU hq).2
    have hSq : frequency c q ^ 2 = s := by simpa only [f, ite_eq_left hBound] using hEq
    have hPos : 0 ≤ frequency c q := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    exact hNe (by rw [← hSq, Real.sqrt_sq hPos])
  have hLow := hX.ray hU A f hf hAdd (Or.inr hLevel) (fun _ => p)
  have hCompl : (A.spectral completedSectors).P (Ioi p) =
      1 - (A.spectral completedSectors).P (Iic p) := by
    apply ContinuousLinearMap.ext
    intro v
    have h := outer_projection_compl (A.spectral completedSectors) (measurableSet_Iic (a := p)) v
    rw [compl_Iic] at h
    change (A.spectral completedSectors).P (Ioi p) v =
      v - (A.spectral completedSectors).P (Iic p) v
    exact eq_sub_of_add_eq ((add_comm _ _).trans h)
  change BroadColumns U (nearBand_measurable c j) n k
    (fun i => (A.spectral completedSectors).P (Ioi p) * X i)
  simpa only [hCompl, sub_mul, one_mul] using hX.sub hLow

private theorem broad_middle_dyads {j t : ℕ} (ht : t ∈ Finset.Icc (j-7) (j+4)) :
    r j / 128 ≤ r t ∧ r t ≤ 16 * r j := by
  have ⟨hl, hr⟩ := Finset.mem_Icc.mp ht
  constructor
  · apply (div_le_iff₀ (by norm_num : (0:ℝ) < 128)).mpr
    have h := radialDyad_strictMono.monotone (show j ≤ t+7 by omega)
    simpa only [r, pow_add, show (2:ℝ)^7 = 128 by norm_num] using h
  · have h := radialDyad_strictMono.monotone hr
    simpa only [r, pow_add, show (2:ℝ)^4 = 16 by norm_num, mul_comm] using h

/-- On the selected dyads the middle guard factors through the strict
small-square test and the original closed energy interval. -/
theorem broad_middle_factor (c : Constants) (visible j : ℕ) (stage : ℕ → ℕ)
    (hSelect : ∀ v, let z := middle c visible stage j v;
      ∑ t ∈ Finset.Icc (j-7) (j+4), outerVisibleCarrierProjection completedSectors c visible t stage z = z) :
    let E : Spectrum completedHilbert := (base c).F.energy
    middle c visible stage j =
      E.P (band c j) *
        ((smallSquareObservable c (r j)).spectral completedSectors).P
          (Ioi ((stage j : ℝ)^(-3/4 : ℝ))) *
        ∑ t ∈ Finset.Icc (j-7) (j+4), outerVisibleCarrierProjection completedSectors c visible t stage := by
  intro E
  let I := Finset.Icc (j-7) (j+4)
  let p : ℝ := (stage j : ℝ)^(-3/4 : ℝ)
  let P := E.P (band c j)
  let S := ((smallSquareObservable c (r j)).spectral completedSectors).P (Ioi p)
  let A := outerSubtractionObservable c visible (r j) p
  let G := (A.spectral completedSectors).P {1}
  let C (t : ℕ) := outerVisibleCarrierProjection completedSectors c visible t stage
  let M := middle c visible stage j
  have hBand : MeasurableSet (band c j) := measurableSet_Icc
  have hSupport : (∑ t ∈ I, C t) * M = M := by
    apply ContinuousLinearMap.ext
    intro v
    simpa only [mul_apply_eq_comp, sum_apply, I, C, M] using hSelect v
  have hComm (t : ℕ) : Commute M (C t) :=
    (show Commute G (C t) from shell_commute completedSectors A
      (outerVisibleCarrierObservable c visible t stage) (measurableSet_singleton 1)
      (measurableSet_singleton 1)).mul_left (show Commute P (C t) from
        (visible_energy_cut c visible t stage hBand).symm)
  have hEnergy : Commute S P := by
    change Commute S ((base c).F.energy.P (band c j))
    rw [(base c).F.totalEnergy _ hBand]
    exact shell_commute completedSectors (smallSquareObservable c (r j))
      (ShellObservable.charge c.hbar) measurableSet_Ioi (measurable_fst hBand)
  have hEach (t : ℕ) (ht : t ∈ I) : M * C t = (P*S) * C t := by
    apply ContinuousLinearMap.ext
    intro v
    let D := (outerVisibleCarrierObservable c visible t stage).spectral completedSectors
    have hFix : C t (C t v) = C t v := by
      change (D.P {1} * D.P {1}) v = D.P {1} v
      rw [← D.inter _ _ (measurableSet_singleton 1) (measurableSet_singleton 1), inter_self]
    have h := visible_guard_square c visible t stage j (broad_middle_dyads ht) p
      (indBB hBand) (C t v) hFix
    dsimp only at h
    rw [boundedInd _ hBand] at h
    change G (P (C t v)) = S (P (C t v)) at h
    change G (P (C t v)) = (P*S) (C t v)
    exact h.trans (DFunLike.congr_fun hEnergy.eq _)
  change M = (P*S) * ∑ t ∈ I, C t
  calc
    M = (∑ t ∈ I, C t) * M := hSupport.symm
    _ = M * (∑ t ∈ I, C t) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => (hComm t).symm.eq
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl hEach

/-- The original middle projection preserves the occupation estimate at
the near-band count whenever the finite visible selection covers it. -/
theorem BroadColumns.middle {c : Constants} {j n k : ℕ}
    (hX : BroadColumns U (nearBand_measurable c j) n k X) (hU : U ⊆ nearBand c j)
    (visible : ℕ) (stage : ℕ → ℕ)
    (hI : ∀ t ∈ Finset.Icc (j-7) (j+4), (r j)^3 ≤ (r t)^4)
    (hSelect : ∀ v, let z := middle c visible stage j v;
      ∑ t ∈ Finset.Icc (j-7) (j+4), outerVisibleCarrierProjection completedSectors c visible t stage z = z) :
    BroadColumns U (nearBand_measurable c j) n k (fun i => middle c visible stage j * X i) := by
  let I := Finset.Icc (j-7) (j+4)
  let C (t : ℕ) := outerVisibleCarrierProjection completedSectors c visible t stage
  have hSum : BroadColumns U (nearBand_measurable c j) n k
      (fun i => (∑ t ∈ I, C t) * X i) := by
    simp only [Finset.sum_mul]
    apply BroadColumns.sum I
    intro t ht
    apply hX.visible hU c visible t stage
    intro q hq
    have hInv : (r t ^ 4)⁻¹ ≤ (r j ^ 3)⁻¹ :=
      (inv_le_inv₀ (pow_pos (radialDyad_pos t) _) (pow_pos (radialDyad_pos j) _)).mpr (hI t ht)
    exact hInv.trans (hU hq).1
  have hSq := broad_middle_square hSum hU ((stage j : ℝ)^(-3/4 : ℝ))
  have h := hSq.energyInterval hU c (fun _ => c.mass * (r j / 16)) (fun _ => c.mass * (16*r j))
  rw [broad_middle_factor c visible j stage hSelect]
  simpa only [mul_assoc, QG.Scalar.Integration.RegisteredSubtraction.band, I, C] using h

end QG.Scalar.Dynamics.Radiation
