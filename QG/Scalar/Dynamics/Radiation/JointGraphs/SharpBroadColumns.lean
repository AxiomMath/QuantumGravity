import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadBandRay
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMasks

/-! Selected occupation estimates with an output count cut on a fixed band. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Spectral
open QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open private hit_lower_requirement from QG.Scalar.Laboratory.Newton.Probes.NewtonHitColumns
open private hit_signed_energy_event from QG.Scalar.Laboratory.Newton.Probes.NewtonHitBands
open private narrowSquare narrowSquare_borel from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {ι : Type} {U V : Set Space3} {hV : MeasurableSet V}
    {n m k l : ℕ} {X Y : ι → Op completedHilbert}

/-- The output has uniformly bounded count in `V` and can be uniformly
approximated by columns with more than `k` selected legs in `U`. -/
structure BroadColumns (U : Set Space3) {V : Set Space3} (hV : MeasurableSet V)
    (n k : ℕ) {ι : Type} (X : ι → Op completedHilbert) : Prop where
  bounded : ∃ B > (0 : ℝ), ∀ i, ‖X i‖ ≤ B
  count : ∀ i, broadBandQ hV n * X i = X i
  uniform : NewtonHitUniform U k X

private theorem broad_column_corner {P R : Op completedHilbert}
    (hP : IsStarProjection P) (hR : Commute R P) :
    P * R * P = R * P := by
  rw [hR.symm.eq, mul_assoc, hP.isIdempotentElem.eq]

private theorem broad_columns_transfer (hV : MeasurableSet V) (hU : U ⊆ V)
    {q : ℕ} {R : Op completedHilbert} (hR : NewtonHitSelected U q R) (n : ℕ)
    (hTotal : NewtonHitUniform U k (fun _ : ι => R * newtonHitQ n)) :
    NewtonHitUniform U k (fun _ : ι => R * broadBandQ hV n) := by
  have hRV := hR.mono hU
  intro ε hε
  filter_upwards [hTotal ε hε] with F hF i
  have h := broad_band_selected_norm hV
    (broad_selected_lift ScalarModel.BH.units hV hRV) ((F.selected k).mono hU) n
  rw [broad_column_corner (broad_band_project hV n) (hRV.band_count hV n),
    broad_column_corner (newtonHitQ_project n) (hR.count n)] at h
  exact h.trans (hF i)

theorem broad_columns (hV : MeasurableSet V) (hU : U ⊆ V)
    {R : Op completedHilbert} (hR : NewtonHitSelected U k R) (n : ℕ) :
    BroadColumns U hV n k (fun _ : ι => R * broadBandQ hV n) := by
  have hB := broad_band_project hV n
  have hComm := (hR.mono hU).band_count hV n
  refine ⟨⟨1,one_pos,fun _ => (norm_mul_le _ _).trans ?_⟩,fun _ => ?_,?_⟩
  · exact (mul_le_of_le_one_left (norm_nonneg _) hR.project.norm_le).trans hB.norm_le
  · rw [← mul_assoc]
    exact broad_column_corner hB hComm
  · exact broad_columns_transfer hV hU hR n (hR.uniform n)

namespace BroadColumns

theorem add (hX : BroadColumns U hV n k X) (hY : BroadColumns U hV n k Y) :
    BroadColumns U hV n k (fun i => X i + Y i) := by
  obtain ⟨A,hA,bX⟩ := hX.bounded
  obtain ⟨B,hB,bY⟩ := hY.bounded
  exact ⟨⟨A+B,add_pos hA hB,fun i => (norm_add_le _ _).trans (add_le_add (bX i) (bY i))⟩,
    fun i => by rw [mul_add,hX.count,hY.count], hX.uniform.add hY.uniform⟩

theorem sub (hX : BroadColumns U hV n k X) (hY : BroadColumns U hV n k Y) :
    BroadColumns U hV n k (fun i => X i - Y i) := by
  obtain ⟨A,hA,bX⟩ := hX.bounded
  obtain ⟨B,hB,bY⟩ := hY.bounded
  exact ⟨⟨A+B,add_pos hA hB,fun i => (norm_sub_le _ _).trans (add_le_add (bX i) (bY i))⟩,
    fun i => by rw [mul_sub,hX.count,hY.count], hX.uniform.sub hY.uniform⟩

/-- A bounded left multiplier preserves the column estimates if it supplies
the output count and the uniform estimate on each fixed selected projection. -/
theorem left (hX : BroadColumns U hV n k X) {B : ℝ} (hB : 0 < B)
    (bound : ∀ i, ‖Y i‖ ≤ B)
    (cut : ∀ i, broadBandQ hV m * (Y i * broadBandQ hV n) = Y i * broadBandQ hV n)
    (high : ∀ R, NewtonHitSelected U k R →
      NewtonHitUniform U l (fun i => Y i * (R * broadBandQ hV n))) :
    BroadColumns U hV m l (fun i => Y i * X i) := by
  obtain ⟨A,hA,bX⟩ := hX.bounded
  refine ⟨⟨B*A,mul_pos hB hA,fun i => (norm_mul_le _ _).trans
    (mul_le_mul (bound i) (bX i) (norm_nonneg _) hB.le)⟩, ?_, ?_⟩
  · intro i
    have eq := congrArg (fun Z => Z * X i) (cut i)
    simpa only [mul_assoc, hX.count] using eq
  apply NewtonHitUniform.approx
  intro ε hε
  obtain ⟨F,hF⟩ := (hX.uniform _ (div_pos hε hB)).exists
  refine ⟨_,(high _ (F.selected k)).mul_right hA bX,?_⟩
  intro i
  calc
    _ = ‖Y i * ((1 - F.high k) * X i)‖ := by
      simp only [mul_assoc, hX.count, sub_mul, one_mul, mul_sub]
    _ ≤ B * (ε/B) := (norm_mul_le _ _).trans
      (mul_le_mul (bound i) (hF i) (norm_nonneg _) hB.le)
    _ = ε := mul_div_cancel₀ _ hB.ne'

theorem fixed (hX : BroadColumns U hV n k X) (A : Op completedHilbert)
    (cut : broadBandQ hV m * (A * broadBandQ hV n) = A * broadBandQ hV n)
    (high : ∀ R, NewtonHitSelected U k R →
      NewtonHitUniform U l (fun _ : ι => A * (R * broadBandQ hV n))) :
    BroadColumns U hV m l (fun i => A * X i) :=
  hX.left (Y := fun _ => A) (B := ‖A‖+1) (by positivity)
    (fun _ => le_add_of_nonneg_right zero_le_one) (fun _ => cut) high

theorem lower (hX : BroadColumns U hV n (k+1) X) (hU : U ⊆ V) :
    BroadColumns U hV n k X := by
  have high (R) (hR : NewtonHitSelected U (k+1) R) :
      NewtonHitUniform U k (fun _ : ι => 1 * (R * broadBandQ hV n)) := by
    simp only [one_mul]
    exact broad_columns_transfer hV hU hR n (hit_lower_requirement hR n)
  simpa only [one_mul] using hX.fixed (m := n) 1
    (by rw [one_mul,(broad_band_project hV n).isIdempotentElem.eq]) high

/-- The threshold of an additive spectral ray may vary throughout the family. -/
theorem ray (hX : BroadColumns U hV n k X) (hU : U ⊆ V)
    (A : ShellObservable ℝ) (h : Space3 → ℝ) (hh : Measurable h)
    (hA : ∀ n (p : Shell 1) (q : Shell n), A.value (1+n) (Fin.append p q) = h (p 0) + A.value n q)
    (hP : (∃ a, ∀ p ∈ U, h p = a) ∨ ∀ t : ℝ, ∀ᵐ p ∂volume, p ∈ U → h p ≠ t)
    (a : ι → ℝ) : BroadColumns U hV n k (fun i => (A.spectral completedSectors).P (Iic (a i)) * X i) := by
  let E := A.spectral completedSectors
  refine hX.left (B := 1) one_pos (fun i => ?_) (fun i => ?_) (fun R hR => ?_)
  · let D := Iic (a i)
    have hD : MeasurableSet D := measurableSet_Iic
    have hP' : IsStarProjection (E.P D) :=
      ⟨(E.inter D D hD hD).symm.trans (congrArg E.P (inter_self D)), E.symm D hD⟩
    exact hP'.norm_le
  · rw [← mul_assoc]
    exact broad_column_corner (broad_band_project hV n)
      (broad_band_shell_commute hV n A measurableSet_Iic).symm
  · exact (broad_band_ray hV hU A h hh hA hP n hR).reindex a

/-- The finite spectral presentation of the visible carrier preserves column estimates. -/
theorem visible (hX : BroadColumns U hV n k X) (hU : U ⊆ V)
    (c : Constants) (first i : ℕ) (stage : ℕ → ℕ)
    (hFreq : ∀ p ∈ U, (r i ^ 4)⁻¹ ≤ frequency c p) :
    BroadColumns U hV n k (fun t => outerVisibleCarrierProjection completedSectors c first i stage * X t) := by
  let P (A : Op completedHilbert) : Prop :=
    ∀ {Y : ι → Op completedHilbert}, BroadColumns U hV n k Y →
      BroadColumns U hV n k (fun t => A * Y t)
  have hOne : P 1 := by
    intro Y hY
    simpa only [one_mul] using hY
  have hMul (A B : Op completedHilbert) (hA : P A) (hB : P B) : P (A * B) := by
    intro Y hY
    simpa only [mul_assoc] using hA (hB hY)
  have hCompl (A : Op completedHilbert) (hA : P A) : P (1 - A) := by
    intro Y hY
    simpa only [sub_mul, one_mul] using hY.sub (hA hY)
  have hCarrier : P (outerVisibleCarrierProjection completedSectors c first i stage) :=
    newton_hit_visible c first i stage hFreq P hOne hMul hCompl (by
      intro A h hh hAdd hProfile s Y hY
      exact hY.ray hU A h hh hAdd hProfile (fun _ => s))
  exact hCarrier hX

private theorem broad_signed_columns (hX : BroadColumns U hV n k X) (hU : U ⊆ V)
    (c : Constants) {σ : ℝ} (hσ : σ ≠ 0) (a : ι → ℝ) :
    BroadColumns U hV n k (fun i =>
      ((newtonHitSignedEnergy c σ).spectral completedSectors).P (Iic (a i)) * X i) := by
  obtain ⟨h,hh,add,levels⟩ := newton_hit_signed_energy_profile c hσ
  exact hX.ray hU _ h hh add (Or.inr fun t => (levels t).mono fun _ ht _ => ht) a

/-- Both closed endpoints are available at the band count. -/
theorem band (hX : BroadColumns U hV n k X) (hU : U ⊆ V) (c : Constants)
    (d : ι → ℝ) (w : ℝ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    BroadColumns U hV n k (fun i => E.P (newtonColourBand (d i) w) * X i) := by
  intro E
  have factor (a : ℝ) : E.P (newtonColourBand a w) =
      ((newtonHitSignedEnergy c 1).spectral completedSectors).P (Iic (a + w * (a/1000))) *
        ((newtonHitSignedEnergy c (-1)).spectral completedSectors).P (Iic (-(a - w * (a/1000)))) :=
    newton_hit_colour_band_rays c a w
  simp only [factor, mul_assoc]
  exact broad_signed_columns
    (broad_signed_columns hX hU c (σ := -1) (by norm_num) (fun i => -(d i - w * (d i / 1000))))
    hU c one_ne_zero (fun i => d i + w * (d i / 1000))

end BroadColumns

private theorem broad_narrow_uniform (hX : BroadColumns U hV n k X) (hU : U ⊆ V)
    (c : Constants) (s : Schedule) (j : ℕ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    NewtonHitUniform U k (fun i =>
      E.bounded (fun e => narrow c s j e * narrow c s j e) * X i) := by
  intro E
  let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
  obtain ⟨B,hB,bound⟩ := hX.bounded
  apply NewtonHitUniform.approx
  intro ε hε
  obtain ⟨l,a,z,hClose⟩ := newton_hit_narrow_approx c s j (div_pos hε hB)
  let A (u : Fin l) := E.P (Iic (a u))
  let Y (u : Fin l) (i : ι) := z u • (A u * X i)
  refine ⟨fun i => ∑ u, Y u i, NewtonHitUniform.sum Finset.univ Y ?_,?_⟩
  · intro u _
    have hA : BroadColumns U hV n k (fun i => A u * X i) := by
      dsimp only [A,E]
      rw [newton_hit_energy_lower_ray]
      exact hX.broad_signed_columns hU c one_ne_zero (fun _ => a u)
    exact hA.uniform.smul (z u)
  · intro i
    calc
      _ = ‖(N - ∑ u, z u • A u) * X i‖ := by
        simp only [Y, sub_mul, Finset.sum_mul, smul_mul_assoc, N]
      _ ≤ ε / B * B :=
        (norm_mul_le _ _).trans (mul_le_mul hClose.le (bound i) (norm_nonneg _) (by positivity))
      _ = ε := div_mul_cancel₀ _ hB.ne'

/-- Both physical placements commute with the band count cutoff. -/
theorem broad_placement_commute (hV : MeasurableSet V)
    (c : Constants) (s : Schedule) (j n : ℕ) (b : Bool) (d : ℝ) :
    Commute (newtonHitPlacement c s j b d) (broadBandQ hV n) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let B := broadBandQ hV n
  have hEvent (S : Set ℝ) (hS : MeasurableSet S) : Commute B (E.P S) := by
    have h := hit_signed_energy_event c 1 hS
    have hPre : (fun x : ℝ => 1 * x) ⁻¹' S = S := by ext x; simp
    rw [hPre] at h
    change Commute B ((base c).F.energy.P S)
    rw [h]
    exact broad_band_shell_commute hV n (newtonHitSignedEnergy c 1) hS
  have hP := hEvent (newtonColourBand d 3) measurableSet_Icc
  have hN := bounded_commutes_of_events E B hEvent (narrowSquare_borel c s j)
  cases b
  · simpa only [newtonHitPlacement, Bool.false_eq_true, ite_false, one_mul] using hP.symm
  · exact (hN.mul_right hP).symm

/-- At every central energy, both placements preserve bounded band-count columns
and the same selected occupation margin. -/
theorem broad_placement (hV : MeasurableSet V) (hU : U ⊆ V)
    {R : Op completedHilbert} (hR : NewtonHitSelected U k R)
    (c : Constants) (s : Schedule) (j n : ℕ) (b : Bool) :
    BroadColumns U hV n k (fun d => newtonHitPlacement c s j b d * (R * broadBandQ hV n)) := by
  let A := R * broadBandQ hV n
  let M := newtonHitPlacement c s j b
  have hA : BroadColumns U hV n k (fun _ : ℝ => A) := broad_columns hV hU hR n
  obtain ⟨B,hB,bound⟩ := hA.bounded
  refine ⟨⟨B,hB,fun d => ?_⟩,fun d => ?_,?_⟩
  · have hM : ‖M d‖ ≤ 1 := (newton_hit_residual_placements c s j n d b).1
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hM).trans (bound d))
  · have hM := broad_placement_commute hV c s j n b d
    change broadBandQ hV n * (M d * A) = M d * A
    rw [← mul_assoc, hM.symm.eq, mul_assoc, hA.count d]
  · have band := hA.band hU c id 3
    cases b
    · simp only [newtonHitPlacement, Bool.false_eq_true, ite_false, one_mul]
      exact band.uniform
    · simp only [newtonHitPlacement, ite_true, mul_assoc]
      exact broad_narrow_uniform band hU c s j

end QG.Scalar.Dynamics.Radiation
