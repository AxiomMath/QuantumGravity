import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalCharge
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalSmooth
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileSeparation
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitHidden
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMasks

/-! The common smooth factors and one hidden shell preserve the selected columns on the
meeting energy bands. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (ActsOnHidden)
open private hit_signed_columns from QG.Scalar.Laboratory.Newton.Probes.NewtonHitMasks

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {ι : Type} {V : Set Space3} {n k : ℕ} {X : ι → Op completedHilbert}

private theorem global_columns_smooth (hX : NewtonHitColumns V n k X)
    (c : Constants) {δ a l : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hl : 2 ≤ l) (B s : ℝ) :
    NewtonHitColumns V n k (fun i => newtonGlobalSmooth c δ a B s l * X i) := by
  have hAffine := newton_colour_affine_factor_columns hX c B (l^32/s) δ l
  have hLog := newton_colour_log_factor_columns hAffine c B (1/s) hδ ha hl
  simpa only [newtonGlobalSmooth, mul_assoc] using hLog

private theorem global_columns_energy (hX : NewtonHitColumns V n k X)
    (c : Constants) (e : ι → ℝ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    NewtonHitColumns V n k (fun i => E.P (Iic (e i)) * X i) := by
  intro E
  dsimp only [E]
  simp_rw [newton_hit_energy_lower_ray]
  exact hit_signed_columns hX c one_ne_zero e

private theorem global_columns_hidden (hX : NewtonHitColumns V n k X)
    {c : Constants} {t : ℝ} {A : Op completedHilbert}
    {hSoft : MeasurableSet {p : Space3 | frequency c p < t}}
    (act : ActsOnHidden c hSoft n A)
    (hExterior : V ⊆ {p : Space3 | t ≤ frequency c p})
    (hStep : ∀ v, finiteCount (base c) n v → finiteCount (base c) (n+1) (A v)) :
    NewtonHitColumns V (n+1) k (fun i => A * X i) := by
  have hCut : newtonHitQ (n+1) * (A * newtonHitQ n) = A * newtonHitQ n := by
    ext v
    exact hStep (newtonHitQ n v) (newtonHitQ_count c n v)
  apply hX.fixed A hCut
  intro R hR
  have hComm : (A * R - R * A) * newtonHitQ n = 0 := by
    obtain ⟨d, e, he, ho, hs, rfl⟩ := hR
    refine newton_hit_occupation_tail_hidden hSoft e he ho ?_ k act
    intro i
    filter_upwards [hs i] with p hp hpSoft
    change ¬ ¬ frequency c p < t at hpSoft
    exact hp (fun hpV => (not_not.mp hpSoft).not_ge (hExterior hpV))
  have hFlip : (A * R) * newtonHitQ n = (R * A) * newtonHitQ n :=
    sub_eq_zero.mp (by simpa only [sub_mul] using hComm)
  have hMove : A * (R * newtonHitQ n) =
      (R * newtonHitQ (n+1)) * (A * newtonHitQ n) := by
    rw [← mul_assoc, hFlip, mul_assoc R A, mul_assoc R (newtonHitQ (n+1)), hCut]
  rw [hMove]
  exact (hR.uniform (ι := ι) (n+1)).mul_const (A * newtonHitQ n)

variable {c : Constants} {N : ℕ} {w : SplittingWindows N c}
    {U : ℝ → ℕ → Op completedHilbert} {F : ℕ → Op completedHilbert}
    {keep : ℕ → Prop} [DecidablePred keep] {K : ℕ → Op completedHilbert}
    {t δ a l : ℝ} {hSoft : MeasurableSet {p : Space3 | frequency c p < t}}

/-- The two smooth factors, the two energy projections and the final band
preserve the exterior occupation margin. The hidden row raises only
the total count cutoff. -/
theorem newton_global_columns (hX : NewtonHitColumns V n k X) (d : ι → ℝ)
    (hδ : 0 < δ) (ha : 0 < a) (hl : 2 ≤ l) (B s : ℝ)
    (hK : NewtonColourAt w U F keep K) (act : ActsOnHidden c hSoft n (K n))
    (hExterior : V ⊆ {p : Space3 | t ≤ frequency c p}) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let P (i : ι) := E.P (Iic (2*d i))
    let S := newtonGlobalSmooth c δ a B s l
    NewtonHitColumns V (n+1) k (fun i =>
      E.P (newtonColourBand (d i) 10) * (S * (P i * (K n * (P i * (S * X i)))))) := by
  intro E P S
  have hS₁ := global_columns_smooth hX c hδ ha hl B s
  have hP₁ := global_columns_energy hS₁ c (fun i => 2*d i)
  have hK₁ := global_columns_hidden hP₁ act hExterior (fun v hv => (hK.step n v hv).1)
  have hP₂ := global_columns_energy hK₁ c (fun i => 2*d i)
  have hS₂ := global_columns_smooth hP₂ c hδ ha hl B s
  exact hS₂.band c d 10

/-- On positive meeting energies the same conclusion holds with the
actual dated shell, using its exact compression identity. -/
theorem newton_global_columns_dated {X : Ioi (0 : ℝ) → Op completedHilbert}
    (hX : NewtonHitColumns V n k X)
    (hδ : 0 < δ) (ha : 0 < a) (hl : 2 ≤ l) (B s : ℝ)
    (hK : NewtonColourAt w U F keep K) (act : ActsOnHidden c hSoft n (K n))
    (hExterior : V ⊆ {p : Space3 | t ≤ frequency c p}) (j : ℕ)
    (hCompress : ∀ D ≥ (0 : ℝ),
      let P : Op completedHilbert := (base c).F.energy.P (Iic D)
      P * K n * P = w.datedShell completedSectors (U D) j * newtonHitQ n) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let S := newtonGlobalSmooth c δ a B s l
    NewtonHitColumns V (n+1) k (fun d : Ioi (0 : ℝ) =>
      E.P (newtonColourBand d.val 10) *
        (S * (w.datedShell completedSectors (U (2*d.val)) j * (S * X d)))) := by
  intro E S
  have hS := global_columns_smooth hX c hδ ha hl B s
  let P (d : Ioi (0 : ℝ)) := E.P (Iic (2*d.val))
  have hEqual (d : Ioi (0 : ℝ)) :
      P d * (K n * (P d * (S * X d))) =
        w.datedShell completedSectors (U (2*d.val)) j * (S * X d) := by
    have hd : 0 ≤ 2 * d.val := mul_nonneg (by norm_num) d.property.le
    have hEq : P d * K n * P d =
        w.datedShell completedSectors (U (2*d.val)) j * newtonHitQ n :=
      hCompress (2*d.val) hd
    calc
      _ = (P d * K n * P d) * (S * X d) := by simp only [mul_assoc]
      _ = _ := by rw [hEq, mul_assoc, hS.count d]
  have h := newton_global_columns hX Subtype.val hδ ha hl B s hK act hExterior
  change NewtonHitColumns V (n+1) k (fun d : Ioi (0 : ℝ) =>
    E.P (newtonColourBand d.val 10) * (S * (P d * (K n * (P d * (S * X d)))))) at h
  simpa only [hEqual] using h

end QG.Scalar.Fields
