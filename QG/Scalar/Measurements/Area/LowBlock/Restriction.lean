import QG.Scalar.Measurements.Area.LowBlock.OrbitEntry
import QG.Scalar.Measurements.Area.LowBlock.Cross
import QG.Scalar.Measurements.Area.Synthesis.SlotGeometry
import QG.Scalar.BlackHoles.Records.Histories.Mesh

/-! Polynomially many real constraints kill both retained legs of
every scalar-marked kernel, with all tensor degrees allowed. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open ScalarModel ScalarModel.BH ScalarModel.Null Boson Boson.Removal Barriers QG.Scalar.Laboratory Exterior QG.Scalar.Binding.ReceiptWickExteriorSlice
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

variable {c : Constants} {R t L : ℝ} {d M : ℕ}

open Synthesis Records
open private placement_integral from QG.Scalar.Measurements.Area.LowBlock.Cross

variable {ι : Type} [Fintype ι]

private def testEntry {σ : Type} [DecidableEq σ] (A : (σ → ℝ) →ₗ[ℝ] ℂ)
    (i : σ × Bool) : ℝ :=
  if i.2 then (A (Pi.single i.1 1)).im else (A (Pi.single i.1 1)).re

private theorem testEntry_zero {σ : Type} [Fintype σ] [DecidableEq σ]
    (A : ι → (σ → ℝ) →ₗ[ℝ] ℂ) (v : ι → ℝ)
    (h : ∀ i, ∑ p, v p * testEntry (A p) i = 0) (w : σ → ℝ) :
    ∑ p, (v p : ℂ) * A p w = 0 := by
  let B := ∑ p, v p • A p
  have he (x : σ → ℝ) : B x = ∑ p, (v p : ℂ) * A p x := by
    simp only [B,LinearMap.sum_apply,LinearMap.smul_apply,Complex.real_smul]
  have hB (i : σ) : B (Pi.single i 1) = 0 := by
    rw [he]
    apply Complex.ext
    · simpa [Complex.re_sum,testEntry] using h (i,false)
    · simpa [Complex.im_sum,testEntry] using h (i,true)
  have hw : (∑ i, w i • (Pi.single i 1 : σ → ℝ)) = w := by
    simp only [← Pi.single_smul',smul_eq_mul,mul_one,Finset.univ_sum_single]
  rw [← he,← hw,map_sum]
  simp only [map_smul,hB,smul_zero,Finset.sum_const_zero]

private theorem angular_zero {A : ι → RotationValues d M →ₗ[ℝ] ℂ} (v : ι → ℝ)
    (h : ∀ i, ∑ p, v p * testEntry (A p) i = 0) {z : ι → ℂ} {g : Angle → ℂ}
    (hA : ∀ p, Integrable (fun n => A p (angleSamples d M n) * g n) solid ∧
      z p = ∫ n, A p (angleSamples d M n) * g n ∂solid) :
    ∑ p, v p * (z p).re = 0 := by
  have hz : (∑ p, (v p : ℂ) * z p) = 0 := by
    simp_rw [fun p => (hA p).2,← integral_const_mul]
    rw [← integral_finsetSum _ (fun p _ => ((hA p).1.const_mul (v p : ℂ)))]
    have he (n : Angle) : (∑ p, (v p : ℂ) * (A p (angleSamples d M n) * g n)) = 0 := by
      simp_rw [← mul_assoc,← Finset.sum_mul, testEntry_zero A v h,zero_mul]
    simp only [he,integral_zero]
  simpa [Complex.re_sum] using congrArg Complex.re hz

abbrev OrbitIndex (d M : ℕ) :=
  CartIndex d × Axis × Axis × Fin (M+1) × ↥(degreeLines M) × Fin (M+1) ×
    RotationIndex d M × Bool

private theorem orbit_constraints (c : Constants) (d M : ℕ) (cut : ShearCut)
    {t : ι → ℝ} (b : ∀ p, BandScale cut L R (t p)) :
    ∃ C : ι → OrbitIndex d M → ℝ, ∀ v : ι → ℝ, (∀ i, ∑ p, v p * C p i = 0) →
      ∀ (m : CartIndex d) (i j : Axis) (u : ModeIndex) (r : ℕ), r ≤ M →
      ∀ l : ModeIndex, momentRow M l → ∀ s ≤ M,
      (∑ p, v p * (planeValue
        (markedEntry c cut L (frameRep (shellLeg (b p).pos none m)) i j) (tt i j) sc
        (whiteMomentGenerator (lowRadius R) u r) (whiteMomentGenerator (lowRadius R) l s)).re) = 0 := by
  choose A hA using fun (p : ι) (m : CartIndex d) (i j : Axis)
    (r : Fin (M+1)) (l : ↥(degreeLines M)) (s : Fin (M+1)) =>
      planeValue_orbit (c := c) (b p) m i j r.val ((mem_degreeLines M _).mp l.property) s.val
  refine ⟨fun p ⟨m,i,j,r,l,s,w⟩ => testEntry (A p m i j r l s) w,?_⟩
  intro v hv m i j u r hr l hl s hs
  by_cases hd : l.degree ≤ M
  · let r' : Fin (M+1) := ⟨r,Nat.lt_succ_of_le hr⟩
    let s' : Fin (M+1) := ⟨s,Nat.lt_succ_of_le hs⟩
    let l' : ↥(degreeLines M) := ⟨l,(mem_degreeLines M _).mpr hd⟩
    exact angular_zero (A := fun p => A p m i j r' l' s') v
      (fun w => hv (m,i,j,r',l',s',w)) (fun p => hA p m i j r' l' s' u)
  · have hn := Or.resolve_right hl hd
    apply Finset.sum_eq_zero
    intro p _
    have hz : planeValue (markedEntry c cut L (frameRep (shellLeg (b p).pos none m)) i j)
        (tt i j) sc (whiteMomentGenerator (lowRadius R) u r)
          (whiteMomentGenerator (lowRadius R) l s) = 0 := by
      unfold planeValue
      rw [← integral_zero (α := MomentumPair) (G := ℂ) (μ := volume)]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (whiteMomentGenerator_frameRep (lowRadius R) l s)] with q hq
      simp [hq,angularFiber,hn,sc]
    rw [hz,Complex.zero_re,mul_zero]

/-- A single set of restrictions works for every marked monomial and
for both placements of the tensor, including all its high rows. -/
theorem exists_orbit_constraints (a : Shear c) (d M : ℕ) (hL : 0 < L)
    {t : ι → ℝ} (b : ∀ p, BandScale a.cut L R (t p)) :
    ∃ C : ι → OrbitIndex d M → ℝ, ∀ v : ι → ℝ, (∀ i, ∑ p, v p * C p i = 0) →
      ∀ m : CartIndex d, ∀ x y,
        scaledKernel a hL (slotFrameAssemble (fun p => shellLeg (b p).pos none m) v)
          (whiteMomentProjection (lowRadius R) M x) (whiteMomentProjection (lowRadius R) M y) = 0 := by
  obtain ⟨C,hC⟩ := orbit_constraints c d M a.cut b
  refine ⟨C,fun v hv m => ?_⟩
  have ho (u : ModeIndex) (r : ℕ) (hr : r ≤ M) (l : ModeIndex) (hl : momentRow M l)
      (s : ℕ) (hs : s ≤ M) :
      (∑ p, v p * (∫ q, placement c a.cut L (frameRep (shellLeg (b p).pos none m))
        (frameRep (whiteMomentGenerator (lowRadius R) u r))
        (frameRep (whiteMomentGenerator (lowRadius R) l s)) q).re) = 0 := by
    simp_rw [placement_integral _ hL,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => hC v hv m i j u r hr l hl s hs
  apply (whiteMomentProjection_bilinear_eq_zero_iff _ _ _).mpr
  intro u hu r hr l hl s hs
  rw [scaledKernel_apply,slot_scaledShear_assemble_left]
  simp_rw [fun p => scaledShear_scalar a hL (shellLeg_markedBand (b p).pos m).1, mul_add,
    Finset.sum_add_distrib, ho u r hr l hl s hs, ho l s hs u hu r hr, add_zero]

end QG.Scalar.Measurements.Area.LowBlock
