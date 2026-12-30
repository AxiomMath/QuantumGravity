import QG.Scalar.Measurements.Area.LowBlock.OrbitSlice
import QG.Scalar.Measurements.Area.LowBlock.Response
import QG.Scalar.Measurements.Area.Exterior.Generators
import QG.Scalar.Measurements.Area.Exterior.Legs

/-! The angular slices for a pair of retained moment tests on the physical vertex. -/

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

open private mixedNormalization from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice
open private exact_placement_box from QG.Scalar.Measurements.Area.LowBlock.Probe
open private tensor_mem tensor from QG.Boson.PlaneSquare

theorem shellLeg_scalarPacket (ht : 0 < t) (m : CartIndex d) :
    ∀ᵐ k ∂volume, frameRep (shellLeg ht none m) k sc = scalarPacket t m k := by
  filter_upwards [shellLeg_frameRep ht none m] with k hk
  rw [hk]
  simp [legProfile,Exterior.legWeight,TensorTests.screenCoordinate,sc,scalarPacket,mul_assoc]

private theorem labWeight_rotate (J : Space3 ≃ₗᵢ[ℝ] Space3) (cut : ShearCut)
    (L : ℝ) (x y : Space3) :
    labWeight cut L (J x,J y) = labWeight cut L (x,y) := by
  let p : Shell 3 := ![L⁻¹ • x, L⁻¹ • (-x-y), L⁻¹ • y]
  have hp : (![L⁻¹ • J x, L⁻¹ • (-J x-J y), L⁻¹ • J y] : Shell 3) = fun i => J (p i) := by
    funext i
    fin_cases i <;> simp [p,map_smul,map_sub,map_neg]
  rw [labWeight_eq,labWeight_eq]
  change cut.weight ![L⁻¹ • J x, L⁻¹ • (-J x-J y), L⁻¹ • J y] = cut.weight p
  rw [hp]
  simp only [ShearCut.weight,J.norm_map]

private def boxPower (R t : ℝ) (r : ℕ) (x : Space3) : ℂ :=
  if bandBox R t x then ((‖x‖^r / Real.sqrt ‖x‖ : ℝ) : ℂ) else 0

private theorem boxPower_mem {cut : ShearCut} (h : BandScale cut L R t) (r : ℕ) :
    MemLp (boxPower R t r) 2 volume := by
  let K := {x | bandBox R t x}
  let f (x : Space3) : ℂ := ((‖x‖^r / Real.sqrt ‖x‖ : ℝ) : ℂ)
  have hf : ContinuousOn f K := by
    apply Complex.continuous_ofReal.comp_continuousOn
    apply ContinuousOn.div (continuous_norm.pow r).continuousOn continuous_norm.sqrt.continuousOn
    intro x hx
    exact (Real.sqrt_pos.mpr ((div_pos h.pos h.Rpos).trans_le hx.1)).ne'
  change MemLp (K.indicator f) 2 volume
  rw [memLp_indicator_iff_restrict (bandBox_measurable R t).nullMeasurableSet]
  have hK := bandBox_compact R t
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  apply MemLp.of_bound (hf.aestronglyMeasurable (bandBox_measurable R t)) C
  filter_upwards [ae_restrict_mem (bandBox_measurable R t)] with k hk using hC k hk

private def scalarTest (R : ℝ) (l : ModeIndex) (s : ℕ) (y : Space3) : ℂ :=
  if ‖y‖ ≤ lowRadius R then
    ((‖y‖^s / Real.sqrt ‖y‖ : ℝ) : ℂ) * (Complex.I * whiteSlotAxis l) *
      (angularFiber modes l (‖y‖⁻¹ • y) sc : ℂ)
  else 0

private def sliceEntry (c : Constants) (cut : ShearCut) (L R t : ℝ) (m : CartIndex d)
    (i j : Axis) (r : ℕ) (l : ModeIndex) (s : ℕ) (p : MomentumPair) : ℂ :=
  markedEntry c cut L (fun k _ => scalarPacket t m k) i j p *
    boxPower R t r p.1 * scalarTest R l s p.2

private theorem sliceEntry_integrable {cut : ShearCut} (b : BandScale cut L R t)
    (m : CartIndex d) (i j : Axis) (r : ℕ) (l : ModeIndex) (s : ℕ) :
    Integrable (sliceEntry c cut L R t m i j r l s) := by
  have he := markedEntry_mem c cut b.Lpos (frameRep_real (shellLeg b.pos none m)).1 i j
  have h := he.integrable_mul (tensor_mem (boxPower_mem b r)
    ((frameRep_real (whiteMomentGenerator (lowRadius R) l s)).1.1 sc))
  apply h.congr
  filter_upwards [(plane_leg_quasiMeasurePreserving 2).ae (shellLeg_scalarPacket b.pos m),
    Measure.quasiMeasurePreserving_snd.ae (whiteMomentGenerator_frameRep (lowRadius R) l s)]
    with p hp hy
  change frameRep (shellLeg b.pos none m) (-p.1-p.2) sc = scalarPacket t m (-p.1-p.2) at hp
  simp only [Pi.mul_apply,tensor,sliceEntry,markedEntry,hp,hy,scalarTest,mul_assoc]

private theorem sliceEntry_rotate (cut : ShearCut) (L R t : ℝ) (m : CartIndex d)
    (i j : Axis) (r : ℕ) {l : ModeIndex} (hl : l.degree ≤ M) (s : ℕ) (x y : Space3) :
    ∃ A : RotationValues d M →ₗ[ℝ] ℂ, ∀ J : Space3 ≃ₗᵢ[ℝ] Space3,
      sliceEntry c cut L R t m i j r l s (J x,J y) = A (rotationValues d M J) := by
  let v := -x-y
  let z := ((-(2*mixedNormalization c * labWeight cut L (x,y)) /
    (Real.sqrt (‖v‖*‖y‖*‖-v-y‖) * (‖v‖+‖y‖+‖-v-y‖)) *
    ((t*Real.sqrt t)⁻¹ * firstWindow (t⁻¹ • v)) : ℝ) : ℂ) * packetPhase m *
    boxPower R t r x * ((‖y‖^s / Real.sqrt ‖y‖ : ℝ) : ℂ) * (Complex.I * whiteSlotAxis l)
  by_cases hy : ‖y‖ ≤ lowRadius R
  · obtain ⟨A,hA⟩ := exists_rotation_form hl m i j v (t⁻¹ • v) y z
    refine ⟨A,fun J => ?_⟩
    rw [← hA]
    simp only [sliceEntry,markedEntry,labWeight_rotate,screenedRatio,← map_neg,← map_sub,
      scalarPacket,scalarTest,J.norm_map,hy,ite_true,fourierMonomial,← map_smul,firstWindow,
      boxPower,bandBox,z,packetPhase,div_eq_mul_inv]
    push_cast
    ring
  · exact ⟨0,fun J => by simp [sliceEntry,scalarTest,hy]⟩

def tensorTest (u : ModeIndex) (i j : Axis) (x : Space3) : ℂ :=
  (Complex.I * whiteSlotAxis u) * (angularFiber modes u (‖x‖⁻¹ • x) (tt i j) : ℂ)

def tensorAngle (u : ModeIndex) (i j : Axis) (n : Angle) : ℂ :=
  (Complex.I * whiteSlotAxis u) * (angularFiber modes u n.val (tt i j) : ℂ)

theorem planeValue_orbit {cut : ShearCut} (b : BandScale cut L R t)
    (m : CartIndex d) (i j : Axis) (r : ℕ) {l : ModeIndex} (hl : l.degree ≤ M) (s : ℕ) :
    ∃ A : RotationValues d M →ₗ[ℝ] ℂ, ∀ u : ModeIndex,
      Integrable (fun n => A (angleSamples d M n) * tensorAngle u i j n) solid ∧
      planeValue (markedEntry c cut L (frameRep (shellLeg b.pos none m)) i j) (tt i j) sc
          (whiteMomentGenerator (lowRadius R) u r) (whiteMomentGenerator (lowRadius R) l s) =
        ∫ n, A (angleSamples d M n) * tensorAngle u i j n ∂solid := by
  let F := sliceEntry c cut L R t m i j r l s
  obtain ⟨A,hA⟩ := orbit_integral (sliceEntry_integrable (c := c) b m i j r l s)
    (sliceEntry_rotate cut L R t m i j r hl s)
  refine ⟨A,fun u => ?_⟩
  let H (p : MomentumPair) := F p * tensorTest u i j p.1
  have hE : (fun p => markedEntry c cut L (frameRep (shellLeg b.pos none m)) i j p *
        frameRep (whiteMomentGenerator (lowRadius R) u r) p.1 (tt i j) *
        frameRep (whiteMomentGenerator (lowRadius R) l s) p.2 sc) =ᵐ[volume] H := by
    filter_upwards [(plane_leg_quasiMeasurePreserving 2).ae (shellLeg_scalarPacket b.pos m),
      Measure.quasiMeasurePreserving_fst.ae (whiteMomentGenerator_frameRep (lowRadius R) u r),
      Measure.quasiMeasurePreserving_snd.ae (whiteMomentGenerator_frameRep (lowRadius R) l s)]
      with p hp hx hy
    change frameRep (shellLeg b.pos none m) (-p.1-p.2) sc = scalarPacket t m (-p.1-p.2) at hp
    by_cases hw : labWeight cut L p = 0
    · simp [H,F,sliceEntry,markedEntry,hw]
    by_cases hv : scalarPacket t m (-p.1-p.2) = 0
    · simp [H,F,sliceEntry,markedEntry,hp,hv]
    have hb := (exact_placement_box b p hw m hv).1
    have hr := hb.2.trans b.outer
    simp only [H,F,sliceEntry,markedEntry,hp,hx,hy,hr,boxPower,hb,ite_true,scalarTest,tensorTest]
    ring
  have hI : Integrable H := (planeTerm_integrable
    (markedEntry_mem c cut b.Lpos (frameRep_real (shellLeg b.pos none m)).1 i j) (tt i j) sc
      (whiteMomentGenerator (lowRadius R) u r) (whiteMomentGenerator (lowRadius R) l s)).congr hE
  have h := hA (tensorAngle u i j) H hI (by
    intro p hp n y
    change F _ * tensorTest u i j (p • n.val) = F _ * _
    unfold tensorTest tensorAngle
    rw [norm_smul_of_nonneg hp.le,mem_sphere_zero_iff_norm.mp n.property,mul_one,
      inv_smul_smul₀ hp.ne'])
  exact ⟨h.1,(integral_congr_ae hE).trans h.2⟩

end QG.Scalar.Measurements.Area.LowBlock
