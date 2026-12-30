import QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh
import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
import QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixCompactResidual
import QG.Geometry.Constraints.CutoffApproximation

/-! Strong closeness of the physical dilated auxiliary to its entrance. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical QG.Canonical.BH.FractionSymbol QG.Geometry

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false

open private spatialDerivative_sub_smooth from QG.Geometry.Constraints.SmoothLift
open private memLp_dilation from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private real_amplitude_smul from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

private theorem scaled_realLp_tendsto {f : Function3} (hf : MemLp f 2 volume) (n : ℕ) :
    Tendsto (fun L : Ioi (0 : ℝ) =>
      lpNorm (fun x => (L : ℝ)^n * f ((L : ℝ) • x) - f x) 2 volume)
      (𝓝 (⟨1,mem_Ioi.mpr zero_lt_one⟩ : Ioi (0 : ℝ))) (𝓝 0) := by
  let z : Amp := fun k => Sum.elim (fun _ => 0) (fun _ => (f k : ℂ))
  have hz : Amplitude z := by
    refine ⟨?_, .of_forall fun k => ⟨fun i j => rfl, by simp [z,tt], fun j => by simp [z,tt]⟩⟩
    rintro (i|u)
    · exact MemLp.zero
    · have hm : AEStronglyMeasurable (fun k => (f k : ℂ)) volume :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
      apply (memLp_norm_iff hm).mp
      simpa only [Complex.norm_real] using hf.norm
  let c (L : Ioi (0 : ℝ)) := (L : ℝ)^n * ((L : ℝ)^(3/2 : ℝ))⁻¹
  let b (L : Ioi (0 : ℝ)) := c L • dilate L z
  have hD (L : Ioi (0 : ℝ)) := dilate_valid L.property hz
  have hc : Continuous c := by
    have hr : Continuous (fun L : Ioi (0 : ℝ) => (L : ℝ)^(3/2 : ℝ)) :=
      continuous_subtype_val.rpow_const (fun L => Or.inl L.property.ne')
    exact (continuous_subtype_val.pow n).mul (hr.inv₀ fun L => (Real.rpow_pos_of_pos L.property _).ne')
  have hb (L : Ioi (0 : ℝ)) : Amplitude (b L) := real_amplitude_smul (c L) (hD L)
  have hbLp : Continuous (fun L : Ioi (0 : ℝ) => ampLp (b L)) := by
    apply ((Complex.continuous_ofReal.comp hc).smul (ampLp_dilate_continuous hz)).congr
    intro L
    change (c L : ℂ) • ampLp (dilate (L : ℝ) z) = ampLp (b L)
    rw [← ampLp_smul _ (hD L)]
    rfl
  have hOne : b (⟨1,mem_Ioi.mpr zero_lt_one⟩ : Ioi (0 : ℝ)) = z := by funext x i; simp [b,c,dilate]
  have hAt : Tendsto (fun L => ampLp (b L))
      (𝓝 (⟨1,mem_Ioi.mpr zero_lt_one⟩ : Ioi (0 : ℝ))) (𝓝 (ampLp z)) := by
    rw [← hOne]
    exact hbLp.continuousAt
  have hLim := (ampLp_tendsto hb hz).mp hAt
  apply hLim.congr
  intro L
  have hComp (x : Space3) : (b L - z) x sc = ↑((L : ℝ)^n * f ((L : ℝ) • x) - f x) := by
    simp only [b,c,z,sc,dilate,Pi.smul_apply,Pi.sub_apply,Sum.elim_inr,Complex.real_smul,
      Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_sub]
    have hne := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos L.property (3/2 : ℝ)).ne'
    field_simp
  have hScalar : scalar (b L - z) = b L - z := by
    funext x i
    cases i <;> simp [z,b,dilate,scalar,sc]
  rw [← hScalar, normAmp_scalar_eq_lpNorm (amplitude_sub (hb L) hz)]
  simp_rw [hComp]
  have hM : MemLp (fun x => (L : ℝ)^n * f ((L : ℝ) • x) - f x) 2 volume :=
    ((memLp_dilation hf L.property.ne').const_mul _).sub hf
  have hMc : AEStronglyMeasurable (fun x => ((L : ℝ)^n * f ((L : ℝ) • x) - f x : ℝ)) volume :=
    hM.aestronglyMeasurable
  rw [← lpNorm_norm hMc, ← lpNorm_norm (Complex.continuous_ofReal.comp_aestronglyMeasurable hMc)]
  simp only [Complex.norm_real, Real.norm_eq_abs]

/-- Positive scale changes preserve all the strong auxiliary gradient
coordinates near the entrance and make their increments arbitrarily
small in the original order-six norm. -/
theorem continuation_dilatedAux_strong_increment_eventually
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ L : Ioi (0 : ℝ) in 𝓝 (⟨1,mem_Ioi.mpr zero_lt_one⟩ : Ioi (0 : ℝ)),
      ∃ u : AuxiliarySlot → ScalarCompletion 6, ‖u‖ < R ∧
        ∀ q x, dirichletValue 4 (u q) x =
          auxiliarySlot (dilatedAux (L : ℝ)⁻¹ (A.a t)) q x - auxiliarySlot (A.a t) q x := by
  classical
  let a := A.a t
  let b (L : Ioi (0 : ℝ)) := dilatedAux (L : ℝ)⁻¹ a
  let f (L : Ioi (0 : ℝ)) (q : AuxiliarySlot) :=
    auxiliarySlot (b L) q - auxiliarySlot a q
  let B := (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ)
  let C := R/(B+1)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 < C := div_pos hR (by positivity)
  have hBC : B*C < R := by
    dsimp only [C]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity : 0 < B+1)).mpr (by linarith only [hR])
  have hBySlot (L : Ioi (0 : ℝ)) (q : AuxiliarySlot) :
      auxiliarySlot (b L) q = fun x => auxiliarySlot a q ((L : ℝ) • x) := by
    rcases q with ⟨flag,slot⟩
    cases flag <;> cases slot <;> simp [b,dilatedAux,auxiliarySlot]
  have hStat := (A.lift t).2.2.2.2.2.1
  have hSmooth (L : Ioi (0 : ℝ)) (q : AuxiliarySlot) (n : ℕ) : ContDiff ℝ n (f L q) := by
    have ha := (hStat.regular _ (auxiliarySlot_mem a q)).1 n
    change ContDiff ℝ n (auxiliarySlot (b L) q - auxiliarySlot a q)
    rw [hBySlot L q]
    exact (ha.comp (show ContDiff ℝ n (fun x : Space3 => (L : ℝ) • x) by fun_prop)).sub ha
  have h6 (L : Ioi (0 : ℝ)) (q : AuxiliarySlot) : MemLp (f L q) 6 volume := by
    have hm := hStat.dirichlet _ (auxiliarySlot_mem a q)
    change MemLp (auxiliarySlot (b L) q - auxiliarySlot a q) 6 volume
    rw [hBySlot L q]
    exact (memLp_dilation hm L.property.ne').sub hm
  have hMem (q : AuxiliarySlot) (l : List Axis) (hl : 0 < l.length) :
      MemLp (spatialDerivative (auxiliarySlot a q) l) 2 volume :=
    continuation_centre_auxiliary_spatialDerivative_memLp_two A t q l hl
  have hDer (q : AuxiliarySlot) (l : List Axis) (L : Ioi (0 : ℝ)) :
      spatialDerivative (f L q) l = fun x =>
        (L : ℝ)^l.length * spatialDerivative (auxiliarySlot a q) l ((L : ℝ) • x) -
          spatialDerivative (auxiliarySlot a q) l x := by
    change spatialDerivative (auxiliarySlot (b L) q - auxiliarySlot a q) l = _
    have ha := (hStat.regular _ (auxiliarySlot_mem a q)).1
    have hb (n : ℕ) : ContDiff ℝ n (auxiliarySlot (b L) q) := by
      rw [hBySlot L q]
      exact (ha n).comp (show ContDiff ℝ n (fun x : Space3 => (L : ℝ) • x) by fun_prop)
    rw [spatialDerivative_sub_smooth hb ha, hBySlot L q, spatial_dilate]
    rfl
  have hSmall (q : AuxiliarySlot) (p : Axis × Orders 6) : ∀ᶠ L : Ioi (0 : ℝ) in 𝓝 (⟨1,mem_Ioi.mpr zero_lt_one⟩ : Ioi (0 : ℝ)),
      lpNorm (spatialDerivative (f L q) (p.1 :: List.ofFn p.2.2)) 2 volume < C := by
    let l := p.1 :: List.ofFn p.2.2
    have hm := scaled_realLp_tendsto (hMem q l (by simp [l])) l.length
    filter_upwards [hm.eventually (gt_mem_nhds hC)] with L hL
    simpa only [l, hDer] using hL
  have hAll : ∀ᶠ L : Ioi (0 : ℝ) in 𝓝 (⟨1,mem_Ioi.mpr zero_lt_one⟩ : Ioi (0 : ℝ)),
      ∀ q : AuxiliarySlot, ∀ p : Axis × Orders 6,
        lpNorm (spatialDerivative (f L q) (p.1 :: List.ofFn p.2.2)) 2 volume < C := by
    exact eventually_all.mpr fun q => eventually_all.mpr (hSmall q)
  filter_upwards [hAll] with L hNear
  have hJets (q : AuxiliarySlot) (l : List Axis) (h₀ : 0 < l.length) (hl : l.length ≤ 7) :
      MemLp (spatialDerivative (f L q) l) 2 volume ∧ lpNorm (spatialDerivative (f L q) l) 2 volume ≤ C := by
    have hm := hMem q l h₀
    refine ⟨?_,?_⟩
    · rw [hDer]
      exact ((memLp_dilation hm L.property.ne').const_mul _).sub hm
    · rcases l with _ | ⟨i,l⟩
      · simp at h₀
      let p : Orders 6 := ⟨⟨l.length, by simp only [List.length_cons] at hl; omega⟩, l.get⟩
      simpa only [p, List.ofFn_get] using (hNear q (i,p)).le
  choose u hu hRep using fun q => exists_dirichletValue_of_spatial_jets 4 (f L q) (hSmooth L q)
    (h6 L q) hC.le (hJets q)
  exact ⟨u,((pi_norm_le_iff_of_nonneg (mul_nonneg hB hC.le)).mpr hu).trans_lt hBC,hRep⟩

end QG.Scalar.Geometry.Dirichlet
