import QG.Scalar.Scattering.Shifts.LateShiftRows
import QG.Scalar.Scattering.Shifts.LateSpatialSlab
import QG.Scalar.Scattering.Shifts.LateSpatialDefect

/-! On a finite count window, one outgoing energy slab and one pair of
ramps approximate the full skew operator. The last scale is for oscillatory
cancellation and the spectator leg trim. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.HardShift
open private LateShiftChartOp from QG.Scalar.Scattering.Shifts.LateShiftLift

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : SFinite sampleMeasure := by unfold sampleMeasure; infer_instance
private local instance : SFinite occupationLegMeasure := by unfold occupationLegMeasure; infer_instance
private local instance : SFinite hardShiftOutgoingFibreMeasure := by
  unfold hardShiftOutgoingFibreMeasure
  infer_instance

def LateSpatialPrices (c : Constants) (B : ℝ) : Prop :=
  ∃ d : ℕ, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε ∈ Icc η c.mass, ∀ n i a s,
    LateSpatialFit c fieldShiftIn fieldShiftOut (lateSpatialKernel c B ε η n i a s) (η^d)⁻¹

private theorem late_shift_scales {c : Constants} {B : ℝ} (hB : 0 < B)
    (hb : B ≤ c.mass/2) (hf : LateSpatialPrices c B) :
    ∃ r : ℕ, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      let ε := δ^2
      ∃ η > (0 : ℝ), ∃ A ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ),
        (∀ n i a s, LateSpatialFit c fieldShiftIn fieldShiftOut
          (lateSpatialKernel c B ε η n i a s) A) ∧
        (∀ v i a s (o : HardShiftOutgoingFibre) z, ε ≤ o.1 →
          |hardShiftReverseCoeff c B c.mass v i a s o z| ≤ M) ∧
        M*Real.sqrt η = δ ∧ A * δ^r = δ := by
  obtain ⟨a,ha⟩ := late_spatial_slab c hB hb
  obtain ⟨b,hb'⟩ := hf
  obtain ⟨P,hP,hp⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ha
  obtain ⟨Q,hQ,hq⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hb'
  refine ⟨(2*a+1)*2*b+1,?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos,Ioc_mem_nhdsGT (planck_pos c),
    Ioc_mem_nhdsGT hP,Ioc_mem_nhdsGT hQ] with δ hs hm hp' hq'
  intro ε
  let η := (ε^a*δ)^2
  have hd := hs.1
  have he : ε ∈ Ioc 0 1 := ⟨pow_pos hd _,pow_le_one₀ hd.le hs.2⟩
  have heδ : ε ≤ δ := pow_le_of_le_one hd.le hs.2 (by decide)
  have hη : 0 < η := by unfold η; positivity [he.1]
  have hηε : η ≤ ε := pow_le_pow_left₀ (by positivity [he.1])
    (mul_le_of_le_one_left hd.le (pow_le_one₀ he.1.le he.2)) 2
  have ht := hq (show η ∈ Ioc 0 Q from ⟨hη,hηε.trans (heδ.trans hq'.2)⟩)
  have hs' := hp (show ε ∈ Ioc 0 P from ⟨he.1,heδ.trans hp'.2⟩)
  refine ⟨η,hη,(η^b)⁻¹,by positivity,(ε^a)⁻¹,by positivity [he.1],
    ht ε ⟨hηε,heδ.trans hm.2⟩,hs',?_,?_⟩
  · rw [Real.sqrt_sq (by positivity [he.1] : 0 ≤ ε^a*δ),← mul_assoc,inv_mul_cancel₀
      (pow_ne_zero _ he.1.ne'),one_mul]
  have hηeq : δ^((2*a+1)*2*b) = η^b := by
    rw [pow_mul,pow_mul,pow_succ δ (2*a),pow_mul δ 2 a]
  rw [pow_succ,hηeq,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hη.ne'),one_mul]

set_option maxHeartbeats 1400000 in
theorem late_shift_truncate {c : Constants} {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hf : LateSpatialPrices c B) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ r : ℕ, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ {x : Realized c} (_ϑ : Cutoff) {t E D L : ℝ},
      0 ≤ D → 0 ≤ L → 0 ≤ E → 2*E ≤ c.hbar → 2*E < B →
      2*E ≤ c.mass * Real.exp (-(((N+1 : ℕ) : ℝ)^2)) →
      1 ≤ |t| * δ^r → L ≤ D*(|t| * δ^r) →
      ∀ {u : x.H.E}, LateManyWave x N t E D L u →
        LateManyApprox x (N+1) t (2*E) (C*D*δ) (C*D/δ^r) (C*(D+L)/δ^r)
          (hardShiftGatedSkew hB hb u) := by
  obtain ⟨U,hU,hu⟩ := late_shift_lift_error c N
  obtain ⟨V,hV,hv⟩ := late_spatial_defect c
  obtain ⟨W,hW,hw⟩ := late_many_norm N
  obtain ⟨P,hP,hp⟩ := late_shift_rows c (N+1)
  obtain ⟨r,hr⟩ := late_shift_scales hB hb hf
  let C := U*(1+V)*W + P
  have hPC : P ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C,hP.trans hPC,r*6,?_⟩
  filter_upwards [hr,Ioc_mem_nhdsGT one_pos,Ioc_mem_nhdsGT (planck_pos c)] with δ hs hδ hm
  intro x ϑ t E D L hD hL hE he hB' hcap ht hl u h
  have hd := hδ.1
  have hε : 0 < δ^2 := pow_pos hd 2
  have hεm : δ^2 ≤ c.mass := (pow_le_of_le_one hd.le hδ.2 (by decide : (2:ℕ) ≠ 0)).trans hm.2
  obtain ⟨η,hη,A,hA,M,hM,hfit,hcoeff,hMη,hAδ⟩ := hs
  let H := late_spatial_kernel_bound hB hb hε hεm η
  let T (n : ℕ) (i : Fin 2) (a : Spins 3) (s : Spins 2) : LateShiftChartOp n :=
    (H n i a s).operator
  have hT (n) (_hn : n ∈ Finset.range (N+1-2)) (i a s) :
      ‖T n i a s - (fieldShiftKernel_bound hB hb hε hεm n i a s).operator‖ ≤ V*δ := by
    rw [norm_sub_rev]
    exact (hv hB hb hε hεm hη hM n i a s (fun v => hcoeff v i a s)).trans_eq
      (by rw [mul_assoc,hMη])
  have herr := hu hB hb hε hεm ϑ T (mul_nonneg hV hd.le) hT u h.1
  rw [Real.sqrt_sq hd.le] at herr
  let ζ := δ^r
  have hζ : ζ ∈ Ioc (0 : ℝ) 1 := ⟨pow_pos hd _,pow_le_one₀ hd.le hδ.2⟩
  rw [pow_mul] at ht hl ⊢
  have h₃ := hl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hζ.1.le hζ.2 (by decide : 3 ≤ 6)) (abs_nonneg _)) hD)
  have hrw := hp ϑ H hA hD hL hE he hζ ht h₃ hfit hB' hcap h
  refine (hrw.error herr).mono le_rfl ?_ ?_ ?_
  · calc
      _ ≤ U*(δ+V*δ)*(W*D) + P*(A*D*ζ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hw hD hL h) (by positivity)) le_rfl
      _ = C*D*δ := by
        rw [show A*D*ζ = δ*D from (mul_right_comm A D ζ).trans (congrArg (· * D) hAδ)]
        unfold C
        ring
  · apply (le_div_iff₀ (pow_pos hζ.1 6)).mpr
    have hbound : A * ζ^6 ≤ 1 := (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hζ.1.le hζ.2 (by decide : (6:ℕ) ≠ 0)) hA).trans (hAδ.le.trans hδ.2)
    calc
      _ = P*D*(A*ζ^6) := by ring
      _ ≤ P*D := mul_le_of_le_one_right (by positivity) hbound
      _ ≤ _ := mul_le_mul_of_nonneg_right hPC hD
  · apply (le_div_iff₀ (pow_pos hζ.1 6)).mpr
    have hbound : A*ζ^2 ≤ 1 := (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hζ.1.le hζ.2 (by decide : (2:ℕ) ≠ 0)) hA).trans (hAδ.le.trans hδ.2)
    calc
      _ = P*(D+L)*(A*ζ^2) := by
        field_simp [hζ.1.ne']
      _ ≤ P*(D+L) := mul_le_of_le_one_right (by positivity) hbound
      _ ≤ _ := mul_le_mul_of_nonneg_right hPC (by positivity)

end QG.Scalar.Scattering
