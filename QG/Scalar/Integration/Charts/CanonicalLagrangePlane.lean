import QG.Scalar.Integration.Charts.CanonicalLagrangeTime
import QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum

/-! Local positive affine ADM planes on regular coordinate charts. -/

noncomputable section

open Matrix Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open ScalarModel QG.Canonical.ProperChange QG.Scalar.Geometry.ADM
open QG.Scalar.Fields (affineMetric affineMetric_zero affineScalar)

private theorem blockLapseSq_pos_of_signature {G : Tensor}
    (hs : G.IsSymm) (hsp : (spatialBlock G).PosDef) (hdet : G.det < 0) :
    0 < blockLapseSq G := by
  have hAssemble := admAssemble_of_signature hs hsp hdet
  have hLapse : lapseOf G ≠ 0 := by
    intro hzero
    have he := (congrArg Matrix.det hAssemble).symm
    rw [det_assemble _ _ _ (isHermitian_iff_isSymm.mp hsp.1), hzero] at he
    exact hdet.ne (by simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), neg_zero, zero_mul] using he)
  have he := (blockLapseSq_assemble _ _ _ hsp).symm.trans (congrArg blockLapseSq hAssemble)
  exact he ▸ sq_pos_of_ne_zero hLapse

/-- Smooth symmetric affine data on a chart yield an open positive affine ADM
patch near the base point, entirely over the original chart. -/
theorem AffineTimePlane.exists_of_smoothOn {g : Metric4} {φ : Function4} {u v : Source}
    {O : Set Four} {p : Four} (hO : IsOpen O) (hp : p ∈ O)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) O)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) O)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) O)
    (hφ : ContDiffOn ℝ ∞ φ O) (hψ : ContDiffOn ℝ ∞ u.2 O) (hχ : ContDiffOn ℝ ∞ v.2 O)
    (hs : ∀ q ∈ O, (g q).IsSymm ∧ (u.1 q).IsSymm ∧ (v.1 q).IsSymm)
    (hsp : (spatialBlock (g p)).PosDef) (hdet : (g p).det < 0) :
    ∃ H : AffineTimePlane g φ u v p, H.domain ⊆ Prod.snd ⁻¹' O := by
  let U : Set TimePlanePoint := Prod.snd ⁻¹' O
  have hU : IsOpen U := hO.preimage continuous_snd
  have hpU : (((0,0),p) : TimePlanePoint) ∈ U := hp
  have hPull {F : Four → ℝ} (hF : ContDiffOn ℝ ∞ F O) :
      ContDiffOn ℝ ∞ (fun z : TimePlanePoint => F z.2) U :=
    hF.comp contDiff_snd.contDiffOn (fun _ hz => hz)
  have hFirst : ContDiffOn ℝ ∞ (fun z : TimePlanePoint => z.1.1) U :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  have hSecond : ContDiffOn ℝ ∞ (fun z : TimePlanePoint => z.1.2) U :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun z => timePlaneMetric g u v z i j) U := by
    simp only [timePlaneMetric, affineMetric, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((hPull (hg i j)).add (hFirst.mul (hPull (hu i j)))).add (hSecond.mul (hPull (hv i j)))
  have hS (z : TimePlanePoint) (hz : z ∈ U) : (timePlaneMetric g u v z).IsSymm := by
    obtain ⟨hg', hu', hv'⟩ := hs z.2 hz
    change (timePlaneMetric g u v z)ᵀ = timePlaneMetric g u v z
    simp only [timePlaneMetric, affineMetric, Matrix.transpose_add, Matrix.transpose_smul,
      hg'.eq, hu'.eq, hv'.eq]
  have hΦ : ContDiffOn ℝ ∞ (timePlaneScalar φ u v) U :=
    ((hPull hφ).add (hFirst.mul (hPull hψ))).add (hSecond.mul (hPull hχ))
  have hBase : timePlaneMetric g u v ((0,0),p) = g p := by
    simp only [timePlaneMetric, affineMetric_zero]
  obtain ⟨D, hD, hpD, hDU, hPos, hSpatial, hLapse, hShift⟩ :=
    Fields.exists_parameterADM_patch hU hpU hG hS
      (by rw [hBase]; exact hsp)
      (by rw [hBase]; exact blockLapseSq_pos_of_signature (hs p hp).1 hsp hdet)
  refine ⟨⟨D, hD, hpD, ?_, hSpatial, hLapse, hShift, hΦ.mono hDU⟩, hDU⟩
  intro z hz
  exact ⟨hS z (hDU hz), (hPos z hz).1, Real.sqrt_pos.mp (hPos z hz).2.1⟩

/-- The affine plane for a regular development and two smooth symmetric
metric–scalar directions on its chart. -/
def AffineTimePlane.of_regularOn {Z : Development} {u v : Source} {O : Set Four} {p : Four}
    (hO : IsOpen O) (hp : p ∈ O) (hZ : RegularOn Z O)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) O)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) O)
    (hψ : ContDiffOn ℝ ∞ u.2 O) (hχ : ContDiffOn ℝ ∞ v.2 O)
    (hs : ∀ q ∈ O, (u.1 q).IsSymm ∧ (v.1 q).IsSymm) :
    AffineTimePlane Z.1 Z.2 u v p :=
  (AffineTimePlane.exists_of_smoothOn hO hp
    (fun i j => contDiffOn_infty.mpr (hZ.metric i j)) hu hv
    (contDiffOn_infty.mpr hZ.scalar) hψ hχ
    (fun q hq => ⟨(hZ.signature q hq).1, hs q hq⟩)
    (hZ.signature p hp).2.1 (hZ.signature p hp).2.2).choose

end QG.Scalar.Integration
