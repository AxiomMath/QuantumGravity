import QG.Scalar.Scattering.Products.MarkTransport
import QG.Scalar.Scattering.Products.PoleCompression

/-! Spatial charge multipliers intertwine with equivariant one-label maps. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition

open private amplitude_bounded_smul from QG.Scalar.Scattering.Products.PoleSingleTest

variable {c : Constants} {x : Realized c}

/-- A bounded linear amplitude prescription equivariant for spatial translations
intertwines every bounded Borel spatial multiplier. -/
theorem oneLabel_spatial_multiplier (p : Packets x) (D : Amp → x.H.E)
    (hLinear : ∀ g h, Amplitude g → Amplitude h → ∀ a : ℂ,
      D (a • g + h) = a • D g + D h)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ g, Amplitude g → ‖D g‖ ≤ C * normAmp g)
    (hSpatial : ∀ y g, Amplitude g →
      freeTranslation x (0,y) (D g) = D (spaceAmp y g))
    {b : Space3 → ℂ} (hb : IsBoundedBorel b) {g : Amp} (hg : Amplitude g) :
    D (fun k => b (c.hbar • k) • g k) = x.F.charge.bounded (fun P => b P.2) (D g) := by
  obtain ⟨T, _, hT, hProjection⟩ := exists_singleOperator p D hLinear hC hBound
  have hTSpatial : ∀ y v, T (freeTranslation x (0,y) v) =
      freeTranslation x (0,y) (T v) := by
    apply singleOperator_spatial p T hProjection
    intro y a ha
    let M := RadialMotion.spatial y
    change T (M.act x (p.single a)) = M.act x (T (p.single a))
    rw [M.single p ha, hT _ (M.label_valid ha), hT a ha]
    exact (hSpatial y a ha).symm
  have hMul : Amplitude (fun k => b (c.hbar • k) • g k) :=
    amplitude_bounded_smul (Boson.bb_comp hb (measurable_const_smul _)) hg
  have hCharge : x.F.charge.bounded (fun P => b P.2) (p.single g) =
      p.single (fun k => b (c.hbar • k) • g k) :=
    single_bounded_charge p (Boson.bb_comp hb measurable_snd) hg
  calc
    _ = T (p.single (fun k => b (c.hbar • k) • g k)) := (hT _ hMul).symm
    _ = T (x.F.charge.bounded (fun P => b P.2) (p.single g)) := congrArg T hCharge.symm
    _ = _ := (spatial_op_commute T hTSpatial hb (p.single g)).trans
      (congrArg (x.F.charge.bounded (fun P => b P.2)) (hT g hg))

/-- Free flight of a single input label becomes the norm of the total spatial
momentum in the output charge symbol. -/
theorem oneLabel_freeFlight (p : Packets x) (D : Amp → x.H.E)
    (hLinear : ∀ g h, Amplitude g → Amplitude h → ∀ a : ℂ,
      D (a • g + h) = a • D g + D h)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ g, Amplitude g → ‖D g‖ ≤ C * normAmp g)
    (hSpatial : ∀ y g, Amplitude g →
      freeTranslation x (0,y) (D g) = D (spaceAmp y g))
    (t : ℝ) {g : Amp} (hg : Amplitude g) :
    D (freeFlight t g) = x.F.charge.bounded (fun P : Four => forward c.hbar t ‖P.2‖) (D g) := by
  let b (k : Space3) := forward c.hbar t ‖k‖
  have hb : IsBoundedBorel b :=
    Boson.bb_comp (f := forward c.hbar t) (g := (norm : Space3 → ℝ))
      (forwardBB c.hbar t) continuous_norm.measurable
  have hFlight : (fun k => b (c.hbar • k) • g k) = freeFlight t g := by
    funext k i
    have hArg : t * ‖c.hbar • k‖ / c.hbar = t * ‖k‖ := by
      rw [norm_smul, Real.norm_of_nonneg c.quantum.le, mul_left_comm t, mul_div_cancel_left₀ _ c.quantum.ne']
    simp only [b, forward, Pi.smul_apply, smul_eq_mul, freeFlight, hArg]
  rw [← hFlight]
  exact oneLabel_spatial_multiplier p D hLinear hC hBound hSpatial hb hg

theorem cutMark_freeFlight (p : Packets x) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B) (j : MarkKind) (t : ℝ)
    {g : Amp} (hg : Amplitude g) :
    cutMark (lateShear c) S B j (freeFlight t g) =
      x.F.charge.bounded (fun P : Four => forward c.hbar t ‖P.2‖)
        (cutMark (lateShear c) S B j g) := by
  have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
  exact oneLabel_freeFlight p (cutMark (lateShear c) S B j)
    (cutMark_linear (lateShear c) S B j) (C := 17/16) (by norm_num)
    (fun _ h => cutMark_norm p S B hF j h)
    (fun y _ h => cutMark_motion (lateShear c) S B hx (.spatial y) j h) t hg

theorem spectral_cutMark_freeFlight {f : Factors x} (p : Packets x) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = (lateShear c).boundary S B) (ha : Assigned x f)
    (j : MarkKind) (t : ℝ) {g : Amp} (hg : Amplitude g) :
    x.energyMap (x.J (cutMark (lateShear c) S B j (freeFlight t g))) =
      x.F.charge.bounded (fun P : Four => forward c.hbar t ‖P.2‖)
        (x.energyMap (x.J (cutMark (lateShear c) S B j g))) := by
  have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
  refine oneLabel_freeFlight p (fun g => x.energyMap (x.J (cutMark (lateShear c) S B j g)))
    ?_ (C := 17/16) (by norm_num) ?_ ?_ t hg
  · intro a b ha hb z
    simp only [cutMark_linear (lateShear c) S B j a b ha hb, map_smul, map_add]
  · intro a h
    rw [x.energyMap.norm_map, x.J.norm_map]
    exact cutMark_norm p S B hF j h
  · intro y a h
    let M := RadialMotion.spatial y
    change M.act x (x.energyMap (x.J (cutMark (lateShear c) S B j a))) =
      x.energyMap (x.J (cutMark (lateShear c) S B j (M.label a)))
    rw [spectralProduct_motion ha M, cutMark_motion (lateShear c) S B hx M j h]

end QG.Scalar.Scattering
