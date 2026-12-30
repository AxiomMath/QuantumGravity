import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularCubic

/-! Hamiltonian shift and inverse for the fixed annular cubic. -/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 2048

/-- The same fixed annulus on a single physical amplitude leg. -/
def regularEnergyAnnularBand (lo hi : ℝ) : Set Space3 :=
  (fun k : Space3 => ‖k‖) ⁻¹' Icc lo hi

private theorem regularEnergyAnnularBand_measurable (lo hi : ℝ) :
    MeasurableSet (regularEnergyAnnularBand lo hi) := measurableSet_Icc.preimage measurable_norm

private theorem regularEnergyAnnularMask_amplitude {U : Set Space3} (hU : MeasurableSet U)
    {f : Amp} (hf : Amplitude f) : Amplitude (U.indicator f) := by
  refine ⟨fun i => ?_, ?_⟩
  · convert (hf.1 i).indicator hU.nullMeasurableSet using 1
    funext k
    by_cases hk : k ∈ U <;> simp [indicator, hk]
  · filter_upwards [hf.2] with k hk
    by_cases hm : k ∈ U
    · simpa only [indicator_of_mem hm] using hk
    · rw [indicator_of_notMem hm]
      exact screen_zero k

private theorem regularEnergyAnnularTail_real (lo hi : ℝ) (w : realFrameSpace) :
    RealSection ((regularEnergyAnnularBand lo hi)ᶜ.indicator (frameRep w)) := by
  let U := (regularEnergyAnnularBand lo hi)ᶜ
  refine ⟨regularEnergyAnnularMask_amplitude (regularEnergyAnnularBand_measurable lo hi).compl
    (frameRep_real w).1, ?_⟩
  filter_upwards [(frameRep_real w).2] with k hk
  have hn : -k ∈ U ↔ k ∈ U := by simp [U, regularEnergyAnnularBand]
  change realMate (U.indicator (frameRep w)) k = U.indicator (frameRep w) k
  by_cases hm : k ∈ U
  · funext i
    simpa only [realMate, indicator_of_mem hm, indicator_of_mem (hn.mpr hm)]
      using congrFun hk i
  · funext i
    simp [realMate, indicator_of_notMem hm, indicator_of_notMem (mt hn.mp hm)]

variable {c : Constants} {lo hi : ℝ}

private theorem regularEnergyAnnularTail_test (A : RegularEnergyAnnularCubic c lo hi)
    (u v t : realFrameSpace) {w : Amp}
    (ht : frameRep t =ᵐ[volume] (regularEnergyAnnularBand lo hi)ᶜ.indicator w) :
    A.form u v t = 0 := by
  rw [A.eval]
  have hz (a : Spins 3) : (∫ p, spinTriple (a 0) (a 1) (a 2)
      (fun k => A.symbol k a) (frameRep u) (frameRep v) (frameRep t) p) = 0 := by
    rw [integral_congr_ae (spinTriple_congr_ae (a 0) (a 1) (a 2) (fun k => A.symbol k a)
      EventuallyEq.rfl EventuallyEq.rfl ht), ← integral_zero (α := Space3 × Space3) (G := ℂ)]
    apply integral_congr_ae
    refine .of_forall fun p => ?_
    by_cases hp : planeTriple p (2 : Fin 3) ∈ regularEnergyAnnularBand lo hi
    · have he : planeTriple p (2 : Fin 3) ∉ (regularEnergyAnnularBand lo hi)ᶜ := by
        simpa using hp
      change -p.1 - p.2 ∉ (regularEnergyAnnularBand lo hi)ᶜ at he
      simp [spinTriple, indicator_of_notMem he]
    · have hs : planeTriple p ∉ regularEnergyAnnularShell lo hi := fun h => hp (h 2)
      simp [spinTriple, A.support _ hs]
  simp [hz]

private theorem regularEnergyAnnularTail_inner (w t : realFrameSpace)
    (ht : frameRep t =ᵐ[volume] (regularEnergyAnnularBand lo hi)ᶜ.indicator (frameRep w)) :
    ⟪w, t⟫_ℝ = ⟪t, t⟫_ℝ := by
  rw [realFrame_inner_rep, realFrame_inner_rep, realFrame_pair_congr EventuallyEq.rfl ht,
    realFrame_pair_congr ht ht]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  by_cases hk : k ∈ (regularEnergyAnnularBand lo hi)ᶜ <;> simp [hk]

private def regularEnergyRepresent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E →L[ℝ] ℝ) : E := (InnerProductSpace.toDual ℝ E).symm F

private theorem regularEnergyRepresent_inner {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (F : E →L[ℝ] ℝ) (v : E) :
    ⟪regularEnergyRepresent F,v⟫_ℝ = F v := InnerProductSpace.toDual_symm_apply

/-- The Riesz representative of the cubic contraction in the real
commuting momentum frame. The coefficient uses the physical symplectic
form `2 ħ Im⟨·,·⟩`. -/
def regularEnergyAnnularRiesz (A : RegularEnergyAnnularCubic c lo hi)
    (u v : realFrameSpace) : realFrameSpace :=
  regularEnergyRepresent (E := ↥realFrameSpace) ((3 / c.hbar) • A.form u v)

theorem regularEnergyAnnularRiesz_inner (A : RegularEnergyAnnularCubic c lo hi)
    (u v t : realFrameSpace) :
    ⟪regularEnergyAnnularRiesz A u v, t⟫_ℝ = (3 / c.hbar) * A.form u v t := by
  exact regularEnergyRepresent_inner (E := ↥realFrameSpace)
    ((3 / c.hbar) • A.form u v) t

private theorem regularEnergyAnnularRiesz_support (A : RegularEnergyAnnularCubic c lo hi)
    (u v : realFrameSpace) :
    ∀ᵐ k ∂volume, k ∉ regularEnergyAnnularBand lo hi →
      frameRep (regularEnergyAnnularRiesz A u v) k = 0 := by
  let w := regularEnergyAnnularRiesz A u v
  let f := (regularEnergyAnnularBand lo hi)ᶜ.indicator (frameRep w)
  let t := realFrameOfAmp f (regularEnergyAnnularTail_real lo hi w)
  have ht : frameRep t =ᵐ[volume] f := realFrameOfAmp_rep _ _
  have hwt : ⟪w,t⟫_ℝ = 0 := by
    rw [regularEnergyAnnularRiesz_inner, regularEnergyAnnularTail_test A u v t ht, mul_zero]
  have ht₀ : t = 0 := by
    rw [regularEnergyAnnularTail_inner w t ht, real_inner_self_eq_norm_sq] at hwt
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hwt)
  have hf : f =ᵐ[volume] 0 := ht.symm.trans <| ht₀ ▸ realFrame_rep_zero
  filter_upwards [hf] with k hk hr
  change (regularEnergyAnnularBand lo hi)ᶜ.indicator (frameRep w) k = (0 : Amp) k at hk
  rw [indicator_of_mem (show k ∈ (regularEnergyAnnularBand lo hi)ᶜ from hr)] at hk
  exact hk

/-- Output the Riesz gradient in the conjugate configuration coordinates,
with the exact annular output representative. -/
def regularEnergyAnnularShift (A : RegularEnergyAnnularCubic c lo hi) (z : Amp) : Amp :=
  (regularEnergyAnnularBand lo hi).indicator
    (configuration (regularEnergyAnnularRiesz A (shift z) (shift z)))

theorem regularEnergyAnnularShift_rep (A : RegularEnergyAnnularCubic c lo hi) (z : Amp) :
    regularEnergyAnnularShift A z =ᵐ[volume]
      configuration (regularEnergyAnnularRiesz A (shift z) (shift z)) := by
  filter_upwards [regularEnergyAnnularRiesz_support A (shift z) (shift z)] with k hk
  by_cases h : k ∈ regularEnergyAnnularBand lo hi
  · exact indicator_of_mem h _
  · unfold regularEnergyAnnularShift
    rw [indicator_of_notMem h]
    funext i
    have he := congrFun (hk h) i
    simp [configuration, undoScalar, he]

theorem regularEnergyAnnularShift_valid (A : RegularEnergyAnnularCubic c lo hi) (z : Amp) :
    Amplitude (regularEnergyAnnularShift A z) :=
  regularEnergyAnnularMask_amplitude (regularEnergyAnnularBand_measurable _ _)
    (config_valid _)

theorem regularEnergyAnnularShift_support (A : RegularEnergyAnnularCubic c lo hi)
    (z : Amp) (k : Space3) (hk : ‖k‖ ∉ Icc lo hi) :
    regularEnergyAnnularShift A z k = 0 :=
  indicator_of_notMem (show k ∉ regularEnergyAnnularBand lo hi from hk) _

theorem regularEnergyAnnularShift_commuting (A : RegularEnergyAnnularCubic c lo hi)
    (z : Amp) : shift (regularEnergyAnnularShift A z) = 0 :=
  (shift_congr (regularEnergyAnnularShift_valid A z) (config_valid _)
    (regularEnergyAnnularShift_rep A z)).trans (shift_config _)

/-- The two input legs of the projected gradient see only the original
annular restriction. -/
theorem regularEnergyAnnularShift_restrict (A : RegularEnergyAnnularCubic c lo hi)
    {z : Amp} (hz : Amplitude z) :
    regularEnergyAnnularShift A z =
      regularEnergyAnnularShift A ((regularEnergyAnnularBand lo hi).indicator z) := by
  let B := regularEnergyAnnularBand lo hi
  let f := B.indicator z
  let g := Bᶜ.indicator z
  have hF := regularEnergyAnnularMask_amplitude (regularEnergyAnnularBand_measurable lo hi) hz
  have hG := regularEnergyAnnularMask_amplitude (regularEnergyAnnularBand_measurable lo hi).compl hz
  have hsplit : z = f + g := by
    funext k
    by_cases h : k ∈ B <;> simp [f, g, h]
  have hTail : frameRep (shift g) =ᵐ[volume] Bᶜ.indicator (shiftAmp g) := by
    apply (shift_rep hG).trans
    refine .of_forall fun k => ?_
    by_cases hk : k ∈ B
    · have hn : -k ∈ B := by simpa [B, regularEnergyAnnularBand] using hk
      have he : k ∉ (regularEnergyAnnularBand lo hi)ᶜ := not_not_intro hk
      have hne : -k ∉ (regularEnergyAnnularBand lo hi)ᶜ := not_not_intro hn
      rw [indicator_of_notMem (show k ∉ Bᶜ from he)]
      funext i
      simp [indicator_of_notMem he, indicator_of_notMem hne, shiftAmp, rotateScalar,
        realMate, signAmp, undoScalar]
    · exact (indicator_of_mem (show k ∈ Bᶜ from hk) _).symm
  have hTail' (u v : realFrameSpace) : A.form u v (shift g) = 0 :=
    regularEnergyAnnularTail_test A u v (shift g) hTail
  have hL : shift z = shift f + shift g := (congrArg shift hsplit).trans (shift_add hF hG)
  have hE : A.form (shift z) (shift z) = A.form (shift f) (shift f) := by
    ext d
    rw [hL]
    simp only [map_add, add_apply,
      A.swap₂ (shift f) (shift g) d, A.swap₁ (shift g) (shift f) d,
      A.swap₂ (shift g) (shift g) d, hTail', add_zero]
  unfold regularEnergyAnnularShift regularEnergyAnnularRiesz
  rw [hE]

/-- The exact symplectic pairing with the projected Riesz shift is the
cubic's polarized directional derivative. -/
theorem regularEnergyAnnularShift_pairing (A : RegularEnergyAnnularCubic c lo hi)
    (z : Amp) {w : Amp} (hw : Amplitude w) :
    2 * c.hbar * (pairAmp (regularEnergyAnnularShift A z) w).im =
      3 * A.form (shift z) (shift z) (shift w) := by
  rw [realFrame_pair_congr (regularEnergyAnnularShift_rep A z) EventuallyEq.rfl]
  have he := shift_inner (regularEnergyAnnularRiesz A (shift z) (shift z)) hw
  rw [regularEnergyAnnularRiesz_inner] at he
  calc
    _ = c.hbar * ((3 / c.hbar) * A.form (shift z) (shift z) (shift w)) := by
      rw [he]
      ring
    _ = _ := by field_simp [c.quantum.ne']

def regularEnergyAnnularInverse (A : RegularEnergyAnnularCubic c lo hi) (z : Amp) : Amp :=
  z - regularEnergyAnnularShift A z

def regularEnergyAnnularForward (A : RegularEnergyAnnularCubic c lo hi) (z : Amp) : Amp :=
  z + regularEnergyAnnularShift A z

/-- The shift keeps the commuting momentum fixed, giving two-sided
pointwise inversion on the full valid amplitude space. -/
theorem regularEnergyAnnularInverse_inverse (A : RegularEnergyAnnularCubic c lo hi)
    {z : Amp} (hz : Amplitude z) :
    regularEnergyAnnularForward A (regularEnergyAnnularInverse A z) = z ∧
      regularEnergyAnnularInverse A (regularEnergyAnnularForward A z) = z := by
  have h₁ : shift (regularEnergyAnnularInverse A z) = shift z := by
    rw [regularEnergyAnnularInverse, shift_sub hz (regularEnergyAnnularShift_valid A z),
      regularEnergyAnnularShift_commuting, sub_zero]
  have h₂ : shift (regularEnergyAnnularForward A z) = shift z := by
    rw [regularEnergyAnnularForward, shift_add hz (regularEnergyAnnularShift_valid A z),
      regularEnergyAnnularShift_commuting, add_zero]
  constructor
  · unfold regularEnergyAnnularForward
    unfold regularEnergyAnnularShift at *
    rw [h₁]
    exact sub_add_cancel z _
  · unfold regularEnergyAnnularInverse
    unfold regularEnergyAnnularShift at *
    rw [h₂]
    exact add_sub_cancel_right z _

end QG.Scalar.Fields
