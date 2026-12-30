import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOneParticle
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

/-! The common dilation interacts exactly with physical flights and occupation banks. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingDilationOrbit

open PressureFillingDilation (momentumDilation)
open PressureFillingNeutralSpectral (translation)
open PressureFillingOneParticle (physicalAmp)
open PressureFillingWeylHilbert (ComponentSpace)
open QG.Scalar.Microscopic (visitSectors visitOccupationVector visitOccupationVector_coherent)
open private smul_four_measurable dilation_transported from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
open private actualSectors expVec_eq from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral

variable {c : Constants} (x : Realized c)

/-- The actual translation orbit after dilation is the dilation of the
original orbit at the correspondingly increased translation address. -/
theorem translations_dilation {s : ℝ} (hs : 0 < s) (a : Four) (v : x.H.E) :
    translations x.F.charge c.hbar a (momentumDilation x s v) =
      momentumDilation x s (translations x.F.charge c.hbar (s • a) v) := by
  have he : character c.hbar a ∘ (fun q : Four => s • q) = character c.hbar (s • a) := by
    funext q
    simp only [Function.comp_apply, character, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, real_inner_smul_left, real_inner_smul_right]
    congr 2
    ring_nf
  have h := transportBounded (dilation_transported x hs) (charBB c.hbar a) v
  rw [marginalBounded _ (smul_four_measurable s) (charBB c.hbar a), he, ← translations_spectral,
    ← translations_spectral] at h
  exact h.symm

/-- Dilation scales the free time on the original vector by the momentum factor. -/
theorem free_dilation {s : ℝ} (hs : 0 < s) (t : ℝ) (v : x.H.E) :
    x.F.free t (momentumDilation x s v) = momentumDilation x s (x.F.free (s * t) v) := by
  rw [← translations_time x.F t, ← translations_time x.F (s * t)]
  simpa only [Prod.smul_mk, smul_eq_mul, mul_neg, smul_zero] using
    translations_dilation x hs (-t, 0) v

/-- The same scaling law for the realized comoving spatial translation. -/
theorem translation_dilation {s : ℝ} (hs : 0 < s) (z : Space3) (v : x.H.E) :
    translation x z (momentumDilation x s v) = momentumDilation x s (translation x (s • z) v) := by
  change translations x.F.charge c.hbar (0, (-c.length) • z) (momentumDilation x s v) =
    momentumDilation x s (translations x.F.charge c.hbar (0, (-c.length) • (s • z)) v)
  rw [translations_dilation x hs]
  simp only [Prod.smul_mk, smul_zero, smul_comm s (-c.length) z]

private theorem dilated_bank_orthonormal {κ : Type} [DecidableEq κ] {s : ℝ} (hs : 0 < s)
    (f : κ → Amp) (hf : ∀ i j, pairAmp (f i) (f j) = if i = j then 1 else 0) (i j : κ) :
    pairAmp (dilate s⁻¹ (f i)) (dilate s⁻¹ (f j)) = if i = j then 1 else 0 := by
  rw [dilate_pair (inv_pos.mpr hs), hf]

/-- The dilation acts on all particles of an original occupation column,
with its occupation numbers and normalization preserved. -/
theorem dilation_visitOccupation {κ : Type} [DecidableEq κ] {s : ℝ} (hs : 0 < s)
    (f : κ → Amp) (hv : ∀ i, Amplitude (f i))
    (ho : ∀ i j, pairAmp (f i) (f j) = if i = j then 1 else 0) (m : κ →₀ ℕ) :
    momentumDilation x s (visitOccupationVector (visitSectors x) f hv ho m) =
      visitOccupationVector (visitSectors x) (fun i => dilate s⁻¹ (f i))
        (fun i => dilate_valid (inv_pos.mpr hs) (hv i)) (dilated_bank_orthonormal hs f ho) m := by
  let S := visitSectors x
  let g (i : κ) := dilate s⁻¹ (f i)
  let hg (i : κ) := dilate_valid (inv_pos.mpr hs) (hv i)
  let hgo := dilated_bank_orthonormal hs f ho
  let V := visitOccupationVector S f hv ho m
  let W := visitOccupationVector S g hg hgo m
  change momentumDilation x s V = W
  apply eqByTotal S.total
  rintro ⟨e, he⟩
  change ⟪S.expVec e, momentumDilation x s V⟫_ℂ = ⟪S.expVec e, W⟫_ℂ
  rw [← (x.F.scaling s).inner_map_map, momentumDilation, LinearIsometryEquiv.apply_symm_apply]
  have hExp : x.F.scaling s (S.expVec e) = S.expVec (dilate s e) := by
    change x.F.scaling s ((actualSectors x).expVec e) = (actualSectors x).expVec (dilate s e)
    rw [← expVec_eq x he, x.F.scalingLaw s hs e he, expVec_eq x (dilate_valid hs he)]
  rw [hExp]
  change ⟪S.expVec (dilate s e), visitOccupationVector S f hv ho m⟫_ℂ =
    ⟪S.expVec e, visitOccupationVector S g hg hgo m⟫_ℂ
  rw [visitOccupationVector_coherent S f hv ho _ (dilate_valid hs he),
    visitOccupationVector_coherent S g hg hgo _ he]
  have hPair (i : κ) : pairAmp (f i) (dilate s e) = pairAmp (g i) e := by
    rw [← dilate_pair hs (g i) e, show dilate s (g i) = f i from dilate_inverse hs _]
  simp only [hPair]

/-- Increasing all momenta by `s` transports the same one-particle coordinate
into the physical position chart of length `a / s`. -/
theorem dilation_physicalAmp {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (u : ComponentSpace Component) :
    dilate s⁻¹ (physicalAmp a u) = physicalAmp (a / s) u := by
  have hFactor : s⁻¹ * (a / (2 * Real.pi)) = a / s / (2 * Real.pi) := by ring
  have hReverse : (a / (2 * Real.pi)) * s⁻¹ = a / s / (2 * Real.pi) := by ring
  have hPow : (s⁻¹ * (a / (2 * Real.pi))) ^ (3 / 2 : ℝ) =
      s⁻¹ ^ (3 / 2 : ℝ) * (a / (2 * Real.pi)) ^ (3 / 2 : ℝ) :=
    Real.mul_rpow (inv_nonneg.mpr hs.le) (by positivity)
  ext k j
  simp only [physicalAmp, dilate, smul_smul, ← mul_assoc, ← Complex.ofReal_mul,
    ← hPow, hFactor, hReverse]

end QG.Scalar.Binding.PressureFillingDilationOrbit
