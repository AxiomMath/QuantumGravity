import QG.Scalar.BlackHoles.Evaporation.Clock.ClockRestore
import QG.Canonical.BlackHoles.PolygonView

/-! The coherent signed live radial inverse on the original occupied
polygon output. Spectators are carried by arbitrary Hilbert vectors. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Evaporation.ClockResidentInverse

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView (Chart Shapes)

variable {s : IdleLaw.Setting} (p : Packed s)
  {μ : Measure Mat3} {shape : Shape41 → Order}
  {chart : Chart s μ shape} (M : Shapes chart p)

abbrev Address (p : Packed s) := Σ j : Fin p.bins, Fin (p.size j)

/-- The full physical section for a fixed arm and frame sign. -/
def profile (a : Fin 2) (e : QG.Canonical.PartnerFrame.Signs)
    (j : Address p) (ζ : ℝ) (y : Shape41) : ℂ :=
  p.pulse j.1 ζ * M.live a e j.1 j.2 y

theorem pulse_norm_sq (j : Fin p.bins) : (∫ ζ, ‖p.pulse j ζ‖ ^ 2) = 1 := by
  have h := (p.middle j).1.2
  unfold waveGram at h
  have he (ζ : ℝ) : conj (p.pulse j ζ) * p.pulse j ζ = ((‖p.pulse j ζ‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.conj_mul' _).trans (Complex.ofReal_pow _ _).symm
  simp_rw [he] at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at h
  · apply Complex.ofReal_injective
    simpa only [integral_complex_ofReal, Complex.ofReal_one] using h
  · intro ζ hζ
    have hz : p.pulse j ζ = 0 := by
      by_contra hn
      exact hζ ((p.middle j).1.1.2.2 (subset_tsupport _ hn))
    simp [hz]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Normalized supported polygon shapes extract exactly one live
coefficient from the coherent sum, for any spectator input vectors. -/
theorem pair_eq (a : Fin 2) (e : QG.Canonical.PartnerFrame.Signs)
    (w : Address p → E) (j : Address p) :
    (∫ ζ, ∫ y, conj (profile p M a e j ζ y) •
      (∑ k : Address p, profile p M a e k ζ y • w k)) = w j := by
  have hpoint (ζ : ℝ) (y : Shape41) :
      conj (profile p M a e j ζ y) •
        (∑ k : Address p, profile p M a e k ζ y • w k) =
        (((‖p.pulse j.1 ζ‖ ^ 2 * ‖M.live a e j.1 j.2 y‖ ^ 2 : ℝ)) : ℂ) • w j := by
    rw [Finset.smul_sum, Finset.sum_eq_single j]
    · rw [smul_smul, Complex.conj_mul', profile, norm_mul, ← Complex.ofReal_pow, mul_pow]
    · intro k _ hkj
      have hd := (M.liveLaw a e j.1 j.2).2.2.2.2 k.1 k.2 hkj.symm
      have hzero : M.live a e j.1 j.2 y = 0 ∨ M.live a e k.1 k.2 y = 0 := by
        by_cases h : M.live a e j.1 j.2 y = 0
        · exact .inl h
        · right
          by_contra hk
          exact Set.disjoint_left.mp hd (subset_tsupport _ h) (subset_tsupport _ hk)
      rcases hzero with h | h <;> simp [profile, h]
    · simp
  simp_rw [hpoint, Complex.ofReal_mul, ← smul_smul]
  simp_rw [integral_smul, integral_smul_const, integral_complex_ofReal,
    (M.liveLaw a e j.1 j.2).2.1, Complex.ofReal_one, one_smul]
  rw [pulse_norm_sq, Complex.ofReal_one, one_smul]

/-- Opposite signed sections cannot contribute to an inverse integral. The
sign tag belongs to the physical shape itself. -/
theorem profile_sign_zero (a : Fin 2) {e e' : QG.Canonical.PartnerFrame.Signs}
    (hne : e ≠ e') (j k : Address p) (ζ : ℝ) (y : Shape41) :
    conj (profile p M a e j ζ y) * profile p M a e' k ζ y = 0 := by
  by_cases h : M.live a e j.1 j.2 y = 0
  · simp [profile, h]
  · have hz : M.live a e' k.1 k.2 y = 0 := by
      by_contra hn
      exact hne (((M.liveLaw a e j.1 j.2).2.2.2.1 y (subset_tsupport _ h)).2.1.symm.trans
        ((M.liveLaw a e' k.1 k.2).2.2.2.1 y (subset_tsupport _ hn)).2.1)
    simp [profile, hz]

/-- Read one signed coefficient from the full coherent polygon column,
including all the other sign branches. -/
theorem pair_signs_eq (a : Fin 2) (e : QG.Canonical.PartnerFrame.Signs)
    (w : QG.Canonical.PartnerFrame.Signs → Address p → E) (j : Address p) :
    (∫ ζ, ∫ y, conj (profile p M a e j ζ y) •
      (∑ d : QG.Canonical.PartnerFrame.Signs,
        ∑ k : Address p, profile p M a d k ζ y • w d k)) = w e j := by
  have hp (ζ : ℝ) (y : Shape41) :
      conj (profile p M a e j ζ y) •
        (∑ d : QG.Canonical.PartnerFrame.Signs,
          ∑ k : Address p, profile p M a d k ζ y • w d k) =
      conj (profile p M a e j ζ y) •
        (∑ k : Address p, profile p M a e k ζ y • w e k) := by
    rw [Finset.smul_sum, Finset.sum_eq_single e]
    · intro d _ hd
      simp only [Finset.smul_sum, smul_smul, profile_sign_zero p M a hd.symm, zero_smul,
        Finset.sum_const_zero]
    · simp
  simp_rw [hp]
  exact pair_eq p M a e (w e) j

section Link

open QG.Canonical.BH.IdleLaw (Table Placement Chart Link Live radialInverse)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {P : Body.Calibration b} {Y : Body.Assignment f P}
  {T : Table B} {D : Placement Y T} {L : QG.Canonical.BH.IdleLaw.Chart D}
  (N : Link D L) (key : Live B)

/-- The installed resident inverse reconstructs the input on every
retained radial column, including coherent superpositions with
different spectator vectors. The only input is the actual view identity. -/
theorem radialInverse_eq (a : Fin 2) (m n : ℕ) (g : Mat3)
    (e : QG.Canonical.PartnerFrame.Signs) (k : Space3) (η : ℝ) (v : x.H.E)
    (w : QG.Canonical.PartnerFrame.Signs → Address (T.atKey key).packed → x.H.E)
    (hread : ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
      (N.image key).view (.resident a m n) v (g, k, ζ, y) =
        ∑ d : QG.Canonical.PartnerFrame.Signs, ∑ j : Address (T.atKey key).packed,
          profile (T.atKey key).packed (T.atKey key).polygonShapes a d j ζ y • w d j) :
    radialInverse N key (.resident a m n) g e k η v =
      ∑ j, ∑ l, (T.atKey key).packed.v j l η • w e ⟨j, l⟩ := by
  unfold radialInverse
  dsimp only
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  rw [← pair_signs_eq (T.atKey key).packed (T.atKey key).polygonShapes a e w ⟨j, l⟩]
  apply integral_congr_ae
  filter_upwards [hread] with ζ hζ
  apply integral_congr_ae
  filter_upwards [hζ] with y hy
  rw [hy]
  rfl

end Link

end QG.Scalar.Evaporation.ClockResidentInverse
