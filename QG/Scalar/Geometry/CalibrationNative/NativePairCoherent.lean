import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairRemoval
import QG.Canonical.BlackHoles.FractionSymbol
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairContract
import QG.Boson.Removal.Normal
import QG.Boson.LegActions
import QG.Boson.WhiteActions

/-! Exact translated two-leg contraction on the original Fock coherent columns. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry.NativePairCoherent

open ScalarModel Boson Removal QG.Scalar.Fields
open private modesEquiv modesEquiv_preserving modeMeasure from QG.Boson.Removal.Modes
open private regularPairContract_ae from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairContract

private theorem modePairIntegral {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (∫ a : Space3 × Component, conj (f a.1 a.2) * g a.1 a.2 ∂modeMeasure) = pairAmp f g := by
  let e := (MeasurableEquiv.piUnique (fun _ : Fin 1 => Space3 × Component)).symm.trans
    (modesEquiv 1)
  have he : MeasurePreserving e modeMeasure (dm 1) :=
    (modesEquiv_preserving 1).comp ((measurePreserving_piUnique
      (fun _ : Fin 1 => modeMeasure)).symm (MeasurableEquiv.piUnique _))
  have hmem {p : Amp} (hp : Amplitude p) :
      MemLp (fun a : Space3 × Component => p a.1 a.2) 2 modeMeasure := by
    convert (modeProd_memLp (d := 1) hp).comp_measurePreserving he using 1
    funext a
    simp only [Function.comp_apply, modeProd, Fin.prod_univ_one]
    rfl
  have hint : Integrable (fun a : Space3 × Component => conj (f a.1 a.2) * g a.1 a.2)
      modeMeasure := (hmem hf).star.integrable_mul (hmem hg)
  rw [modeMeasure, integral_prod _ hint]
  simp only [integral_count, pairAmp]

/-- Both removed modes separate with their full complex one-particle pairings. -/
theorem pairProbe_integral {f g z : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hz : Amplitude z) :
    (∫ a : Modes 2, regularPairProbe f g a * modeProd z a ∂dm 2) =
      pairAmp f z * pairAmp g z := by
  let F (a : Space3 × Component) := conj (f a.1 a.2) * z a.1 a.2
  let G (a : Space3 × Component) := conj (g a.1 a.2) * z a.1 a.2
  rw [← modePairIntegral hf hz, ← modePairIntegral hg hz]
  change _ = (∫ a, F a ∂modeMeasure) * ∫ a, G a ∂modeMeasure
  rw [← integral_prod_mul]
  let e := (modesEquiv 2).symm.trans
    (MeasurableEquiv.finTwoArrow : (Fin 2 → Space3 × Component) ≃ᵐ _)
  have h : MeasurePreserving e (dm 2) (modeMeasure.prod modeMeasure) :=
    (measurePreserving_finTwoArrow modeMeasure).comp
      ((modesEquiv_preserving 2).symm (modesEquiv 2))
  rw [← h.integral_comp' (fun a => F a.1 * G a.2)]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by
    change regularPairProbe f g a * modeProd z a = F (a.1 0, a.2 0) * G (a.1 1, a.2 1)
    simp only [regularPairProbe, modeProd, Fin.prod_univ_two, F, G, map_mul]
    ring

/-- A scalar cutoff on the incoming occupation shifts by two after removal.
At the original coherent vectors this keeps the same surviving exponential sector. -/
theorem pairCutoff_coherent_wave {H : Hilbert} (S : Sectors H) {f g z : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hz : Amplitude z)
    (T : Op H) (t : ℕ → ℂ)
    (hT : ∀ m, S.wave m (T (S.expVec z)) =ᵐ[volume] t m • S.wave m (S.expVec z))
    (n : ℕ) :
    ∀ᵐ q : Shell n ∂volume, ∀ p : Spins n,
      (∫ a : Modes 2, regularPairProbe f g a *
        raw (S.wave (2 + n) (T (S.expVec z))) a (q,p) ∂dm 2) =
      (pairAmp f z * pairAmp g z * t (2 + n)) * exponentialSector z n q p := by
  have hRaw : ∀ᵐ a : Modes 2 × Modes n ∂(dm 2).prod (dm n),
      raw (S.wave (2 + n) (T (S.expVec z))) a.1 a.2 =
        modeProd z a.1 * (t (2 + n) * exponentialSector z n a.2.1 a.2.2) := by
    filter_upwards [ae_join (d := 2) (hT (2 + n)),
      raw_coherent_ae (d := 2) (n := n) S hz] with a ha hr
    have hs : raw (S.wave (2 + n) (T (S.expVec z))) a.1 a.2 =
        t (2 + n) * raw (S.wave (2 + n) (S.expVec z)) a.1 a.2 := by
      simp only [raw, ha, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hs, hr]
    ring
  filter_upwards [regularPairContract_ae (P := fun a x =>
    raw (S.wave (2 + n) (T (S.expVec z))) a x =
      modeProd z a * (t (2 + n) * exponentialSector z n x.1 x.2)) hRaw] with q hq
  intro p
  calc
    _ = ∫ a : Modes 2, (regularPairProbe f g a * modeProd z a) *
        (t (2 + n) * exponentialSector z n q p) ∂dm 2 := by
      apply integral_congr_ae
      filter_upwards [hq p] with a ha
      rw [ha, mul_assoc]
    _ = _ := by
      rw [integral_mul_const, pairProbe_integral hf hg hz]
      ring

private theorem translate_eq_spaceAmp (y : Space3) (p : Amp) :
    DS.translate y p = spaceAmp y p := by
  funext k a
  simp only [DS.translate, spaceAmp, cis, Pi.smul_apply, smul_eq_mul, real_inner_comm k y]
  push_cast
  ring_nf

theorem translate_valid (y : Space3) {p : Amp} (hp : Amplitude p) :
    Amplitude (DS.translate y p) := by
  rw [translate_eq_spaceAmp]
  exact space_valid _ hp

/-- Moving the two probe legs by inverse translation evaluates the same probe
power as translating the incoming amplitude. -/
theorem pairAmp_translate_probe (p z : Amp) (y : Space3) :
    pairAmp (DS.translate (-y) p) z = pairAmp p (DS.translate y z) := by
  simp only [translate_eq_spaceAmp]
  rw [← space_pair y (spaceAmp (-y) p) z, space_inverse]

private theorem dilate_translate_native (L : ℝ) (y : Space3) (p : Amp) :
    dilate L (DS.translate y p) = DS.translate (L • y) (dilate L p) := by
  funext k a
  simp only [dilate, DS.translate, real_inner_smul_left, real_inner_smul_right,
    Pi.smul_apply, smul_eq_mul, cis]
  ring_nf

/-- The physical modes and physical translations use the same isometric
dilation as the installed coherent vector. Its intensity cancels one factor
of the divided scale on each removed leg. -/
theorem native_pairAmp {L : ℝ} (hL : 0 < L) (r : ℝ) (y : Space3) (p z : Amp) :
    pairAmp (DS.translate (-(L • y)) (dilate L p)) (r • dilate L z) =
      (r : ℂ) * pairAmp p (DS.translate y z) := by
  change pairAmp (DS.translate (-(L • y)) (dilate L p)) ((r : ℂ) • dilate L z) = _
  rw [← smul_neg, ← dilate_translate_native L, pair_smul_right, dilate_pair hL,
    pairAmp_translate_probe]

/-- Summing the squared complex eigenvalues of the two divided legs
gives the prescribed squared unprojected probe power. -/
theorem native_pairWeight {s : BH.Schedule} {j : ℕ}
    (S : QG.Canonical.BH.FractionSymbol.Stage s j) {L r : ℝ} (hL : 0 < L) (hr : r ≠ 0)
    (y : Space3) (z : Amp) :
    (∑ i, ∑ k, ‖(pairAmp (DS.translate (-(L • y)) (dilate L (S.probe i)))
             (r • dilate L z) *
          pairAmp (DS.translate (-(L • y)) (dilate L (S.probe k)))
             (r • dilate L z)) / ((r : ℂ) ^ 2)‖ ^ 2) =
      QG.Canonical.BH.FractionSymbol.probePower S.probe (DS.translate y z) ^ 2 := by
  have hscalar (i : Fin S.count) :
      pairAmp (S.probe i) (QG.Canonical.BH.FractionSymbol.scalar (DS.translate y z)) =
        pairAmp (S.probe i) (DS.translate y z) := by
    unfold pairAmp
    apply integral_congr_ae
    exact ae_of_all _ fun q => Finset.sum_congr rfl fun a _ => by
      cases a with
      | inl b =>
        have h := congrFun (congrFun (S.probes i).2 q) (Sum.inl b)
        change 0 = S.probe i q (Sum.inl b) at h
        rw [← h]
        simp
      | inr b =>
        cases b
        rfl
  simp only [QG.Canonical.BH.FractionSymbol.probePower, hscalar, native_pairAmp hL]
  conv_rhs => rw [pow_succ, pow_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_pow, ← norm_mul]
  congr 2
  field_simp [Complex.ofReal_ne_zero.mpr hr]

end QG.Scalar.Geometry.NativePairCoherent
