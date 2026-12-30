import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairRemoval

/-! Two consecutive physical annihilations are one normalized pair removal. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

open private countContract_rows countContract_ae from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract

private theorem wickWave_cast {H : Hilbert} (S : Sectors H) {n l : ℕ} (h : n = l)
    (v : H.E) (p : Shell l) (s : Spins l) :
    S.wave n v (p ∘ Fin.cast h) (s ∘ Fin.cast h) = S.wave l v p s := by
  subst l
  rfl

private theorem wickPairRaw_eq {H : Hilbert} (S : Sectors H) (m : ℕ)
    (u : H.E) (a b : Modes 1) (x : Modes m) :
    raw (S.wave (2+m) u) (join a b) x =
      (Real.sqrt (((1+m).factorial : ℝ) / m.factorial) : ℂ) *
        raw (S.wave (1+(1+m)) u) a (join b x) := by
  have h : 2 + m = 1 + (1 + m) := Nat.add_assoc 1 1 m
  have hw : S.wave (2+m) u (join (join a b) x).1 (join (join a b) x).2 =
      S.wave (1+(1+m)) u (join a (join b x)).1 (join a (join b x)).2 := by
    simp only [Removal.join, Fin.append_assoc]
    exact wickWave_cast S h u _ _
  rw [raw, raw, hw, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  congr 2
  rw [← h]
  field_simp

private theorem wickPairProbe_join (f g : Amp) (y : Space3) (a b : Modes 1) :
    cis (-⟪(join a b).1 0 + (join a b).1 1,y⟫_ℝ) * regularPairProbe f g (join a b) =
      relativeEntry_countProbe f y a * relativeEntry_countProbe g y b := by
  change cis (-⟪a.1 0 + b.1 0,y⟫_ℝ) * conj (f (a.1 0) (a.2 0) * g (b.1 0) (b.2 0)) = _
  simp only [relativeEntry_countProbe, inner_add_left, neg_add, map_mul, cis,
    Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private theorem wickPairProbe_product (f g : Amp) (hf : Amplitude f) (hg : Amplitude g)
    (y : Space3) : MemLp (fun p : Modes 1 × Modes 1 =>
      relativeEntry_countProbe f y p.1 * relativeEntry_countProbe g y p.2) 2 ((dm 1).prod (dm 1)) := by
  have hF := relativeEntry_countProbe_memLp hf y
  have hG := relativeEntry_countProbe_memLp hg y
  refine (memLp_two_iff_integrable_sq_norm (hF.aestronglyMeasurable.comp_fst.mul
    hG.aestronglyMeasurable.comp_snd)).mpr ?_
  simpa only [Pi.mul_apply, norm_mul, mul_pow] using
    (hF.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mul_prod
      (hG.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))

set_option maxHeartbeats 1400000 in
/-- With both probes evaluated at the same point, the two left removals
are the position transform of the joined physical pair, including its
factorial normalization and the untouched spectator measure. -/
theorem relativeEntry_wickPairProfile_wave {H : Hilbert} (S : Sectors H) (m : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (u : H.E) (y : Space3) :
    let A := relativeEntry_countAnnihilation S (1+m) (relativeEntry_countProbe_memLp hf y)
    let B := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hg y)
    S.wave m (B (A u)) =ᵐ[volume] fun q p =>
      regularPairPosition (regularPairProbe f g) (fun a => raw (S.wave (2+m) u) a (q,p)) y := by
  let F := relativeEntry_countProbe f y
  let G := relativeEntry_countProbe g y
  let A := relativeEntry_countAnnihilation S (1+m) (relativeEntry_countProbe_memLp hf y)
  let B := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hg y)
  let D := (Real.sqrt (((1+m).factorial : ℝ) / m.factorial) : ℂ)
  have hFirst := relativeEntry_countAnnihilation_wave S (1+m) (relativeEntry_countProbe_memLp hf y) u
  have hjoined := countContract_ae (P := fun b x =>
    S.wave (1+m) (A u) (join b x).1 (join b x).2 =
      relativeEntry_countContract F (S.wave (1+(1+m)) u) (join b x).1 (join b x).2)
    (ae_join (d := 1) (n := m) hFirst)
  filter_upwards [relativeEntry_countAnnihilation_wave S m (relativeEntry_countProbe_memLp hg y) (A u),
    hjoined, countContract_rows (d := 2) (n := m) (S.valid (2+m) u)] with q hq hA hRows
  funext s
  rw [hq]
  let x : Modes m := (q,s)
  let U (c : Modes 2) := cis (-⟪c.1 0 + c.1 1,y⟫_ℝ) *
    (regularPairProbe f g c * raw (S.wave (2+m) u) c x)
  let V (p : Modes 1 × Modes 1) := (F p.1 * G p.2) * raw (S.wave (2+m) u) (join p.1 p.2) x
  have hV : Integrable V ((dm 1).prod (dm 1)) :=
    (wickPairProbe_product f g hf hg y).integrable_mul ((hRows s).comp_measurePreserving (join_preserving 1 1))
  have hEquiv : MeasurePreserving (joinEquiv 1 1) ((dm 1).prod (dm 1)) (dm 2) := by
    simpa only [funext (joinEquiv_apply (d := 1) (n := 1)), Function.uncurry_def] using join_preserving 1 1
  change (∫ b, G b * raw (S.wave (1+m) (A u)) b x ∂dm 1) = ∫ c, U c ∂dm 2
  rw [← hEquiv.integral_comp' U]
  have hUV : U ∘ joinEquiv 1 1 = V := by
    funext p
    simp only [U, V, Function.comp_apply, joinEquiv_apply, ← mul_assoc, wickPairProbe_join]
    rfl
  rw [show (fun p => U (joinEquiv 1 1 p)) = V from hUV, integral_prod_symm _ hV]
  apply integral_congr_ae
  filter_upwards [hA s] with b hb
  have hb' : S.wave (1+m) (A u) (join b x).1 (join b x).2 =
      ∫ a, F a * raw (S.wave (1+(1+m)) u) a (join b x) ∂dm 1 := hb
  rw [raw, hb', ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by
    change G b * (D * (F a * raw (S.wave (1+(1+m)) u) a (join b x))) =
      (F a * G b) * raw (S.wave (2+m) u) (join a b) x
    rw [wickPairRaw_eq]
    ring

end QG.Scalar.Fields
