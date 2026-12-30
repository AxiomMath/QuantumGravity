import QG.Boson.Removal.Modes
import QG.Boson.Coherent
import QG.Boson.Products

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate
namespace QG.Boson.Removal
open ScalarModel

def modeProd {d : ℕ} (f : Amp) (a : Modes d) : ℂ :=
  ∏ i, f (a.1 i) (a.2 i)

def entry {d e n : ℕ} (K : Modes d × Modes e → ℂ) (u : Sector (d + n)) (v : Sector (e + n))
    (p : (Modes d × Modes e) × Modes n) : ℂ :=
  K p.1 * conj (raw u p.1.1 p.2) * raw v p.1.2 p.2

def normal {H : Hilbert} (S : Sectors H) {d e : ℕ} (K : Modes d × Modes e → ℂ)
    (v w : H.E) : ℂ :=
  ∑' n, ∫ p, entry K (S.wave (d + n) v) (S.wave (e + n) w) p ∂((dm d).prod (dm e)).prod (dm n)

private theorem sqrt_factorial_ne_zero (n : ℕ) : (Real.sqrt n.factorial : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'

theorem modeProd_memLp {d : ℕ} {f : Amp} (hf : Amplitude f) :
    MemLp (modeProd (d := d) f) 2 (dm d) := by
  refine ((sector_memLp (exponential_valid hf d)).const_mul (Real.sqrt d.factorial : ℂ)).ae_eq
    (ae_of_all _ fun a => ?_)
  change (Real.sqrt d.factorial : ℂ) * exponentialSector f d a.1 a.2 = _
  rw [exponentialSector, ← mul_div_assoc, mul_div_cancel_left₀ _ (sqrt_factorial_ne_zero d)]
  rfl

/-- Removal from an exponential sector separates the removed factors from the surviving sector. -/
theorem raw_exponential {d n : ℕ} (f : Amp) (a : Modes d) (x : Modes n) :
    raw (exponentialSector f (d + n)) a x =
      modeProd f a * exponentialSector f n x.1 x.2 := by
  simp only [raw, exponentialSector, modeProd, join, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, Real.sqrt_div (by positivity : (0 : ℝ) ≤ (d + n).factorial), Complex.ofReal_div]
  field_simp [sqrt_factorial_ne_zero (d + n), sqrt_factorial_ne_zero n]

theorem raw_coherent_ae {H : Hilbert} (S : Sectors H) {d n : ℕ} {f : Amp} (hf : Amplitude f) :
    ∀ᵐ p : Modes d × Modes n ∂(dm d).prod (dm n),
      raw (S.wave (d + n) (S.expVec f)) p.1 p.2 =
        modeProd f p.1 * exponentialSector f n p.2.1 p.2.2 := by
  filter_upwards [ae_join (S.exponential hf (d + n))] with p hp
  rw [show raw (S.wave (d + n) (S.expVec f)) p.1 p.2 =
    raw (exponentialSector f (d + n)) p.1 p.2 from congrArg (_ * ·) hp, raw_exponential]

private theorem kernel_factors_memLp {d e : ℕ} {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    MemLp (fun p : Modes d × Modes e => conj (modeProd f p.1) * modeProd g p.2)
      2 ((dm d).prod (dm e)) := by
  have hm : MemLp (fun a : Modes d => conj (modeProd f a)) 2 (dm d) :=
    (modeProd_memLp hf).star
  have hn := modeProd_memLp (d := e) hg
  have hmeas : AEStronglyMeasurable
      (fun p : Modes d × Modes e => conj (modeProd f p.1) * modeProd g p.2) ((dm d).prod (dm e)) :=
    hm.aestronglyMeasurable.comp_fst.mul hn.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  simp only [norm_mul, mul_pow]
  exact (hm.integrable_norm_pow (by decide)).mul_prod (hn.integrable_norm_pow (by decide))

private theorem exponentialIntegral {n : ℕ} {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (∫ x : Modes n, conj (exponentialSector f n x.1 x.2) * exponentialSector g n x.1 x.2 ∂dm n) =
      sectorInner (exponentialSector f n) (exponentialSector g n) := by
  have h := ((sector_memLp (exponential_valid hf n)).star).integrable_mul
    (sector_memLp (exponential_valid hg n))
  change Integrable (fun x : Modes n =>
    conj (exponentialSector f n x.1 x.2) * exponentialSector g n x.1 x.2) (dm n) at h
  rw [dm, integral_prod _ h]
  simp only [integral_count, sectorInner]

private theorem entry_coherent_integral {H : Hilbert} (S : Sectors H) {d e n : ℕ}
    {K : Modes d × Modes e → ℂ} (hK : MemLp K 2 ((dm d).prod (dm e)))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (∫ p, entry K (S.wave (d + n) (S.expVec f)) (S.wave (e + n) (S.expVec g)) p
      ∂((dm d).prod (dm e)).prod (dm n)) =
      (∫ p, K p * conj (modeProd f p.1) * modeProd g p.2 ∂(dm d).prod (dm e)) *
        sectorInner (exponentialSector f n) (exponentialSector g n) := by
  let A (p : Modes d × Modes e) := K p * conj (modeProd f p.1) * modeProd g p.2
  let B (x : Modes n) := conj (exponentialSector f n x.1 x.2) * exponentialSector g n x.1 x.2
  have hA : Integrable A ((dm d).prod (dm e)) := by
    refine (hK.integrable_mul (kernel_factors_memLp hf hg)).congr (ae_of_all _ fun p => ?_)
    exact (mul_assoc (K p) (conj (modeProd f p.1)) (modeProd g p.2)).symm
  have hB : Integrable B (dm n) :=
    ((sector_memLp (exponential_valid hf n)).star).integrable_mul
      (sector_memLp (exponential_valid hg n))
  have hfst : Measure.QuasiMeasurePreserving (fun p : (Modes d × Modes e) × Modes n => (p.1.1, p.2))
      (((dm d).prod (dm e)).prod (dm n)) ((dm d).prod (dm n)) :=
    QuasiMeasurePreserving.prodMap (Measure.quasiMeasurePreserving_fst (μ := dm d) (ν := dm e))
      (MeasurePreserving.id (dm n)).quasiMeasurePreserving
  have hsnd : Measure.QuasiMeasurePreserving (fun p : (Modes d × Modes e) × Modes n => (p.1.2, p.2))
      (((dm d).prod (dm e)).prod (dm n)) ((dm e).prod (dm n)) :=
    QuasiMeasurePreserving.prodMap (Measure.quasiMeasurePreserving_snd (μ := dm d) (ν := dm e))
      (MeasurePreserving.id (dm n)).quasiMeasurePreserving
  calc
    _ = ∫ p : (Modes d × Modes e) × Modes n, A p.1 * B p.2 ∂((dm d).prod (dm e)).prod (dm n) := by
      apply integral_congr_ae
      filter_upwards [hfst.ae (raw_coherent_ae S hf), hsnd.ae (raw_coherent_ae S hg)] with p hfp hgp
      unfold entry
      rw [show raw (S.wave (d + n) (S.expVec f)) p.1.1 p.2 = _ from hfp,
        show raw (S.wave (e + n) (S.expVec g)) p.1.2 p.2 = _ from hgp]
      simp only [A, B, map_mul]
      ring
    _ = (∫ p, A p ∂(dm d).prod (dm e)) * (∫ x, B x ∂dm n) := by
      rw [integral_prod _ (hA.mul_prod hB)]
      simp_rw [integral_const_mul, integral_mul_const]
    _ = _ := by rw [show (∫ x, B x ∂dm n) = _ from exponentialIntegral hf hg]

/-- Coherent evaluation of the normal form factors into the removed-mode kernel pairing
and the exponential pairing on the surviving modes. -/
theorem normal_coherent {H : Hilbert} (S : Sectors H) {d e : ℕ}
    {K : Modes d × Modes e → ℂ} (hK : MemLp K 2 ((dm d).prod (dm e)))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    normal S K (S.expVec f) (S.expVec g) =
      (∫ p, K p * conj (modeProd f p.1) * modeProd g p.2 ∂(dm d).prod (dm e)) *
        Complex.exp (pairAmp f g) := by
  unfold normal
  simp_rw [entry_coherent_integral S hK hf hg]
  exact ((exponential_sum f g).mul_left _).tsum_eq

end QG.Boson.Removal
