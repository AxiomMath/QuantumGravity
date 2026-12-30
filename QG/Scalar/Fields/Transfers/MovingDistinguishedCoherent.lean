import QG.Scalar.Fields.Transfers.MovingDistinguishedFactor
import QG.Scalar.Fields.Transfers.MovingDistinguishedCoordinates

/-! Full coherent coefficient of a translated distinguished-mode row. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private movingDistinguishedJoin movingDistinguishedJoin_preserving from QG.Scalar.Fields.Transfers.MovingDistinguishedCoordinates
open private exponentialIntegral from QG.Boson.Removal.Normal

variable {H : Hilbert} {d e : ℕ}

/-- The additional (d)-slot removal acts on the remaining Fock
occupation after the hard leg has been distinguished. -/
def movingDistinguishedSoftWave {n : ℕ} (w : Space3 → ℝ) (u : Sector (1+(d+n)))
    (p : MovingDistinguishedActive d × (Space3 × Modes n)) : ℂ :=
  (Real.sqrt (((d+n).factorial : ℝ) / n.factorial) : ℂ) * movingDistinguishedCoordinates w u p

/-- Coherent factors on the removed soft modes and the physical
weighted hard endpoint. -/
def movingDistinguishedCoherentLeg (w : Space3 → ℝ) (f : Amp)
    (p : MovingDistinguishedActive d × Space3) : ℂ :=
  (Real.sqrt (w p.2) : ℂ) * f p.2 (p.1.1 0) * modeProd f p.1.2

theorem movingDistinguishedSoftWave_coherent (S : Sectors H) {n : ℕ}
    (w : Space3 → ℝ) {f : Amp} (hf : Amplitude f) :
    ∀ᵐ p ∂(movingDistinguishedActiveMeasure d).prod (volume.prod (dm n)),
      movingDistinguishedSoftWave w (S.wave (1+(d+n)) (S.expVec f)) p =
        movingDistinguishedCoherentLeg w f (p.1,p.2.1) *
          exponentialSector f n p.2.2.1 p.2.2.2 := by
  have he := (movingDistinguishedJoin_preserving d n).quasiMeasurePreserving.ae
    (raw_coherent_ae (d := 1) (n := d+n) S hf)
  filter_upwards [he] with p hp
  have hQ : movingDistinguishedJoin d n p = ((fun _ => p.2.1,p.1.1),join p.1.2 p.2.2) := by
    change ((fun _ => p.2.1,p.1.1),joinEquiv d n (p.1.2,p.2.2)) = _
    rw [joinEquiv_apply]
  rw [hQ] at hp
  have hSoft := raw_exponential f p.1.2 p.2.2
  simp only [raw] at hSoft
  unfold movingDistinguishedSoftWave movingDistinguishedCoherentLeg
  rw [movingDistinguishedCoordinates_apply,movingDistinguishedWave,hp,
    show modeProd f ((fun _ : Fin 1 => p.2.1),p.1.1) = f p.2.1 (p.1.1 0) by
      simp [modeProd]]
  let z := (Real.sqrt (w p.2.1) : ℂ) * f p.2.1 (p.1.1 0)
  let b := (Real.sqrt (((d+n).factorial : ℝ) / n.factorial) : ℂ)
  let E := exponentialSector f (d+n) (join p.1.2 p.2.2).1 (join p.1.2 p.2.2).2
  change b * ((Real.sqrt (w p.2.1) : ℂ) * (f p.2.1 (p.1.1 0) * E)) =
    z * modeProd f p.1.2 * exponentialSector f n p.2.2.1 p.2.2.2
  calc
    _ = z * (b * E) := by dsimp only [z]; ring
    _ = _ := by rw [show b * E = _ from hSoft]; dsimp only [z]; ring

/-- The coefficient of the distinguished row on any pair of coherent
vectors uses the physical transfer (p'=p+q), the endpoint weights and
the listed finite soft factors. The untouched modes give exactly the
Fock coherent pairing, and contribute no extra scalar. -/
theorem movingDistinguished_coherent_coefficient (S : Sectors H)
    (w₁ w₂ : Space3 → ℝ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3} (hq : Measurable q)
    (K : (MovingDistinguishedActive d × Space3) × MovingDistinguishedActive e → ℂ) :
    let μ := movingDistinguishedActiveMeasure d
    let ν := movingDistinguishedActiveMeasure e
    (∑' n : ℕ, ∫ p, conj (movingDistinguishedSoftWave w₁ (S.wave (1+(d+n)) (S.expVec f)) p) *
      movingDistinguishedTransfer ν q (fun z => K ((z.1.1,z.1.2.1),z.2))
        (movingDistinguishedSoftWave w₂ (S.wave (1+(e+n)) (S.expVec g))) p
      ∂μ.prod (volume.prod (dm n))) =
    (∫ p : MovingDistinguishedActive d × Space3, conj (movingDistinguishedCoherentLeg w₁ f p) *
      (∫ b, K (p,b) * movingDistinguishedCoherentLeg w₂ g (b,p.2+q (p.1,b)) ∂ν)
      ∂μ.prod volume) * Complex.exp (pairAmp f g) := by
  intro μ ν
  let U := movingDistinguishedCoherentLeg (d := d) w₁ f
  let V := movingDistinguishedCoherentLeg (d := e) w₂ g
  let C := ∫ p : MovingDistinguishedActive d × Space3, conj (U p) *
    (∫ b, K (p,b) * V (b,p.2+q (p.1,b)) ∂ν) ∂μ.prod volume
  have h (n : ℕ) :
      (∫ p, conj (movingDistinguishedSoftWave w₁ (S.wave (1+(d+n)) (S.expVec f)) p) *
        movingDistinguishedTransfer ν q (fun z => K ((z.1.1,z.1.2.1),z.2))
          (movingDistinguishedSoftWave w₂ (S.wave (1+(e+n)) (S.expVec g))) p
        ∂μ.prod (volume.prod (dm n))) =
      C * sectorInner (exponentialSector f n) (exponentialSector g n) := by
    let s (x : Modes n) := exponentialSector f n x.1 x.2
    let t (x : Modes n) := exponentialSector g n x.1 x.2
    calc
      _ = ∫ p, conj (U (p.1,p.2.1) * s p.2.2) *
          movingDistinguishedTransfer ν q (fun z => K ((z.1.1,z.1.2.1),z.2))
            (fun x => V (x.1,x.2.1) * t x.2.2) p ∂μ.prod (volume.prod (dm n)) := by
        apply integral_congr_ae
        filter_upwards [movingDistinguishedSoftWave_coherent S (d := d) (n := n) w₁ hf,
          movingDistinguishedTransfer_congr μ ν (dm n) hq (fun z => K ((z.1.1,z.1.2.1),z.2))
            (movingDistinguishedSoftWave_coherent S (d := e) (n := n) w₂ hg)] with p hp hp'
        rw [hp,hp']
      _ = _ := by
        rw [movingDistinguishedTransfer_factor μ ν (dm n) q K U V s t]
        rw [show (∫ x, conj (s x) * t x ∂dm n) = _ from exponentialIntegral hf hg]
  simp_rw [h]
  exact ((exponential_sum f g).mul_left C).tsum_eq

end QG.Scalar.Fields
