import QG.Scalar.Scattering.LateTime.Angles.LateAngularLine
import QG.Scalar.Scattering.LateTime.Angles.LateAngularInput

/-! Recover the actual dual angular section by integrating the
compensated entries over the fixed unit-rest shape. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

open private measurable_jac from QG.Scalar.Scattering.LowerClock.LiftIntegrability

variable {c : Constants} {m l n : ℕ} {E μ D : ℝ}

private theorem late_angular_measurable (ϑ : Cutoff) {K : KernelRS (2+m) (2+l)}
    {U : Sector (2+m+n)} (hu : LateWaveJet c U E μ D)
    (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l))
    (hk : Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j))
    (k : Shell n) (v : Space3) (q : Shell (2+l)) (y : ℝ) :
    Measurable (fun p => lateAngularLine ϑ K p q i j v
      (lateDensityLine c ϑ U (Fin.append i a) k v p) y) := by
  let M := massAt ϑ y
  let P := momentumAt ϑ v y
  have hp : Measurable (fun p : Shell (2+m) => shellAt p M P) := measurable_shellAt_fixed _ _
  have hU : Measurable (fun p : Shell (2+m) =>
      lateSlotInput U a i (k,c.hbar⁻¹ • shellAt p M P)) :=
    (hu.measurable_input a i).comp (measurable_const.prodMk (hp.const_smul c.hbar⁻¹))
  exact (measurable_const.mul (hk.comp (hp.prodMk measurable_const))).mul
    ((Complex.measurable_ofReal.comp (measurable_const.mul
      ((measurable_jac c _).comp hp))).mul hU)

def lateAngularSection (c : Constants) (ϑ : Cutoff) (K : KernelRS (2+m) (2+l))
    (U : Sector (2+m+n)) (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l))
    (k : Shell n) (v : Space3) (q : Shell (2+l)) (y : ℝ) : ℂ :=
  let P := momentumAt ϑ v y
  let M := massAt ϑ y
  let Q := shellAt q M P
  (halfDensity (2+l) M P.1 : ℂ) * ((jac c Q : ℂ) *
    lateAngularRow c K i j (lateSlotInput U a i) (k,c.hbar⁻¹ • Q))

set_option maxHeartbeats 1000000 in
theorem late_angular_integral (A : CollisionData) (c : Constants) (ϑ : Cutoff)
    (hR : A.Rs ≤ 1/2) (m l n : ℕ) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∃ b : ℕ, ∃ C ≥ (0 : ℝ),
    ∀ (d : Data) (t : ℕ), let K := ActiveBands.block d A c t (2+m) (2+l)
    ∀ {E e μ D F : ℝ} {U : Sector (2+m+n)}, E ≤ 1 → E ≤ e → μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
    LateWaveJet c U E μ D → LateRestRow K (lateLegFloor c μ) e F →
    ∀ (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l))
      (k : Shell n) (v : Space3) (q : Shell (2+l)),
    total q = (1,0) → (∀ r, q r ≠ 0) →
    let δ := lateLegFloor c μ
    LateRadialLine ϑ k v q (κ*δ^9) (C*D/δ^b*F)
      (lateAngularSection c ϑ K U a i j k v q) := by
  obtain ⟨κ,hκ,b,C,hC,h⟩ := late_angular_line A c ϑ hR m l
  obtain ⟨J,hJ,hj⟩ := late_incident_density c ϑ m n
  refine ⟨κ,hκ,b,C*J,mul_nonneg hC hJ,?_⟩
  intro d t K E e μ D F U hE he hμ hD hu hr a i j k v q hq hn δ
  obtain ⟨g,hg,hprice,hrest⟩ := hr.2 q hq hn
  let X (y : ℝ) (p : Shell (2+m)) :=
    lateAngularLine ϑ K p q i j v (lateDensityLine c ϑ U (Fin.append i a) k v p) y
  let T := C*(J*D)/δ^b
  have hd : δ ∈ Ioc (0 : ℝ) 1 := late_leg_floor c hμ
  have ht : 0 ≤ T := by unfold T; positivity [hd.1]
  have hs : ∀ᵐ p ∂occupationRestMeasure m,
      LateRadialLine ϑ k v q (κ*δ^9) (T*g p) (fun y => X y p) := by
    filter_upwards [hrest,ae_occupationRestMeasure_total m,ae_occupationRestMeasure_massShell m]
      with p hp htot hw
    exact h d t htot hq hw.1 hn hp.2.1 hd hp.1
      (hj hE hμ hD hu (Fin.append i a) k v p htot hw.1)
      (fun _ hne => (late_density_energy hu htot hne).2.trans he) hp.2.2 i j
  have hmeas : ∀ y, AEStronglyMeasurable (X y) (occupationRestMeasure m) :=
    fun y => (late_angular_measurable ϑ hu a i j
      (measurable_lowerClock_block d A c t _ _ (by omega) (by omega) i j) k v q y).aestronglyMeasurable
  have hl := LateRadialLine.integral (hg.const_mul T) hmeas hs
  have hrep : lateAngularSection c ϑ K U a i j k v q =
      fun y => ∫ p, X y p ∂occupationRestMeasure m :=
    funext fun y => late_angular_rest c ϑ K i j (lateSlotInput U a i) k v q hq hn y
  rw [hrep]
  apply hl.weaken le_rfl
  rw [integral_const_mul,mul_assoc C J]
  exact mul_le_mul_of_nonneg_left hprice ht

end QG.Scalar.Scattering
