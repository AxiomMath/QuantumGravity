import QG.ScalarModel.CollisionInput
import QG.Boson.Sectors
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Volume II · The lower-clock hard shift in physical invariant momentum coordinates.
Slots 0 and 1 are hard and slot 2 holds the mark before the symmetric embedding. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Canonical.HardShift

open QG.ScalarModel

/-- Product of d³p/((2π)³ 2|p|) in the physical momentum slots. -/
def sectorMeasure (n : ℕ) : Measure (Shell n) :=
  volume.withDensity fun p => ENNReal.ofReal (onShell p)

def energy (k : Shell 3) : ℝ := (total k).1
def mass (k : Shell 3) : ℝ := invariantMass (total k)
def radius (k : Shell 3) : ℝ := ‖k 2‖
def ratio (k : Shell 3) : ℝ := radius k / energy k
def scale (c : Constants) (k : Shell 3) : ℝ := energy k / c.mass
def logFactor (c : Constants) (k : Shell 3) : ℝ := 1 + |Real.log (scale c k)|

def recoil (k : Shell 3) : Four := rest (total k) (total k - nullVec (k 2))
def direction (k : Shell 3) : Space3 :=
  unitDirection (rest (recoil k) (rest (total k) (nullVec (k 0)))).2

def restLeg (P : Four) (n : Space3) (j : Fin 2) : Four :=
  (invariantMass P / 2, opposite (invariantMass P) n j)

/-- The nominal emitting leg uses the total with the mark. Its angle and
soft tensor use this same total. -/
def nominal (k : Shell 3) (i : Fin 2) : Four :=
  boostTo (total k) (restLeg (total k) (direction k) i)

def emissionAngle (k : Shell 3) (i : Fin 2) : ℝ :=
  1 - ⟪unitDirection (nominal k i).2, unitDirection (k 2)⟫_ℝ

def shifted (c : Constants) (k : Shell 3) (i : Fin 2) (b : ℝ) : Four :=
  (energy k - radius k * emissionAngle k i + radius k * b / logFactor c k, (total k).2)

def incoming (c : Constants) (k : Shell 3) (i : Fin 2) (b : ℝ) (n₀ : Angle) : Shell 2 :=
  fun j => (boostTo (shifted c k i b) (restLeg (shifted c k i b) n₀.val j)).2

/-- Apply the rotationless boost in the null quotient and take the spatial
screen representative. -/
def screenBoost (P q : Four) (v : Space3) : Space3 :=
  let a := boostTo P (0, v)
  let p := boostTo P q
  a.2 - (a.1 / p.1) • p.2

theorem screenBoost_reverse (P q : Four) (v : Space3) :
    screenBoost (P.1, -P.2) (q.1, -q.2) v = screenBoost P q v := by
  have hm : invariantMass (P.1, -P.2) = invariantMass P := by
    simp [invariantMass, minkowski]
  simp only [screenBoost, boostTo, hm, inner_neg_left, inner_neg_right, mul_zero, zero_add,
    neg_div, smul_neg, neg_smul, neg_neg, ← neg_add]

/-- Rodrigues' shortest rotation, used only away from opposite axes. -/
def turn (a b v : Space3) : Space3 :=
  let skew := fun w : Space3 => ⟪a,w⟫_ℝ • b - ⟪b,w⟫_ℝ • a
  v + skew v + (1 + ⟪a,b⟫_ℝ)⁻¹ • skew (skew v)

theorem turn_reverse (a b v : Space3) : turn (-a) (-b) v = turn a b v := by
  simp [turn, inner_neg_left, smul_neg, neg_smul]

def spinVector (c : Constants) (k : Shell 3) (i j : Fin 2) (b : ℝ) (n₀ : Angle)
    (a : Axis) : Space3 :=
  let P := shifted c k i b
  let initial := boostTo P (restLeg P n₀.val j)
  let atRest := screenBoost (P.1, -P.2) initial (axis a)
  let rotated := turn n₀.val (direction k) atRest
  let finalRest := restLeg (recoil k) (direction k) j
  screenBoost (total k) (boostTo (recoil k) finalRest) (screenBoost (recoil k) finalRest rotated)

def spinEntry (c : Constants) (k : Shell 3) (i j : Fin 2) (b : ℝ) (n₀ : Angle) :
    Component → Component → ℝ
  | .inr _, .inr _ => 1
  | .inl (a, d), .inl (u, v) =>
    spinVector c k i j b n₀ a u * spinVector c k i j b n₀ d v
  | _, _ => 0

def jitterBump (b : ℝ) : ℝ := expNegInvGlue (1 - 4*b^2)
def jitter (b : ℝ) : ℝ := jitterBump b / ∫ y, jitterBump y

def capBump (τ : ℝ) (n : Space3) (n₀ : Angle) : ℝ :=
  expNegInvGlue (1 - (1 - ⟪n,n₀.val⟫_ℝ) / τ^2)

def angular (τ : ℝ) (n : Space3) (n₀ : Angle) : ℝ :=
  capBump τ n n₀ / ∫ v, capBump τ n v ∂phaseTwo

theorem jitter_even (b : ℝ) : jitter (-b) = jitter b := by
  simp [jitter, jitterBump]

theorem jitter_normalized : ∫ b, jitter b = 1 := by
  have hc : Continuous jitterBump := (expNegInvGlue.contDiff (n := 0)).continuous.comp (by fun_prop)
  have hs : HasCompactSupport jitterBump := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (-1/2 : ℝ)) (b := 1/2))
    intro b hb
    apply expNegInvGlue.zero_of_nonpos
    by_contra! h
    apply hb
    constructor <;> nlinarith
  have hn : 0 < ∫ b, jitterBump b :=
    integral_pos_of_integrable_nonneg_nonzero (x := 0) hc (hc.integrable_of_hasCompactSupport hs)
      (fun _ => expNegInvGlue.nonneg _) ((expNegInvGlue.pos_of_pos (by norm_num)).ne')
  unfold jitter
  rw [integral_div, div_self hn.ne']

theorem angular_normalized (τ : ℝ) (n : Space3) (hn : ‖n‖ = 1) :
    ∫ n₀, angular τ n n₀ ∂phaseTwo = 1 := by
  let atN : Angle := ⟨n, by simpa [Metric.mem_sphere, dist_zero_right] using hn⟩
  have hc : Continuous (capBump τ n) := (expNegInvGlue.contDiff (n := 0)).continuous.comp (by
    change Continuous fun n₀ : Angle => 1 - (1 - ⟪n,n₀.val⟫_ℝ) / τ^2
    fun_prop)
  have hp : 0 < ∫ n₀, capBump τ n n₀ ∂solid := by
    let _ : IsFiniteMeasure solid := by unfold solid; infer_instance
    let _ : Measure.IsOpenPosMeasure solid := by unfold solid; infer_instance
    have hN : capBump τ n atN ≠ 0 := by
      apply (expNegInvGlue.pos_of_pos _).ne'
      change 0 < 1 - (1 - ⟪n,n⟫_ℝ) / τ^2
      rw [real_inner_self_eq_norm_sq, hn]
      norm_num
    exact integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun _ => expNegInvGlue.nonneg _) hN
  have hnorm : 0 < ∫ n₀, capBump τ n n₀ ∂phaseTwo := by
    rw [phaseTwo, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal]
    · exact mul_pos (by positivity) hp
    · positivity
  unfold angular
  rw [integral_div, div_self hnorm.ne']

abbrev Sample := ℝ × Angle
def sampleMeasure : Measure Sample := (volume : Measure ℝ).prod phaseTwo

def future (P : Four) : Prop := 0 < P.1 ∧ 0 < invariantMass P

def markedShell (k : Shell 3) : Prop :=
  massShell k ∧ future (recoil k) ∧ ‖direction k‖ = 1 ∧
    ∀ j : Fin 2, radius k < ‖k j.castSucc‖

def activeSample (k : Shell 3) (z : Sample) : Prop :=
  |z.1| < 1/2 ∧ 1 - ⟪direction k,z.2.val⟫_ℝ < ratio k ^ 2

abbrev Window := ℝ × ℝ × ℝ

def arguments (k : Shell 3) : Window := (energy k, mass k, radius k)

def positiveWindow : Set Window := {v | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2}

def outer (c : Constants) (B : ℝ) : Set Window :=
  {v | let σ := v.1 / c.mass
       v.1 < B/2 ∧ v.1/v.2.1 ≤ σ^(-1/4 : ℝ) ∧ σ^6 ≤ v.2.2/v.1 ∧ v.2.2/v.1 ≤ σ^4}

def innerWindow (c : Constants) (B : ℝ) : Set Window :=
  {v | let σ := v.1 / c.mass
       v.1 ≤ B/4 ∧ v.1/v.2.1 ≤ σ^(-1/4 : ℝ)/2 ∧
         2*σ^6 ≤ v.2.2/v.1 ∧ v.2.2/v.1 ≤ σ^4/2}

/-- Fix the window, its proper physical support and the null-set transfer
for the two sampled sections. The null-set condition concerns momentum
sampling in the supported integration chart. -/
structure Data (c : Constants) (B : ℝ) where
  small : 0 < B ∧ B < c.mass
  mask : Window → ℝ
  smooth : ∀ n : ℕ, ContDiffOn ℝ n mask positiveWindow
  bounds : ∀ v, mask v ∈ Set.Icc 0 1
  support : tsupport mask ∩ positiveWindow ⊆ outer c B
  interior : ∀ v ∈ positiveWindow ∩ innerWindow c B, mask v = 1
  geometry : ∀ k : Shell 3, massShell k → mask (arguments k) ≠ 0 →
    markedShell k ∧ ratio k ∈ Set.Ioo 0 1 ∧
      ∀ (i : Fin 2) (b : ℝ), |b| < 1/2 → future (shifted c k i b)
  pullNull : ∀ (E : Set (Shell 2)), sectorMeasure 2 E = 0 → ∀ i : Fin 2,
    ∀ᵐ k ∂(volume : Measure (Shell 3)), massShell k → mask (arguments k) ≠ 0 →
      ∀ᵐ z ∂sampleMeasure, activeSample k z → incoming c k i z.1 z.2 ∉ E

/-- The term inside one hard leg's integral. The guard selects the proper
sampling chart even for a packet representative defined on the whole shell. -/
def sample (c : Constants) (k : Shell 3) (i : Fin 2) (a : Spins 2) (u : Sector 2)
    (z : Sample) : ℂ :=
  if activeSample k z ∧ future (shifted c k i z.1) then
    (jitter z.1 * angular (ratio k) (direction k) z.2 : ℝ) *
      ∑ s : Spins 2, (∏ j : Fin 2, spinEntry c k i j z.1 z.2 (s j) (a j) : ℝ) *
        u (incoming c k i z.1 z.2) s
  else 0

def soft (k : Shell 3) (i : Fin 2) : Component → ℝ
  | .inr _ => 0
  | .inl (a, b) => Tsoft (nominal k i) (unitDirection (k 2)) a b

variable {c : Constants} {B : ℝ}

/-- The separately marked section, before the normalized symmetrization. -/
def marked (d : Data c B) (u : Sector 2) : Sector 3 :=
  fun k a =>
    if massShell k ∧ d.mask (arguments k) ≠ 0 then
      ((-c.vertex * d.mask (arguments k) / (2 * radius k) : ℝ) : ℂ) *
        ∑ i : Fin 2, (soft k i (a 2) : ℂ) *
          ∫ z, sample c k i (fun j => a j.castSucc) u z ∂sampleMeasure
    else 0

/-- The symmetric embedding of the marked section, multiplied by √3. -/
def raise (d : Data c B) (u : Sector 2) : Sector 3 :=
  fun k a => (Real.sqrt 3 : ℂ) * symmetrize (marked d u) k a

theorem raise_symmetric (d : Data c B) (u : Sector 2) (k : Shell 3) (a : Spins 3)
    (σ : Equiv.Perm (Fin 3)) : raise d u (k ∘ σ) (a ∘ σ) = raise d u k a := by
  unfold raise symmetrize
  congr 2
  exact Equiv.sum_comp (Equiv.mulLeft σ)
    (fun τ : Equiv.Perm (Fin 3) => marked d u (k ∘ τ) (a ∘ τ))

theorem marked_support (d : Data c B) (u : Sector 2) (k : Shell 3) (a : Spins 3)
    (h : marked d u k a ≠ 0) :
    markedShell k ∧ arguments k ∈ outer c B ∧ a 2 ≠ sc := by
  have hg : massShell k ∧ d.mask (arguments k) ≠ 0 := by
    by_contra hn
    exact h (ite_eq_right hn)
  have he : 0 < energy k := by
    unfold energy total
    rw [Prod.fst_sum]
    exact Finset.sum_pos (fun i _ => norm_pos_iff.mpr (hg.1.1 i)) Finset.univ_nonempty
  have hm : arguments k ∈ positiveWindow := ⟨he, hg.1.2, norm_pos_iff.mpr (hg.1.1 2)⟩
  refine ⟨(d.geometry k hg.1 hg.2).1, d.support ⟨subset_tsupport _ hg.2, hm⟩, ?_⟩
  intro ha
  apply h
  simp [marked, hg, ha, soft, sc]

/-- Proper invariant inputs, integrability of each marked integral, and the
square-integrable screen output for insertion as a Fock sector. -/
def Domain (d : Data c B) (u : Sector 2) : Prop :=
  SymmetricSector (cartesian c u) ∧
    (∀ᵐ k ∂sectorMeasure 3, massShell k → d.mask (arguments k) ≠ 0 →
      ∀ i a, Integrable (sample c k i a u) sampleMeasure) ∧
    SymmetricSector (cartesian c (raise d u))

theorem marked_congr (d : Data c B) {u v : Sector 2}
    (h : u =ᵐ[sectorMeasure 2] v) : marked d u =ᵐ[volume] marked d v := by
  let E : Set (Shell 2) := {p | u p ≠ v p}
  have hE : sectorMeasure 2 E = 0 := ae_iff.mp h
  have hp : ∀ᵐ k ∂(volume : Measure (Shell 3)), ∀ i : Fin 2,
      massShell k → d.mask (arguments k) ≠ 0 →
        ∀ᵐ z ∂sampleMeasure, activeSample k z → incoming c k i z.1 z.2 ∉ E :=
    ae_all_iff.mpr (d.pullNull E hE)
  filter_upwards [hp] with k hk
  funext a
  unfold marked
  split_ifs with good
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply integral_congr_ae
    filter_upwards [hk i good.1 good.2] with z hz
    unfold sample
    split_ifs with inside
    · have hval : u (incoming c k i z.1 z.2) = v (incoming c k i z.1 z.2) :=
        not_ne_iff.mp (hz inside.1)
      simp only [hval]
    · rfl
  · rfl

theorem raise_congr (d : Data c B) {u v : Sector 2}
    (h : u =ᵐ[sectorMeasure 2] v) : raise d u =ᵐ[volume] raise d v := by
  have hp : ∀ᵐ k ∂(volume : Measure (Shell 3)), ∀ σ : Equiv.Perm (Fin 3),
      marked d u (k ∘ σ) = marked d v (k ∘ σ) :=
    ae_all_iff.mpr fun σ =>
      (QG.Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae (marked_congr d h)
  filter_upwards [hp] with k hk
  funext a
  simp [raise, symmetrize, hk]

end QG.Canonical.HardShift
