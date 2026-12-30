import QG.Boson.Ordinary
import QG.Boson.AmpSpace
import QG.Witness.Split
import QG.Scalar.BlackHoles.Records.Memory.Algebra

/-! Finite Weyl tests on the full laboratory, including the spectator. -/

noncomputable section

open Filter QG.ScalarModel QG.Boson QG.Witness QG.Recognition
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {H K Y : Hilbert} {ι : Type} [Fintype ι]

/-- Including a scale in the Bessel bound allows both arbitrary one-field
tests and finite pieces of a rescaled physical orthonormal basis. -/
def StationWeylTest (f : ι → Amp) (R : ℝ) : Prop :=
  0 ≤ R ∧ (∀ i, Amplitude (f i)) ∧ ∀ g, Amplitude g →
    (∑ i, ‖pairAmp (f i) g‖^2) ≤ (R * normAmp g)^2

def stationWeyl (S : Sectors H) (J : Split H K Y) (f : Amp) : Op Y :=
  J.left.pull (unitaryOp (S.displacement f))

def StationWeylCost (S : Sectors H) (J : Split H K Y) (A : Op Y) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] (f : ι → Amp) {R : ℝ}, StationWeylTest f R →
    ∀ v : Y.E, (∑ i, ‖stationWeyl S J (f i) (A v) - A (stationWeyl S J (f i) v)‖^2)
      ≤ (C * R * ‖v‖)^2

theorem StationWeylTest.vertical {f : ι → Amp} {R : ℝ} (h : StationWeylTest f R) :
    StationWeylTest (fun i => Complex.I • f i) R := by
  refine ⟨h.1,fun i => amplitude_smul _ (h.2.1 i),fun g hg => ?_⟩
  simpa only [pair_smul_left,norm_mul,RCLike.norm_conj,Complex.norm_I,one_mul,
    Complex.norm_conj] using h.2.2 g hg

theorem stationSumSquareAdd {F : Type*} [NormedAddCommGroup F]
    (f g : ι → F) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : (∑ i, ‖f i‖^2) ≤ C^2) (hg : (∑ i, ‖g i‖^2) ≤ D^2) :
    (∑ i, ‖f i + g i‖^2) ≤ (C + D)^2 := by
  let u : PiLp 2 (fun _ : ι => F) := WithLp.toLp 2 f
  let v : PiLp 2 (fun _ : ι => F) := WithLp.toLp 2 g
  have hu : ‖u‖ ≤ C := (sq_le_sq₀ (norm_nonneg _) hC).mp (by
    rw [PiLp.norm_sq_eq_of_L2]; exact hf)
  have hv : ‖v‖ ≤ D := (sq_le_sq₀ (norm_nonneg _) hD).mp (by
    rw [PiLp.norm_sq_eq_of_L2]; exact hg)
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le u v).trans (add_le_add hu hv)) 2
  rw [PiLp.norm_sq_eq_of_L2] at h
  exact h

namespace StationWeylCost

variable {S : Sectors H} {J : Split H K Y} {A B : Op Y} {C D : ℝ}

theorem single (h : StationWeylCost S J A C) {f : Amp} (hf : Amplitude f) (v : Y.E) :
    ‖stationWeyl S J f (A v) - A (stationWeyl S J f v)‖ ≤ C * normAmp f * ‖v‖ := by
  have hn : 0 ≤ normAmp f := Real.sqrt_nonneg _
  have ht : StationWeylTest (fun _ : Unit => f) (normAmp f) :=
    ⟨hn,fun _ => hf,fun g hg => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (pair_bound hf hg) 2⟩
  have hC := h.1
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by simpa using h.2 _ ht v)

theorem equipment (S : Sectors H) (J : Split H K Y) (B : Op K) :
    StationWeylCost S J (J.right.pull B) 0 := by
  refine ⟨le_rfl,?_⟩
  intro ι _ f R _ v
  have he (i : ι) : stationWeyl S J (f i) (J.right.pull B v) =
      J.right.pull B (stationWeyl S J (f i) v) :=
    DFunLike.congr_fun (Records.split_commute J (unitaryOp (S.displacement (f i))) B).eq v
  simp only [he,sub_self,norm_zero,zero_pow two_ne_zero,Finset.sum_const_zero,zero_mul,le_refl]

theorem add (h : StationWeylCost S J A C) (k : StationWeylCost S J B D) :
    StationWeylCost S J (A+B) (C+D) := by
  refine ⟨add_nonneg h.1 k.1,?_⟩
  intro ι _ f R hf v
  have hm := stationSumSquareAdd _ _ (mul_nonneg (mul_nonneg h.1 hf.1) (norm_nonneg _))
    (mul_nonneg (mul_nonneg k.1 hf.1) (norm_nonneg _)) (h.2 f hf v) (k.2 f hf v)
  simpa only [add_apply,map_add,add_sub_add_comm,add_mul] using hm

theorem mul (h : StationWeylCost S J A C) (k : StationWeylCost S J B D) :
    StationWeylCost S J (A*B) (C*‖B‖+‖A‖*D) := by
  have hC := h.1
  have hD := k.1
  refine ⟨by positivity,?_⟩
  intro ι _ f R hf v
  have hR := hf.1
  let W i := stationWeyl S J (f i)
  let V i := W i (B v) - B (W i v)
  have h₁ : (∑ i, ‖W i (A (B v)) - A (W i (B v))‖^2) ≤ (C*‖B‖*R*‖v‖)^2 := by
    refine (h.2 f hf _).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact (mul_le_mul_of_nonneg_left (B.le_opNorm v) (mul_nonneg hC hR)).trans_eq (by ring)
  have h₂ : (∑ i, ‖A (V i)‖^2) ≤ (‖A‖*D*R*‖v‖)^2 := by
    calc
      _ ≤ ∑ i, (‖A‖ * ‖V i‖)^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _
      _ = ‖A‖^2 * ∑ i, ‖V i‖^2 := by simp only [mul_pow, Finset.mul_sum]
      _ ≤ ‖A‖^2 * (D*R*‖v‖)^2 := mul_le_mul_of_nonneg_left (k.2 f hf v) (sq_nonneg _)
      _ = _ := by ring
  have hm := stationSumSquareAdd _ _ (by positivity) (by positivity) h₁ h₂
  simpa only [V,W,map_sub,sub_add_sub_cancel,add_mul,mul_apply_eq_comp] using hm

end StationWeylCost

end QG.Scalar.Measurements.Stations
