import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationFuture
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPrefixGroup
import QG.Scalar.Scattering.Radial.RadialMotionCore
import QG.Scalar.Fields.Occupation.FockSector

/-! The sums in the two colours of the particle calibration. Distinct
blocks of one colour are separated by the global normalizer, even
when their multipliers depend on every occupation. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Recognition Canonical BoundedInteraction
open private realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection

variable {c : Constants} {x : Realized c}

/-- Bounds on a *single* lab-frame generator. The mate commutes with
the infinitesimal action iK. Only the two exterior totals, rather than
the counts of every atom of the band partition, enter the proof. -/
structure Row (x : Realized c) (d : ℕ) (T : Op x.H) : Prop where
  self : IsSelfAdjoint T
  active : windowCut x d * T = T
  hard : ∀ b, Commute T (exteriorCut x (hardEnergy_measurable c) b)
  soft : ∀ D ≥ d, ∀ b, Commute T (exteriorCut x (softCount_measurable (2*D)) b)
  decay : CellFrame.decaysOnFree x T
  motion : ∀ S : RadialMotion, Function.Commute (Complex.I • T : Op x.H) (S.act x)

theorem Row.zero (x : Realized c) (d : ℕ) : Row x d 0 := by
  refine ⟨IsSelfAdjoint.zero _, mul_zero _, fun _ => Commute.zero_left _,
    fun _ _ _ => Commute.zero_left _, ?_, ?_⟩
  · intro out v
    simp only [zero_apply]
    exact tendsto_const_nhds
  · intro S v
    rw [← funext (S.realAction_apply x)]
    simp

theorem Row.add {d : ℕ} {T U : Op x.H} (hT : Row x d T) (hU : Row x d U) :
    Row x d (T + U) := by
  refine ⟨hT.self.add hU.self, by rw [mul_add,hT.active,hU.active],
    fun b => (hT.hard b).add_left (hU.hard b),
    fun D hd b => (hT.soft D hd b).add_left (hU.soft D hd b),?_,?_⟩
  · intro out v
    simpa only [add_apply,add_zero] using (hT.decay out v).add (hU.decay out v)
  · intro S v
    rw [smul_add,add_apply,add_apply,S.act_add,hT.motion S v,hU.motion S v]

variable {K : ℕ → Op x.H}

def dyads (i m : ℕ) : Finset ℕ :=
  (Finset.range (m*m)).filter fun d => Nat.sqrt d % 2 = i

theorem mem_dyads {d i m : ℕ} :
    d ∈ dyads i m ↔ Nat.sqrt d < m ∧ Nat.sqrt d % 2 = i := by
  simp only [dyads, Finset.mem_filter, Finset.mem_range, Nat.sqrt_lt]

def generator (K : ℕ → Op x.H) (i m : ℕ) : Op x.H := ∑ d ∈ dyads i m, K d

theorem generator_apply (K : ℕ → Op x.H) (i m : ℕ) (v : x.H.E) :
    generator K i m v = ∑ d ∈ dyads i m, K d v := by
  simp only [generator, sum_apply]

variable (h : ∀ d, Row x d (K d)) (i : ℕ)
include h

theorem generator_self (m : ℕ) : IsSelfAdjoint (generator K i m) := by
  change star (generator K i m) = _
  rw [generator, star_sum]
  exact Finset.sum_congr rfl fun d _ => (h d).self.star_eq

theorem past_generator {m n : ℕ} (hm : m ≤ n) :
    past x i m * generator K i n = generator K i m := by
  have he : (dyads i n).filter (fun d => Nat.sqrt d < m) = dyads i m := by
    ext d
    rw [Finset.mem_filter,mem_dyads,mem_dyads]
    omega
  have hd (d : ℕ) (hd : d ∈ dyads i n) :
      past x i m * K d = if Nat.sqrt d < m then K d else 0 := by
    conv_lhs => rw [← (h d).active, ← mul_assoc, past_windowCut x i m d (mem_dyads.mp hd).2]
    split <;> simp only [(h d).active, zero_mul]
  rw [generator, Finset.mul_sum, Finset.sum_congr rfl hd, ← Finset.sum_filter, he]
  rfl

theorem generator_past (m : ℕ) : generator K i m * past x i m = generator K i m := by
  simpa only [star_mul, (generator_self h i m).star_eq, (past_projection x i m).1.star_eq]
    using congrArg star (past_generator h i (le_refl m))

theorem generator_decay (m : ℕ) : CellFrame.decaysOnFree x (generator K i m) := by
  intro out v
  simp only [generator_apply]
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (dyads i m) (fun d _ => (h d).decay out v)

theorem generator_support (m : ℕ) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, (∀ d ≤ m*m-1, k ∉ window c d n) →
      x.F.wave n (generator K i m v) k = 0 := by
  have ht (d : ℕ) : ∀ᵐ k ∂volume, k ∉ window c d n → x.F.wave n (K d v) k = 0 := by
    filter_upwards [windowCut_wave x d n (K d v)] with k hk hNot
    rw [ite_eq_right hNot, show windowCut x d (K d v) = K d v from
      DFunLike.congr_fun (h d).active v] at hk
    exact hk
  rw [generator_apply]
  filter_upwards [Fields.wave_sum (realizedSectors x) (dyads i m) (fun d => K d v) n,
    ae_all_iff.mpr ht] with k hk hzero hOut
  change x.F.wave n (∑ d ∈ dyads i m, K d v) k =
    (∑ d ∈ dyads i m, x.F.wave n (K d v)) k at hk
  rw [hk,Finset.sum_apply]
  exact Finset.sum_eq_zero fun d hd => hzero d (hOut d
    (Nat.le_sub_one_of_lt (Nat.sqrt_lt.mp (mem_dyads.mp hd).1)))

theorem generator_motion (m : ℕ) (S : RadialMotion) :
    Function.Commute (Complex.I • generator K i m : Op x.H) (S.act x) := by
  intro v
  simp only [generator, Finset.smul_sum, sum_apply, S.act_sum]
  exact Finset.sum_congr rfl fun d _ => (h d).motion S v

omit h in
/-- Spectral realization of one colour, including the action on all
vectors avoiding its later windows. -/
structure Colour {c : Constants} {x : Realized c} (K : ℕ → Op x.H) (i : ℕ) where
  run : ℝ → Unitary x.H x.H
  spectrum : Spectrum x.H
  group : ∀ s t v, run s (run t v) = run (s+t) v
  continuous : ∀ v, Continuous fun t => run t v
  stone : ∀ t v, run t v = spectrum.bounded (wave t) v
  orbit : ∀ m t v, past x i m v = v →
    run t v = NormedSpace.exp (t • (Complex.I • generator K i m)) v
  graph : ∀ m v w, past x i m v = v →
    (Graph spectrum.operator v w ↔ generator K i m v = w)
  decay : ∀ t, CellFrame.decaysOnFree x (unitaryOp (run t) - 1)

theorem exists_colour : Nonempty (Colour K i) := by
  have hc (m n : ℕ) (hm : m ≤ n) :
      past x i m * generator K i n = generator K i m * past x i m :=
    (past_generator h i hm).trans (generator_past h i m).symm
  obtain ⟨V,H,hg,hc',hS,hO,hG,hd⟩ :=
    exists_prefixGroup x (past x i) (generator K i) (generator_self h i)
      (fun m => (past_projection x i m).2) (fun m => (past_projection x i m).1)
      (past_tendsto x i) hc (past_free x i) (generator_decay h i)
  exact ⟨⟨V,H,hg,hc',hS,hO,hG,hd⟩⟩

end QG.Scalar.Scattering.ParticleCalibration
