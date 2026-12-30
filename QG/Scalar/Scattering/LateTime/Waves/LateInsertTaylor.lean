import QG.Scalar.Scattering.LowerClock.LateInsertStep
import QG.Scalar.Scattering.Shifts.LateTaylorChain
import QG.Scalar.Scattering.Shifts.LateShiftEscape

/-! A Taylor polynomial for the physical insertion. All entries use the
same shrinking angular gate. The count cutoff grows only with the order. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private lowerClock_free_boundedEnergy lowerClock_free_finiteCount
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Cutoff} {d : ActiveBands.Data} {B b : ℝ}

/-- The translated product with chronological count cutoffs. -/
def lateProduct (G : LowerClockGatedOperator p A ϑ d b) (N k : ℕ) (t : ℝ) (j : ℕ) : Op x.H :=
  orderedEndProduct id fun i : Fin j =>
    delayFreeConjugate x (lateCompression G (N + (i.val+1)*(k+2))) t

def lateTaylor (G : LowerClockGatedOperator p A ϑ d b) (N k : ℕ) (t : ℝ) (u : x.H.E) : x.H.E :=
  ∑ j ∈ Finset.range k, ((j.factorial : ℝ)⁻¹) • lateProduct G N k t j u

private theorem lateTaylor_free (G : LowerClockGatedOperator p A ϑ d b)
    (N k : ℕ) (t : ℝ) (u : x.H.E) :
    lateTaylor G N k t u = x.F.free (-t)
      (∑ j ∈ Finset.range k, ((j.factorial : ℝ)⁻¹) • (orderedEndProduct id
        (fun i : Fin j => lateCompression G (N + (i.val+1)*(k+2))) (x.F.free t u))) := by
  unfold lateTaylor
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  clear hj
  simp only [← Complex.coe_smul, map_smul]
  congr 1
  induction j with
  | zero =>
    change u = x.F.free (-t) (x.F.free t u)
    simpa only [neg_neg] using (delay_free_cancel x (-t) u).symm
  | succ j ih =>
    let T := lateCompression G (N + (j+1)*(k+2))
    change x.F.free (-t) (T (x.F.free t (lateProduct G N k t j u))) =
      x.F.free (-t) (T _)
    rw [ih,delay_free_cancel]
    rfl

/-- Arbitrary absolute precision on the low count band, uniform over
all real dates. The threshold can still be chosen after the energy. -/
theorem late_insert_taylor (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (core : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hgain : LowerGainOrdinaryRows p A) (hprice : LateOrdinaryRows p A) (N k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ {b : ℝ}, (Real.exp 1)^k * h < b →
      ∀ G : LowerClockGatedOperator p A ϑ d b, ∀ u : x.H.E,
        boundedEnergy x h u → finiteCount x N u → ∀ t : ℝ,
        ‖lateInsert L t u - lateTaylor G N k t u‖ ≤ C * h^k * ‖u‖ := by
  let r := Real.exp 1
  have hr : 0 < r := Real.exp_pos _
  have hr' : 1 ≤ r := Real.one_le_exp (by norm_num)
  choose M hM hstep using fun j : Fin k =>
    late_insert_step L hp core g hgain hprice (N + j.val*(k+2)) k
  let P (j : Fin k) := M j * (r^j.val + (r^j.val)^k)
  have hP (j : Fin k) : 0 ≤ P j := by dsimp only [P]; positivity [hM j]
  let D := 1 + ∑ j, P j
  have hD : 0 < D := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => hP j)
  have hle (j : Fin k) : P j ≤ D :=
    (Finset.single_le_sum (fun i _ => hP i) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨D^k + k*D,by positivity,?_⟩
  filter_upwards [eventually_all.mpr fun j : Fin k =>
    eventually_nhdsGT_zero_mul_left (pow_pos hr j.val) (hstep j),
    Ioo_mem_nhdsGT (div_pos one_pos hD)] with h hsteps hh
  intro b hb G u hu hN t
  let S (j : ℕ) := lateCompression G (N + (j+1)*(k+2))
  have hsmall : D*h ≤ 1 := (mul_comm _ _).trans_le ((lt_div_iff₀ hD).mp hh.2).le
  rw [lateTaylor_free]
  change ‖x.F.free (-t) (L.insert.run 1 (x.F.free t u)) - x.F.free (-t) _‖ ≤ _
  rw [← map_sub,free_norm]
  refine (late_taylor_chain L.insert S N k hD.le hh.1 hsmall ?_ (x.F.free t u)
    (lowerClock_free_boundedEnergy t hu) (lowerClock_free_finiteCount t hN)).trans_eq
      (by rw [free_norm])
  intro i hi v hv hn
  let j : Fin k := ⟨i,hi⟩
  have hs : r * (r^i*h) < b := by
    rw [← mul_assoc,← pow_succ']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr' hi) hh.1.le).trans_lt hb
  have he := hsteps j hs G v hv hn
  dsimp only [j] at he
  rw [← mul_assoc,← pow_succ',Nat.add_assoc N,← Nat.succ_mul] at he
  obtain ⟨hE,hC,hsize,y,hy,herr⟩ := he
  refine ⟨hE,hC,hsize.trans ?_,y,hy,herr.trans ?_⟩
  · have hD' : M j * r^i ≤ D :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (pow_nonneg hr.le i) k))
        (hM j)).trans (hle j)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD' hh.1.le) (norm_nonneg _)
  · have hD' : M j * (r^i)^k ≤ D :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hr.le i))
        (hM j)).trans (hle j)
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD'
      (pow_nonneg hh.1.le k)) (norm_nonneg _)

end QG.Scalar.Scattering
