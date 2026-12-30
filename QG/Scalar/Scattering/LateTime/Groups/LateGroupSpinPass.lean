import QG.Scalar.Scattering.LateTime.Groups.LatePass
import QG.Scalar.Scattering.LateTime.Groups.LateGroupTrim
import QG.Scalar.Scattering.LateTime.Groups.LateGroupTransport
import QG.Scalar.Scattering.LateTime.Groups.LateGroupSample
import QG.Scalar.Scattering.LateTime.Groups.LateGroupSpin

/-! A spin multiplier preserves a separated phase after discarding a small
part of the Cartesian column. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

set_option synthInstance.maxHeartbeats 140000

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cartesianMeasure from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn

private theorem spin_pass_pow_cancel {s : ℝ} (hs : 0 < s) (a b : ℕ) :
    (s^a)⁻¹ * s^(a+b) = s^b := by
  rw [pow_add,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hs.ne'),one_mul]

private theorem spin_pass_price {s t : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/6))
    {p r a j b H : ℕ} (hl : 2*j+(p+a*r)+(b+1) ≤ H)
    (ht : |t| = (s^H)⁻¹) :
    2*((s^j)⁻¹)^2*((s^p)⁻¹ + (|t| * s^(2*j+(p+a*r)+(b+1)) +
      (s^p)⁻¹*((s^a)^r)⁻¹)) ≤ |t| * s^b := by
  let R := p+a*r
  let l := 2*j+R+(b+1)
  let P := (s^j)⁻¹
  have hs₁ : s ≤ 1 := hs.2.trans (by norm_num)
  have hpR : (s^p)⁻¹ ≤ (s^R)⁻¹ :=
    inv_anti₀ (pow_pos hs.1 _) (pow_le_pow_of_le_one hs.1.le hs₁ (by dsimp only [R]; omega))
  have hK : (s^p)⁻¹*((s^a)^r)⁻¹ = (s^R)⁻¹ := by
    dsimp only [R]
    rw [pow_add,pow_mul,mul_inv]
  have hpow : P^2 = (s^(2*j))⁻¹ := by
    dsimp only [P]
    rw [show 2*j = j*2 by omega,pow_mul,inv_pow]
  have htime : P^2 * (s^R)⁻¹ ≤ |t| * s^(b+1) := by
    rw [hpow,← mul_inv,← pow_add]
    calc
      _ = (s^l)⁻¹ * s^(b+1) := by
        rw [show s^l = s^(2*j+R)*s^(b+1) from pow_add _ _ _,
          mul_inv,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hs.1.ne'),mul_one]
      _ ≤ _ := by
        rw [ht]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (pow_pos hs.1 _) (pow_le_pow_of_le_one hs.1.le hs₁ hl))
          (pow_nonneg hs.1.le _)
  have hvariation : P^2 * (|t| * s^l) ≤ |t| * s^(b+1) := by
    calc
      _ = |t| * (P^2 * s^l) := by ring
      _ = |t| * s^(R+(b+1)) := by
        rw [hpow,show l = 2*j+(R+(b+1)) by dsimp only [l]; omega,spin_pass_pow_cancel hs.1]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hs.1.le hs₁ (by omega)) (abs_nonneg _)
  change 2*P^2*((s^p)⁻¹ + (|t| * s^l + (s^p)⁻¹*((s^a)^r)⁻¹)) ≤ _
  rw [hK]
  calc
    _ = 2*(P^2*(s^p)⁻¹ + (P^2*(|t| * s^l) + P^2*(s^R)⁻¹)) := by ring
    _ ≤ 2*(|t| * s^(b+1) + (|t| * s^(b+1) + |t| * s^(b+1))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        ((mul_le_mul_of_nonneg_left hpR (sq_nonneg P)).trans htime)
        (add_le_add hvariation htime)) (by norm_num)
    _ = (6*s)*(|t| * s^b) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (pow_nonneg hs.1.le _)) (by linarith only [hs.2])

/-- Each orientation acts on one mode with uniform size and variation exponents. -/
theorem late_group_spin_pass (c : Constants) (out : Bool) (m n : ℕ)
    (i j : Spins (2+m)) :
    LatePass (lateGroupModes c m n) (lateGroupModes c m n)
      (fun _ : Unit => lateGroupSpin c out m n i j) := by
  let A : Shell n × Shell (2+m) → ℂ := fun z => lateGroupTransport c out i j z.2
  let S (δ : ℝ) : Set (Shell n × Shell (2+m)) :=
    {z | ‖z‖ ≤ 1 ∧ LateLabRegion δ 1 (c.hbar • z.2)}
  have hid : LateLocal S (fun _ z => z) := LateLocal.input (M := 1) fun _ _ hz => hz.1
  have hlocal : LateLocal S (fun _ z => A z) :=
    LateLocal.group_transport c out i j hid.snd fun _ _ hz => hz.2
  obtain ⟨d,hd⟩ := hlocal
  obtain ⟨r,hr⟩ := late_group_trim c m n
  refine ⟨⟨1,zero_le_one,fun _ => norm_lateGroupSpin_le c out m n i j⟩,?_⟩
  intro F hF
  let E := min F 1
  refine ⟨E,lt_min hF one_pos,?_⟩
  intro p k
  let a := p+k+1
  let J := (a*24)*d
  refine ⟨p+J,?_⟩
  intro b
  let l := 2*J+(p+a*r)+(b+1)
  refine ⟨l,?_⟩
  intro H hl
  have ha : a ≠ 0 := by dsimp only [a]; omega
  have htend : Tendsto (fun s : ℝ => s^(a*24)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) :=
    late_group_power (Nat.mul_ne_zero ha (by decide))
  filter_upwards [Ioc_mem_nhdsGT (show 0 < (1:ℝ)/6 by norm_num),
      Ioc_mem_nhdsGT c.quantum, (late_group_power ha).eventually hr,
      htend.eventually hd] with s hs hc htrim hsec t ht _ u hu
  rcases hu with ⟨π,hπ,f,hf,hu⟩
  let η := s^a
  let D := (s^p)⁻¹
  let L := |t| * s^l
  let K := (η^r)⁻¹
  let T := (s^J)⁻¹
  have hs₁ : s ≤ 1 := hs.2.trans (by norm_num)
  have hη : 0 < η := pow_pos hs.1 _
  have hD : 0 ≤ D := inv_nonneg.mpr (pow_nonneg hs.1.le _)
  have hL : 0 ≤ L := by dsimp only [L]; positivity [hs.1]
  have hK : 0 ≤ K := inv_nonneg.mpr (pow_nonneg hη.le _)
  have hT : 1 ≤ T := by
    simpa only [inv_one] using inv_anti₀ (pow_pos hs.1 J) (pow_le_one₀ hs.1.le hs₁)
  have h₀ : η^8 ≤ s := by
    dsimp only [η]
    rw [← pow_mul]
    simpa only [pow_one] using
      (pow_le_pow_of_le_one hs.1.le hs₁ (show 1 ≤ a*8 by omega))
  obtain ⟨v,g,huv,hg,hgood,hv⟩ := htrim hD hL hπ hf hu
  let w := fun x => A x * g x
  have hweight : lateGroupWeight (0:ℝ) A (fun _ => 0) id g = w := by
    funext x
    simp [lateGroupWeight,cis,w]
  have hnear (x : Shell n × Shell (2+m)) (hx : w x ≠ 0)
      (y : Shell n × Shell (2+m)) (hy : ‖x-y‖ ≤ T⁻¹) :
      ‖x-y‖ ≤ T*‖x-y‖ ∧ LateSecant T ‖x-y‖ (A x) (A y) ∧
        (w y ≠ 0 → |(0:ℝ)-0| ≤ 0*T*‖x-y‖) := by
    have hxg : g x ≠ 0 := right_ne_zero_of_mul hx
    obtain ⟨hn,henergy⟩ := hg.support x hxg
    have hreg := (hgood x hxg).1
    have hLab := late_group_margin hreg
      (show η^8 ∈ Ioc (0:ℝ) 1 from ⟨pow_pos hη _,h₀.trans hs₁⟩) (h₀.trans hc.2) henergy
    have hmem : x ∈ S (s^(a*24)) := by
      refine ⟨hn,?_⟩
      have hpower : s^(a*24) = (η^8)^3 := by dsimp only [η]; rw [← pow_mul,← pow_mul]
      rw [hpower]
      exact ⟨hLab.energy.trans (min_le_right _ _),hLab.mass,hLab.leg⟩
    refine ⟨le_mul_of_one_le_left (norm_nonneg _) hT,?_,by simp⟩
    simpa only [← pow_mul] using hsec x hmem y (by simpa only [T,inv_inv,← pow_mul,J] using hy)
  have hh := late_group_weight (add_nonneg hL (mul_nonneg hD hK)) hD hT
    (α := 0) (t := 0) (φ := fun _ => 0) (p := id) (A := A)
    le_rfl (fun x => hg.size x) (fun x y => hg.lip x y)
    (by simpa only [hweight,id_eq] using hnear)
  have hpoint : ∀ x, ‖w x‖ ≤ T*D := by simpa only [hweight] using hh.1
  have hLip : ∀ x y, ‖w x-w y‖ ≤ 2*T^2*(D+(L+D*K))*‖x-y‖ := by
    simpa only [hweight,abs_zero,zero_mul,add_zero] using hh.2
  let B := lateGroupSpin c out m n i j
  refine ⟨B v,?_ ,π,hπ,w,?_,?_⟩
  · rw [← B.map_sub]
    calc
      _ ≤ ‖B‖*‖u-v‖ := B.le_opNorm _
      _ ≤ ‖u-v‖ := mul_le_of_le_one_left (norm_nonneg _) (norm_lateGroupSpin_le c out m n i j)
      _ ≤ D*η := huv
      _ = s^(k+1) := by dsimp only [D,η,a]; rw [show p+k+1 = p+(k+1) by omega,spin_pass_pow_cancel hs.1]
      _ ≤ s^k := pow_le_pow_of_le_one hs.1.le hs₁ (by omega)
  · refine ⟨fun x => (hpoint x).trans_eq ?_,fun x hx => ?_,fun x y => ?_⟩
    · dsimp only [T,D]
      rw [pow_add,mul_inv,mul_comm]
    · have hxg : g x ≠ 0 := right_ne_zero_of_mul hx
      exact ⟨(hg.support x hxg).1,(hg.support x hxg).2.trans (min_le_left _ _)⟩
    · exact (hLip x y).trans (mul_le_mul_of_nonneg_right (spin_pass_price (p := p) (r := r) (a := a) (j := J) (b := b) hs hl ht) (norm_nonneg _))
  · change ⇑(B v) =ᵐ[lowerClock_cartesianMeasure m n] lateGroupTerm c π t w
    have hv' : ⇑v =ᵐ[lowerClock_cartesianMeasure m n] lateGroupTerm c π t g := hv
    filter_upwards [lateGroupSpin_ae c out m n i j v,hv'] with x hx hvg
    rw [hx,hvg,lateGroupTerm,lateGroupTerm]
    change A x * (_ * g x) = _ * (A x * g x)
    rw [mul_left_comm]

end QG.Scalar.Scattering
