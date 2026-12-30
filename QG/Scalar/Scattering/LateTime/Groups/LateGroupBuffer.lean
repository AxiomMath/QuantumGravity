import QG.Scalar.Scattering.LateTime.Groups.LateGroupRemoval
import QG.Scalar.Scattering.LateTime.Groups.LateGroupLine
import QG.Scalar.Scattering.LateTime.Angles.LateLocalBoost

/-! Polynomial secants of the radial speed and a uniform buffer for
each admissible group. Distinct labels use the same neighbourhood. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {X : Type} [NormedAddCommGroup X] {n : ℕ}

theorem LateLocal.sum_mem {Y ι : Type} [NormedAddCommGroup Y] {S : ℝ → Set X}
    (s : Finset ι) {f : ι → ℝ → X → Y} (h : ∀ i ∈ s, LateLocal S (f i)) :
    LateLocal S (fun η x => ∑ i ∈ s, f i η x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (LateLocal.const (S := S) (0 : Y))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Uniform over a finite list of local tests, including their neighbourhoods. -/
theorem late_local_uniform {ι Y : Type} [Finite ι] [NormedAddCommGroup Y]
    {S : ℝ → Set X} {f : ι → ℝ → X → Y} (h : ∀ i, LateLocal S (f i)) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, ∀ x ∈ S η, ∀ y, ‖x-y‖ ≤ η^m →
      LateSecant (η^m)⁻¹ ‖x-y‖ (f i η x) (f i η y) := by
  let := Fintype.ofFinite ι
  choose a ha using fun i => (h i).grow
  refine ⟨Finset.univ.sup a,fun m hm => eventually_all.mpr fun i => ha i _ ?_⟩
  exact (Finset.le_sup (Finset.mem_univ i)).trans hm

namespace LateLocal

variable {S : ℝ → Set X} {u : ℝ → X → Shell n} (h : LateLocal S u)

include h

theorem group_vector (B : Finset (Fin n)) :
    LateLocal S (fun η x => lateGroupVector B (u η x)) :=
  LateLocal.sum B (fun i => h.leg i)

theorem group_energy (B : Finset (Fin n)) :
    LateLocal S (fun η x => lateGroupEnergy B (u η x)) :=
  LateLocal.sum B (fun i => (h.leg i).norm)

theorem group_rate (I : Finset (Fin n)) (π : SignedPhasePartition n)
    (hf : ∀ a ∈ π, LateFloor S (fun η x => ‖lateGroupVector a.1 (u η x)‖)) :
    LateLocal S (fun η x => lateGroupRate I π (u η x)) := by
  unfold lateGroupRate
  apply LateLocal.sum_mem
  intro a ha
  have hd := ((h.group_energy I).smul (h.group_vector (a.1 ∩ I))).sub
    ((h.group_energy (a.1 ∩ I)).smul (h.group_vector I))
  exact ((h.group_vector a.1).unit (hf a ha)).inner hd

theorem group_slope (I : Finset (Fin n)) (π : SignedPhasePartition n)
    (hf : ∀ a ∈ π, LateFloor S (fun η x => ‖lateGroupVector a.1 (u η x)‖))
    (he : LateFloor S (fun η x => lateGroupEnergy I (u η x))) :
    LateLocal S (fun η x => lateGroupSlope I π (u η x)) :=
  (h.group_rate I π hf).div (h.group_energy I) he

end LateLocal

private def groupRegion (n : ℕ) (η : ℝ) : Set (Shell n) :=
  {k | ‖k‖ ≤ 1 ∧ LateGroupRegular η k}

private theorem group_buffer_prices (n : ℕ) :
    ∃ r : ℕ, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ groupRegion n η,
    ∀ y, ‖x-y‖ ≤ η^r →
      (∀ B : Finset (Fin n), B.Nonempty →
        |‖lateGroupVector B x‖ - ‖lateGroupVector B y‖| ≤ η^5 ∧
        ‖unitDirection (lateGroupVector B x) - unitDirection (lateGroupVector B y)‖ ≤ η^5) ∧
      ∀ I : Finset (Fin n), ∀ π : SignedPhasePartition n, IsSignedPhasePartition π →
        |lateGroupRate I π x - lateGroupRate I π y| ≤ η^5 := by
  let S := groupRegion n
  have h : LateLocal S (fun _ x => x) := LateLocal.input (M:=1) fun _ _ hx => hx.1
  have hf (B : Finset (Fin n)) (hb : B.Nonempty) :
      LateFloor S (fun _ x => ‖lateGroupVector B x‖) :=
    LateFloor.parameter.mono fun _ _ hx => hx.2.1 B hb
  let F (B : {B : Finset (Fin n) // B.Nonempty}) (_ : ℝ) (x : Shell n) :=
    (‖lateGroupVector B.1 x‖,unitDirection (lateGroupVector B.1 x))
  let G (z : Finset (Fin n) × {π : SignedPhasePartition n // IsSignedPhasePartition π})
      (_ : ℝ) := lateGroupRate z.1 z.2.1
  obtain ⟨a,ha⟩ := late_local_uniform (f:=F) fun B =>
    (h.group_vector B.1).norm.pair ((h.group_vector B.1).unit (hf B.1 B.2))
  obtain ⟨b,hb⟩ := late_local_uniform (f:=G) fun z =>
    h.group_rate z.1 z.2.1 (fun p hp => hf p.1 (z.2.2.1 p hp))
  let m := max a b
  refine ⟨m+5,?_⟩
  filter_upwards [ha m (le_max_left _ _),hb m (le_max_right _ _),Ioc_mem_nhdsGT one_pos]
    with η hv hr hη x hx y hy
  have hy' := hy.trans (pow_le_pow_of_le_one hη.1.le hη.2 (by omega : m ≤ m+5))
  have hd : (η^m)⁻¹ * ‖x-y‖ ≤ η^5 := by
    rw [inv_mul_le_iff₀ (pow_pos hη.1 _),← pow_add]
    exact hy
  constructor
  · intro B hB
    have H := (hv ⟨B,hB⟩ x hx y hy').diff.trans hd
    rw [Prod.norm_def] at H
    exact ⟨(Real.norm_eq_abs _).symm.trans_le ((le_max_left _ _).trans H),
      (le_max_right _ _).trans H⟩
  intro I π hp
  exact (Real.norm_eq_abs _).symm.trans_le ((hr (I,⟨π,hp⟩) x hx y hy').diff.trans hd)

theorem late_group_buffer (n : ℕ) :
    ∃ r : ℕ, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (I : Finset (Fin n)) (π : SignedPhasePartition n),
    IsSignedPhasePartition π → ∀ x, ‖x‖ ≤ 1 → LateGroupGood I π η x →
    ∀ y, ‖x-y‖ ≤ η^r → LateGroupGood I π (η^2) y := by
  obtain ⟨r,hr⟩ := group_buffer_prices n
  refine ⟨r,?_⟩
  filter_upwards [hr,Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)] with η hm he
  intro I π hp x hx hg y hy
  obtain ⟨hv,hRate⟩ := hm x ⟨hx,hg.1⟩ y hy
  have hη := he.1
  have h₁ := he.2.trans (by norm_num : (1:ℝ)/8 ≤ 1)
  have hp₁ := pow_le_pow_of_le_one hη.le h₁ (by decide : 2 ≤ 5)
  have hp₂ := pow_le_pow_of_le_one hη.le h₁ (by decide : 5 ≤ 2*4)
  have hs : η^2 ≤ η/8 := by nlinarith only [mul_le_mul_of_nonneg_left he.2 hη.le]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro B hB
    linarith only [le_trans (le_abs_self _) (hv B hB).1,hg.1.1 B hB,hp₁,hs,hη]
  · intro B C hB hC hd
    have h := norm_sub_norm_le (unitDirection (lateGroupVector B x) - unitDirection (lateGroupVector C x))
      (unitDirection (lateGroupVector B y) - unitDirection (lateGroupVector C y))
    rw [sub_sub_sub_comm] at h
    have hh := h.trans ((norm_sub_le _ _).trans (add_le_add (hv B hB).2 (hv C hC).2))
    linarith only [hh,hg.1.2 B C hB hC hd,hp₁,hs,hη]
  intro hsep
  have hh := (abs_sub_abs_le_abs_sub _ _).trans (hRate I π hp)
  rw [← pow_mul]
  have h₅ : η^5 ≤ η^4/8 := by
    rw [pow_succ,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left he.2 (pow_nonneg hη.le _)
  have hlow : η^4/4 ≤ |lateGroupRate I π x| := hg.2 hsep
  refine (div_le_self (pow_nonneg hη.le (2*4)) (by norm_num : (1:ℝ) ≤ 4)).trans
    (hp₂.trans (h₅.trans ?_))
  linarith only [hlow,hh,h₅]

end QG.Scalar.Scattering
