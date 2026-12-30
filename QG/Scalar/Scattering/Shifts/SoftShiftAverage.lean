import QG.Scalar.Scattering.SoftLimits.Packets.CollisionReachability
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandData
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkedSymmetry
import QG.Scalar.Scattering.Shifts.SoftShiftImage
import QG.Scalar.Scattering.Radial.OccupationRadialValid

/-! The normalized soft output on the band where only the last slot
can be the radiated leg. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private permutedShellSet_perm_mem from QG.Scalar.Scattering.SoftLimits.Packets.CollisionReachability
open private symmetrize_pointwise_perm from QG.Scalar.Scattering.Radial.OccupationRadialValid

private theorem softHard_first {α : Type} (k : Fin 3 → α) :
    firstTwo (k ∘ Equiv.swap 0 1) = firstTwo k ∘ Equiv.swap 0 1 := by
  funext i
  fin_cases i <;> rfl

private theorem softHard_band {V : Set (Shell 2)} {r R : ℝ} (k : Shell 3) :
    let P := {p : Shell 3 | firstTwo p ∈ permutedShellSet V ∧ ‖p 2‖ ∈ Icc r R}
    k ∘ Equiv.swap 0 1 ∈ P ↔ k ∈ P := by
  simp only [mem_ofPred_eq, softHard_first, permutedShellSet_perm_mem]
  rfl

private theorem softHard_smaller {U V : Set (Shell 2)} (hUV : Hard U V)
    {r R : ℝ} (hr : 0 < r) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ k : Shell 3, firstTwo k ∈ V → ‖k 2‖ ∈ Icc r R →
      let y := ![a • k 0, a • k 1, a ^ 6 • k 2]
      ∀ i : Fin 2, ‖y 2‖ < ‖y i.castSucc‖ := by
  obtain ⟨δ,hδ,hleg⟩ := (softBand_data (R := R) hUV hr).2.1
  have hlim : Tendsto (fun a : ℝ => a^5 * R) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun a : ℝ => a^5 * R) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin, hlim.eventually_lt_const hδ] with a ha hsmall k hk hrk y i
  have h : 0 < a := ha
  have he : y i.castSucc = a • k i.castSucc := by fin_cases i <;> rfl
  rw [he,show y 2 = a^6 • k 2 from rfl, norm_smul,norm_smul,
    Real.norm_of_nonneg h.le,Real.norm_of_nonneg (pow_nonneg h.le _),
    pow_succ',mul_assoc]
  exact mul_lt_mul_of_pos_left
    (((mul_le_mul_of_nonneg_left hrk.2 (pow_nonneg h.le 5)).trans_lt hsmall).trans_le
      (hleg k ⟨hk,hrk⟩ i.castSucc)) h

private theorem softHard_profile (c : Constants) (a t : ℝ) (u : Sector 2)
    (k : Shell 3) (j : Spins 3) :
    softShiftProfile c a t (symmetrize u) (k ∘ Equiv.swap 0 1) (j ∘ Equiv.swap 0 1) =
      softShiftProfile c a t (symmetrize u) k j := by
  have trace (s) (p : Shell 2) :
      softTrace c a s (p ∘ Equiv.swap 0 1) (k 2) (j 2) = softTrace c a s p (k 2) (j 2) := by
    cases j 2 with
    | inl ij =>
      rcases ij with ⟨l,m⟩
      exact Equiv.sum_comp (Equiv.swap (0:Fin 2) 1) (fun i =>
        (Tsoft (nullVec (p i)) (unitDirection (k 2)) l m : ℂ) * formation c a s (p i) (k 2))
    | inr => rfl
  simp only [softShiftProfile,softHard_first,symmetrize_pointwise_perm,
    show (j ∘ Equiv.swap 0 1) 2 = j 2 from rfl,
    show (k ∘ Equiv.swap 0 1) 2 = k 2 from rfl,trace]

/-- The two square roots of three from raising and testing convert the
six-term average into an average over the two hard labels. -/
theorem softShift_average (c : Constants) {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    (a t : ℝ) (u : Sector 2) (k : Shell 3)
    (hk : let y := ![a • k 0, a • k 1, a ^ 6 • k 2]
          ∀ i : Fin 2, ‖y 2‖ < ‖y i.castSucc‖) (j : Spins 3) :
    let T := hardShiftFreeMarked c B c.mass t (rescalePacket a (symmetrize u))
    let Z := softShiftProfile c a t (symmetrize u)
    let E := softShiftImage c B c.mass a t (symmetrize u) - Z
    (a:ℂ)^7 * ((3:ℂ) • symmetrize T) ![a • k 0, a • k 1, a^6 • k 2] j - Z k j =
      (E k j + E (k ∘ Equiv.swap 0 1) (j ∘ Equiv.swap 0 1))/2 := by
  intro T Z E
  let q : Shell 3 := ![a • k 0, a • k 1, a^6 • k 2]
  have hsym := hardShiftFreeMarked_symmetrize c hB hb t (rescalePacket a (symmetrize u)) q hk j
  have h₁ : softShiftShell a (firstTwo k) (k 2) = q := by rw [softShiftShell_apply]; rfl
  have h₂ : softShiftShell a (firstTwo (k ∘ Equiv.swap 0 1)) ((k ∘ Equiv.swap 0 1) 2) =
      q ∘ Equiv.swap 0 1 := by
    rw [softShiftShell_apply]
    funext i
    fin_cases i <;> rfl
  change (a:ℂ)^7 * ((3:ℂ) • symmetrize T) q j - Z k j = _
  simp only [Pi.smul_apply,smul_eq_mul,E,Pi.sub_apply,Z,softHard_profile,T,
    softShiftImage,h₁,h₂,hsym]
  ring

end QG.Scalar.Scattering
