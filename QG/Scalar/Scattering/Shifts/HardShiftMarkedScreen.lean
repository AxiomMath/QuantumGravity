import QG.Scalar.Scattering.Shifts.HardShiftMarkedLimit

/-! The physical soft tensor and the transported hard spin rows give a
screened marked section. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private spinScreened_integral from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private screen_weighted_sum from QG.Scalar.Scattering.LateTime.Groups.LogMassSpin

private theorem hardShift_spinScreened_zero {n : ℕ} (p : Shell n) :
    SpinScreened p (fun _ => 0) := by
  intro l i
  simp [Screen]

private theorem hardShift_spinScreened_hardSoft {k : Shell 3}
    {w : Spins 2 → ℂ} {s : Component → ℂ}
    (hW : SpinScreened (Fin.init k) w) (hS : Screen (k 2) s) :
    SpinScreened k (fun a => s (a 2) * w (Fin.init a)) := by
  intro l a
  refine Fin.lastCases ?_ (fun j => ?_) l
  · rw [← Fin.snoc_init_self a]
    simp only [Fin.update_snoc_last, Fin.init_snoc]
    change Screen (k 2) (fun b => s ((Fin.snoc (Fin.init a) b) (Fin.last 2)) * w (Fin.init a))
    rw [show (fun b => s (Fin.snoc (Fin.init a) b (Fin.last 2)) * w (Fin.init a)) =
      fun b => w (Fin.init a) * s b from funext fun b => by rw [Fin.snoc_last, mul_comm]]
    exact Boson.screen_smul (w (Fin.init a)) hS
  · have h := Boson.screen_smul (s (a 2)) (hW j (Fin.init a))
    rw [← Fin.snoc_init_self a]
    simp only [← Fin.snoc_update, Fin.init_snoc]
    exact h

set_option maxHeartbeats 900000 in
private theorem hardShiftFreeSample_screen (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {k : Shell 3} (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) (t : ℝ) (i : Fin 2)
    (u : Sector 2) (hs : ∀ p, SpinScreened p (u p)) (z : Sample) :
    SpinScreened (Fin.init k) (fun a =>
      hardShiftFreePhase c t k i z * sample c k i a u z) := by
  by_cases h : activeSample k z ∧ future (shifted c k i z.1)
  · let P := total k
    let q := k 2
    have hP : P ∈ futureCone := future_total_of_massShell hk
    have hq : P - nullVec q ∈ futureCone := hardShiftMask_complement_cone c hB hsmall hk hm
    obtain ⟨n, hn⟩ := exists_hardShiftTriple_eq hP hq
    have hτ := (hardShiftMask_geometry c hB hsmall k hk hm).2.1
    have hcap : 1 - ⟪n.val,z.2.val⟫_ℝ < Canonical.HardShift.ratio k ^ 2 := by
      rw [← hardShiftTriple_direction hP hq n, hn]
      exact h.1.2
    have hw := (hardShiftChart_spin_action c hP hq n i z.1 z.2
      (hn.symm ▸ h.2) (hn.symm ▸ hτ)
      (show 1 - ⟪n.val,z.2.val⟫_ℝ < Canonical.HardShift.ratio (hardShiftTriple P q n) ^ 2 from by rw [hn]; exact hcap)
      (hs (incoming c (hardShiftTriple P q n) i z.1 z.2))).1
    rw [hn] at hw
    simp only [sample, ite_eq_left h, ← mul_assoc]
    exact spinScreened_const_mul _ hw
  · simp only [sample, ite_eq_right h, mul_zero]
    exact hardShift_spinScreened_zero _

set_option maxHeartbeats 1000000 in
theorem hardShiftFreeMarked_screen (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (t : ℝ) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) (hs : ∀ p, SpinScreened p (u p))
    {k : Shell 3}
    (hrow : massShell k → hardShiftMask c B (arguments k) ≠ 0 → energy k ≤ D →
      ∀ i, hardShiftRowSquare c k i u < ⊤) :
    SpinScreened k (hardShiftFreeMarked c B D t u k) := by
  by_cases h : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D
  · let W (i : Fin 2) (a : Spins 2) := ∫ z, hardShiftFreePhase c t k i z *
      sample c k i a u z ∂sampleMeasure
    have hI (i : Fin 2) (a : Spins 2) :
        Integrable (fun z => hardShiftFreePhase c t k i z * sample c k i a u z) sampleMeasure :=
      (hardShiftFreeSample_pointwise c hB hsmall h.1 h.2.1 t i a hu hs).2 (hrow h.1 h.2.1 h.2.2 i)
    have hW (i : Fin 2) : SpinScreened (Fin.init k) (W i) :=
      spinScreened_integral (ae_of_all _ fun z => hardShiftFreeSample_screen c hB hsmall h.1 h.2.1 t i u hs z)
        (hI i)
    have hS (i : Fin 2) := hardShiftSoft_screen k i (h.1.1 2)
    have hfull (i : Fin 2) : SpinScreened k (fun a => (soft k i (a 2) : ℂ) * W i (Fin.init a)) :=
      hardShift_spinScreened_hardSoft (hW i) (hS i)
    have hsum : SpinScreened k (fun a => ∑ i : Fin 2, (soft k i (a 2) : ℂ) * W i (Fin.init a)) := by
      intro l a
      simpa only [one_mul] using screen_weighted_sum (fun _ : Fin 2 => 1)
        (fun i b => (soft k i (Function.update a l b 2) : ℂ) * W i (Fin.init (Function.update a l b)))
        (fun i => hfull i l a)
    have heq : hardShiftFreeMarked c B D t u k =
        fun a => ((-c.vertex * hardShiftMask c B (arguments k) / (2 * radius k) : ℝ) : ℂ) *
          ∑ i : Fin 2, (soft k i (a 2) : ℂ) * W i (Fin.init a) := by
      funext a
      rw [hardShiftFreeMarked, ite_eq_left h]
      rfl
    rw [heq]
    exact spinScreened_const_mul _ hsum
  · have heq : hardShiftFreeMarked c B D t u k = fun _ => 0 := by
      funext a
      rw [hardShiftFreeMarked, ite_eq_right h]
    rw [heq]
    exact hardShift_spinScreened_zero _

theorem hardShiftFreeMarked_zero_at_massCap (c : Constants) {B : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass / 2) (u : Sector 2) :
    hardShiftFreeMarked c B c.mass 0 u = Canonical.HardShift.marked (hardShiftData c hB hsmall) u := by
  ext k a
  by_cases h : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0
  · have he : 0 < energy k := (norm_nonneg _).trans_lt (future_total_of_massShell h.1)
    have hp : arguments k ∈ positiveWindow := ⟨he,h.1.2,norm_pos_iff.mpr (h.1.1 2)⟩
    have houter := hardShiftMask_support c hB ⟨subset_tsupport _ h.2,hp⟩
    have hE : energy k ≤ c.mass := by
      have hb : energy k < B/2 := houter.1
      linarith
    have h' : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass :=
      ⟨h.1,h.2,hE⟩
    have hg : massShell k ∧ (hardShiftData c hB hsmall).mask (arguments k) ≠ 0 := h
    rw [hardShiftFreeMarked, ite_eq_left h', Canonical.HardShift.marked, ite_eq_left hg]
    simp only [hardShiftData, hardShiftFreePhase_zero, one_mul]
  · have hg : ¬ (massShell k ∧ (hardShiftData c hB hsmall).mask (arguments k) ≠ 0) := h
    have h' : ¬ (massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass) :=
      fun h' => h ⟨h'.1,h'.2.1⟩
    rw [hardShiftFreeMarked, ite_eq_right h', Canonical.HardShift.marked, ite_eq_right hg]

end QG.Scalar.Scattering
