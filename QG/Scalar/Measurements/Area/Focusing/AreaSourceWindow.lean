import QG.Scalar.Measurements.Area.Focusing.AreaProbe
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! The common compact source window and the exact angular lists. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Canonical.AreaSource
open QG.Scalar.Barriers
open scoped Classical ContDiff Topology

namespace QG.Scalar.Laboratory

theorem exists_areaSourceWindow {I : Band} {Y : Profile} (hY : smoothList Y I.range) :
    Nonempty (Window I Y) := by
  obtain ⟨K, hK, hInside, hSupport⟩ := hY.1
  let E := insert I.center K
  have hE : IsCompact E := hK.insert _
  have hE' : E ⊆ I.range := by
    refine insert_subset ⟨?_, ?_⟩ hInside <;> dsimp [Band.A, Band.B] <;> linarith [I.inside.1]
  have hne : E.Nonempty := ⟨I.center, mem_insert _ _⟩
  obtain ⟨a, ha, hMin⟩ := hE.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨b, hb, hMax⟩ := hE.exists_isMaxOn hne continuous_id.continuousOn
  have haA : I.A < a := (hE' ha).1
  have hbB : b < I.B := (hE' hb).2
  have hab : a ≤ b := hMin hb
  let lo := (I.A + a) / 2
  let hi := (b + I.B) / 2
  let m := min ((a - lo) / 2) ((hi - b) / 2)
  have hlo : I.A < lo := by dsimp [lo]; linarith
  have hhi : hi < I.B := by dsimp [hi]; linarith
  have hla : lo < a := by dsimp [lo]; linarith
  have hbh : b < hi := by dsimp [hi]; linarith
  let mid := (I.A + lo) / 2
  let radius := (lo - I.A) / 4
  have hp : 0 < radius := by dsimp [radius]; linarith
  let anchor : ContDiffBump mid := ⟨radius / 2, radius, by positivity, by linarith⟩
  let mollifier : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  refine ⟨⟨lo, hi, ⟨hlo, (hla.trans_le hab).trans hbh, hhi⟩, m,
    lt_min (by linarith) (by linarith), ?_, anchor.normed volume, anchor.contDiff_normed,
    ?_, anchor.integral_normed, mollifier.normed volume, mollifier.contDiff_normed,
    mollifier.normed_neg, mollifier.nonneg_normed, ?_, mollifier.integral_normed⟩⟩
  · intro j u hu
    have he : u ∈ E := mem_insert_of_mem _ (hSupport j hu)
    have hl : a ≤ u := hMin he
    have hr : u ≤ b := hMax he
    exact ⟨by linarith [min_le_left ((a-lo)/2) ((hi-b)/2)],
      by linarith [min_le_right ((a-lo)/2) ((hi-b)/2)]⟩
  · rw [anchor.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro u hu
    change mid - radius ≤ u ∧ u ≤ mid + radius at hu
    dsimp [mid, radius] at hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [mollifier.tsupport_normed_eq, Real.closedBall_eq_Icc]
    simp [mollifier]

/-- One radius cutoff works for the signal, anchor location, and the band boundary. -/
theorem exists_areaSource_windowCutoff {I : Band} {Y : Profile} (A : Window I Y) :
    ∃ δ₀ > (0 : ℝ), δ₀ < min A.margin (min (A.lo - I.A) (I.B - A.hi)) := by
  have h := lt_min A.marginPositive
    (lt_min (sub_pos.mpr A.inside.1) (sub_pos.mpr A.inside.2.2))
  exact ⟨_, half_pos h, half_lt_self h⟩

local instance areaSourceFiniteSpecies : Fintype Species where
  elems := {.scalar, .odd, .polar}
  complete s := by cases s <;> simp

/-- Every allowed normalized angular row through degree `J`. -/
def areaSourceLines (S : Set Species) (J : ℕ) : Finset ModeIndex :=
  (Finset.univ.image (fun p : Σ s : Species, Σ n : Fin (J + 1),
    Fin (2 * (n.val + start s) + 1) => multiplet p.1 p.2.1.val p.2.2)).filter
      (fun j => j.type ∈ S ∧ j.degree ≤ J)

theorem mem_areaSourceLines {S : Set Species} {J : ℕ} {j : ModeIndex} :
    j ∈ areaSourceLines S J ↔ j.type ∈ S ∧ j.degree ≤ J := by
  rw [areaSourceLines, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨⟨s,n,k⟩, hk⟩ := modeEquiv.surjective j
  have hdeg : n + start s ≤ J := by rw [← hk] at h; exact h.2
  have hn : n < J + 1 := Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans hdeg)
  exact Finset.mem_image.mpr ⟨⟨s, ⟨n, hn⟩, k⟩, Finset.mem_univ _, hk⟩


end QG.Scalar.Laboratory
