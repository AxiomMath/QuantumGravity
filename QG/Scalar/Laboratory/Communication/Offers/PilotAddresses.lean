import QG.Scalar.Laboratory.Communication.Offers.PresetTable
import QG.Scalar.Laboratory.Communication.Offers.GateSpectator

/-! Pilot addresses and mean derivatives for the installed laboratory presets. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing

set_option autoImplicit false

/-- All pilot modes in the common main and trial address space. -/
def StageLayout.pilotModes (n : ℕ) : Finset (StageIndex n) :=
  Finset.univ.image (fun p : StageCenter n × Fin 3 × Fin 10 =>
    StageLayout.pilot p.1 p.2.1 p.2.2)

theorem StageLayout.mem_pilotModes {n : ℕ} {i : StageIndex n} :
    i ∈ pilotModes n ↔ ∃ p k j, pilot p k j = i := by
  constructor
  · intro hi
    obtain ⟨⟨p, k, j⟩, _, h⟩ := Finset.mem_image.mp hi
    exact ⟨p, k, j, h⟩
  · rintro ⟨p, k, j, h⟩
    exact Finset.mem_image.mpr ⟨(p, k, j), Finset.mem_univ _, h⟩

namespace PresetTable

open private QG.Scalar.Laboratory.pilotMeans from QG.Scalar.Measurements.Survey.Apparatus.PilotLighting
open private StageLighting.trialMeans_smooth from QG.Scalar.Laboratory.Communication.Offers.StageLighting

variable {c : Constants} {x : Realized c} {w w₀ : Field x} {n : ℕ} {S : ℝ}
  (E : Equipment w S n) (install : Program → State x.H)

/-- The installed mean vanishes off the common set of pilot modes at every date. -/
theorem means_eq_zero_off_pilots (s : Preset) {i : StageIndex n}
    (hi : i ∉ StageLayout.pilotModes n) :
    means E install s i = fun _ => 0 := by
  cases s with
  | inl s =>
    let L := StageLighting.measuredMainLayout E.hd install (E.opening install) E.triggers
      E.a E.B E.b E.hx s
    change QG.Scalar.Laboratory.pilotMeans L S i = fun _ => 0
    funext u
    unfold QG.Scalar.Laboratory.pilotMeans
    apply Finset.sum_eq_zero
    rintro ⟨v, j⟩ _
    have hOutside : L.address (v, j) ≠ i := fun h =>
      hi (StageLayout.mem_pilotModes.mpr
        ⟨StageLayout.mainCenter s v, QG.Scalar.Laboratory.tripleMainPilotPreset v, j, h⟩)
    rw [ite_eq_right hOutside]
  | inr z =>
    change StageLighting.trialMeans E.hn z S i = fun _ => 0
    funext u
    unfold StageLighting.trialMeans
    apply Finset.sum_eq_zero
    rintro ⟨r, j⟩ _
    rw [ite_eq_right]
    intro h
    exact hi (StageLayout.mem_pilotModes.mpr (match r with
      | none => ⟨StageLayout.trialTerminalCenter E.hn z, 1, j, h.1⟩
      | some direct => ⟨StageLayout.trialEntranceCenter E.hn z direct, 0, j, h.1⟩))

theorem deriv_means_eq_zero_off_pilots (s : Preset) {i : StageIndex n}
    (hi : i ∉ StageLayout.pilotModes n) (u : ℝ) :
    deriv (means E install s i) u = 0 := by
  rw [means_eq_zero_off_pilots E install s hi, deriv_const]

theorem means_smooth (s : Preset) (i : StageIndex n) (k : ℕ) :
    ContDiff ℝ k (means E install s i) := by
  cases s with
  | inl s =>
    obtain ⟨_, _, _, _, hLighting⟩ := E.geometry install s
    obtain ⟨_, _, _, _, hSmooth, _⟩ := hLighting
    exact hSmooth i k
  | inr z => exact StageLighting.trialMeans_smooth E.hn E.hS z i k

/-- One bound for the total pilot mean rate, uniform in the preset and
the equipment scale, chosen from the unit tables. -/
theorem exists_uniform_pilot_rate (E₀ : Equipment w₀ 1 n) (install₀ : Program → State x.H) :
    ∃ R > (0 : ℝ), ∀ {w : Field x} {S : ℝ} (E : Equipment w S n) (install : Program → State x.H)
      (s : Preset) (u : ℝ), u ∈ Icc (-1 : ℝ) 4 →
        ∑ i ∈ StageLayout.pilotModes n, |deriv (means E install s i) u| ≤ R := by
  let _ : Fintype Preset := @Fintype.ofFinite _ Fields.preset_finite
  let rate (s : Preset) (u : ℝ) :=
    ∑ i ∈ StageLayout.pilotModes n, |deriv (means E₀ install₀ s i) u|
  have hNonneg (s : Preset) (u : ℝ) : 0 ≤ rate s u :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hBound (s : Preset) : ∃ b ≥ (0 : ℝ), ∀ u ∈ Icc (-1 : ℝ) 4, rate s u ≤ b := by
    have hCont : Continuous (rate s) := continuous_finsetSum _ fun i _ =>
      (means_smooth E₀ install₀ s i 1).continuous_deriv_one.abs
    obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-1 : ℝ) 4) hCont.continuousOn
    have hu : ∀ u ∈ Icc (-1 : ℝ) 4, rate s u ≤ b := fun u hu =>
      (le_abs_self (rate s u)).trans (by simpa only [Real.norm_eq_abs] using hb u hu)
    exact ⟨b, (hNonneg s (-1)).trans (hu (-1) (by constructor <;> norm_num)), hu⟩
  choose bound hNonnegative hUpper using hBound
  have hSum : 0 ≤ ∑ s, bound s := Finset.sum_nonneg fun s _ => hNonnegative s
  refine ⟨1 + ∑ s, bound s, by linarith, ?_⟩
  intro w S E install s u hu
  rw [means_scale E install E₀ install₀]
  calc
    rate s u ≤ bound s := hUpper s u hu
    _ ≤ ∑ t, bound t := Finset.single_le_sum (fun t _ => hNonnegative t) (Finset.mem_univ s)
    _ ≤ _ := by linarith

end PresetTable

variable {n : ℕ}

private theorem rail_not_pilot (r : StageRail n) (s b : Bool) :
    StageLayout.rail r s b ∉ StageLayout.pilotModes n := by
  intro h
  obtain ⟨p, k, j, he⟩ := StageLayout.mem_pilotModes.mp h
  have he' := (stageIndex n).injective he
  cases he'

private theorem writer_not_pilot (sender k b : Bool) (j : Fin 4) :
    StageLayout.writers (n := n) sender k b j ∉ StageLayout.pilotModes n := by
  intro h
  obtain ⟨p, k', j', he⟩ := StageLayout.mem_pilotModes.mp h
  have he' := Sum.inr.inj ((stageIndex n).injective he)
  cases he'

private def avoidsPilots (g : Step (StageIndex n)) : Prop :=
  ∀ i ∈ StageLayout.pilotModes n, i ∉ gateSlots g

private theorem transfer_avoids_pilots (r q : StageRail n) :
    avoidsPilots (.transfer (StageLayout.rail r) (StageLayout.rail q)) := by
  intro i hi h
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp h
  rcases (Set.mem_union _ _ _).mp hb with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact rail_not_pilot r b j hi
  · exact rail_not_pilot q b j hi

private theorem detect_avoids_pilots (r : StageRail n) (sender : Bool) (basis : Bool → Fin 3) :
    avoidsPilots (.detect basis (StageLayout.rail r) (StageLayout.writers sender)) := by
  intro i hi h
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp h
  rcases (Set.mem_union _ _ _).mp hb with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact rail_not_pilot r b j hi
  · exact writer_not_pilot sender false b j hi

private theorem copy_avoids_pilots (sender : Bool) :
    avoidsPilots (.copy (StageLayout.writers (n := n) sender)) := by
  intro i hi h
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp h
  rcases (Set.mem_union _ _ _).mp hb with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact writer_not_pilot sender false b j hi
  · exact writer_not_pilot sender true b j hi

private theorem program_avoids_pilots (s : Program) {g : Step (StageIndex n)}
    (hg : g ∈ program (StageLayout.wiring n) s n) : avoidsPilots g := by
  unfold program at hg
  simp only [List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · cases hs : s.trial <;> simp only [hs] at hg
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
      exact transfer_avoids_pilots _ _
    · simp at hg
    · simp at hg
    · obtain rfl := List.mem_singleton.mp hg
      have hOrigin : (StageLayout.wiring n).origin s = StageLayout.side (n := n) (s.trial == .sender) := by
        simp only [StageLayout.wiring, StageLayout.origin, hs]
        rfl
      rw [hOrigin]
      exact transfer_avoids_pilots _ _
  · split_ifs at hg
    · obtain rfl := List.mem_singleton.mp hg
      exact transfer_avoids_pilots _ _
    · simp at hg
  · by_cases hw : s.writer = true <;> by_cases hc : s.coherent = true <;> simp [hw, hc] at hg
    · rcases hg with rfl | rfl
      · exact transfer_avoids_pilots _ _
      · exact transfer_avoids_pilots _ _
    · rcases hg with rfl | rfl
      · exact detect_avoids_pilots _ _ _
      · exact copy_avoids_pilots _

private theorem main_avoids_pilots (s : Program) {g : Step (StageIndex n)}
    (hg : g ∈ actions (StageLayout.wiring n) s n) : avoidsPilots g := by
  unfold actions includeBlank at hg
  split_ifs at hg
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact transfer_avoids_pilots _ _
    · exact program_avoids_pilots s hg
  · exact program_avoids_pilots s hg

private theorem trial_avoids_pilots (z : Check) (S : ℝ) {g : Step (StageIndex n)}
    (hg : g ∈ (z.steps (StageLayout.wiring n) (StageLayout.side (z.site.trial == .sender)) S n).map Prod.fst) :
    avoidsPilots g := by
  let s := z.site
  have hSecond (h : g ∈ (if z.second then [if s.coherent then
      Step.transfer ((StageLayout.wiring n).port s .first) ((StageLayout.wiring n).port s .second)
      else Step.copy ((StageLayout.wiring n).memories s)] else [])) : avoidsPilots g := by
    by_cases hs : z.second = true
    · rw [ite_eq_left hs] at h
      obtain rfl := List.mem_singleton.mp h
      split
      · exact transfer_avoids_pilots _ _
      · exact copy_avoids_pilots _
    · simp [hs] at h
  cases hz : z.port with
  | standby =>
    simp only [Check.steps, hz, List.map_ofFn] at hg
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
    exact transfer_avoids_pilots _ _
  | paired =>
    simp only [Check.steps, hz, List.map_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((rfl | rfl) | hg) | hg
    · exact transfer_avoids_pilots _ _
    · exact transfer_avoids_pilots _ _
    · by_cases hw : z.site.writer = true
      · have he : g = (if s.coherent then Step.transfer ((StageLayout.wiring n).port s .entry)
            ((StageLayout.wiring n).port s .first) else
            Step.detect s.basis ((StageLayout.wiring n).port s .entry) ((StageLayout.wiring n).memories s)) := by
          simpa [hw] using hg
        rw [he]
        split
        · exact transfer_avoids_pilots _ _
        · exact detect_avoids_pilots _ _ _
      · simp [hw] at hg
    · apply hSecond
      by_cases hs : z.second = true <;> simp_all [s]
  | record last | memory last =>
    apply hSecond
    cases last <;> by_cases hs : z.second = true <;> simp_all [Check.steps, s]

/-- Every gate in the actual main or trial schedule leaves the pilot modes untouched. -/
theorem PresetTable.gates_avoid_pilots {c : Constants} {x : Realized c} {w : Field x} {S : ℝ}
    (E : Equipment w S n) (install : Program → State x.H) (s : Preset)
    (j : Fin (gates E install s).length) :
    ∀ i ∈ StageLayout.pilotModes n, i ∉ gateSlots ((gates E install s).get j) := by
  have hj := List.get_mem _ j
  cases s with
  | inl s =>
    exact main_avoids_pilots s (by simpa only [gates, Sum.elim_inl, wiring_eq] using hj)
  | inr z =>
    exact trial_avoids_pilots z S (by simpa only [gates, Sum.elim_inr, trialSteps, wiring_eq] using hj)

end QG.Scalar.Measurements.Laboratory
