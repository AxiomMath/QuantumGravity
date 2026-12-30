import QG.Scalar.BlackHoles.Binding.Occupation.SavedReserveSelection
import QG.Spectral.Continuous

/-! Compact parameter sets for the actual three saved-slot dates.
The switch at activation may be discontinuous in the radius. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Binding.SavedLaunchCompact

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

private theorem active_radius_bounds {R : ℝ} {j : ℕ} (h : active R j) :
    R ∈ Icc (r j / 4) (4 * r j) :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem active_nearby {R : ℝ} {j k : ℕ} (hj : active R j) (hk : active R k) :
    k ≤ j + 4 := by
  have hr : r k ≤ r (j + 4) := by
    change r k ≤ (2 : ℝ)^(j + 4)
    rw [pow_add]
    change r k ≤ r j * (2 : ℝ)^4
    linarith [hk.2, (active_radius_bounds hj).2]
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hr

/-- On a fixed dyad all three canonical dates lie in a single compact interval.
The activation supremum only uses clock indices up to `j + 4`. -/
theorem exists_date_interval (B : QG.Canonical.BH.System w f J F) (j : ℕ) :
    ∃ T : ℝ, ∀ R, active R j → ∀ t ∈
      ({QG.Canonical.BH.startTime B R, Body.mark false * R ^ 3,
        Body.mark true * R ^ 3} : Set ℝ), t ∈ Icc 0 T := by
  let D := B.clock.s.h '' Iic (j + 4)
  have hD : D.Finite := (finite_Iic _).image _
  have hh (k : ℕ) : 0 ≤ B.clock.s.h k := ((B.clock.s.slow _ (by simp)).2.2 k).le
  have hk : B.clock.s.h j ∈ D := mem_image_of_mem _ (by simp)
  have hsup : 0 ≤ sSup D := (hh j).trans (le_csSup hD.bddAbove hk)
  let T := max (100 * (4 * r j) * sSup D) (120 * (4 * r j)^3)
  refine ⟨T, fun R hR t ht => ?_⟩
  have hRpos : 0 ≤ R := (by unfold r; positivity : 0 ≤ r j / 4).trans (active_radius_bounds hR).1
  have hRle := (active_radius_bounds hR).2
  have hsub : B.clock.s.h '' {k | active R k} ⊆ D := by
    rintro _ ⟨k, hk, rfl⟩
    exact mem_image_of_mem _ (active_nearby hR hk)
  have hA₀ : 0 ≤ sSup (B.clock.s.h '' {k | active R k}) := by
    apply Real.sSup_nonneg
    rintro _ ⟨k, _, rfl⟩
    exact hh k
  have hA : sSup (B.clock.s.h '' {k | active R k}) ≤ sSup D := by
    apply csSup_le ⟨B.clock.s.h j, mem_image_of_mem _ hR⟩
    exact fun _ hx => le_csSup hD.bddAbove (hsub hx)
  have hmark (l : Bool) : Body.mark l * R^3 ∈ Icc 0 T := by
    have hm₀ : 0 ≤ Body.mark l := by cases l <;> norm_num [Body.mark]
    have hm : Body.mark l ≤ 120 := by cases l <;> norm_num [Body.mark]
    exact ⟨by positivity, (mul_le_mul hm (pow_le_pow_left₀ hRpos hRle 3)
      (pow_nonneg hRpos _) (by norm_num)).trans (le_max_right _ _)⟩
  simp only [mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl
  · change 0 ≤ 100 * R * sSup (B.clock.s.h '' {k | active R k}) ∧ _
    exact ⟨by positivity, (mul_le_mul (by linarith) hA hA₀
      (by unfold r; positivity)).trans (le_max_left _ _)⟩
  · exact hmark false
  · exact hmark true

/-- Only finitely many carrier values can occur while a fixed dyad is
active. The minimum is the native one from the same occupied system. -/
theorem finite_carrier_values (A : QG.Canonical.BH.Occupation B) (j : ℕ) :
    ∃ V : Finset ℝ, ∀ R, A.first ≤ R → active R j →
      QG.Canonical.BH.carrier B R ∈ V := by
  classical
  let E := sSup (QG.Canonical.BH.AxialInput.slabEnergies B.pair)
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * |E| * (4 * r j))
  refine ⟨(Finset.range n).image (fun k => Real.sqrt (B.clock.s.band k)), ?_⟩
  intro R h hj
  have hR : 0 < R := zero_lt_one.trans (A.floor.trans_le h)
  obtain ⟨k, hk, hband⟩ := (A.nativeBands.minimum R h).1
  have hbound : r k ≤ 3 * |E| * (4 * r j) := by
    have hE : r k / R ≤ 3 * E := hk.2
    calc
      r k ≤ 3 * E * R := (div_le_iff₀ hR).mp hE
      _ ≤ 3 * |E| * R := mul_le_mul_of_nonneg_right (by linarith [le_abs_self E]) hR.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (active_radius_bounds hj).2 (by positivity)
  have hnat : (k : ℝ) ≤ r k := by
    unfold r
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hklt : (k : ℝ) < n := lt_of_le_of_lt hnat (hbound.trans_lt hn)
  have hkn : k < n := by exact_mod_cast hklt
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkn,
    congrArg Real.sqrt hband⟩

/-- At a fixed dyad the actual launch columns lie in a finite union of
compact images if the launch uses one continuous positive-radius family
per pulse, letter and native carrier. This accommodates changes in the
carrier itself across the radius band. -/
theorem exists_compact_launch_of_profiles (A : QG.Canonical.BH.Occupation B)
    (launch : Bool → Fin 3 → ℝ → Ioi (0 : ℝ) → x.H.E)
    (hLaunch : ∀ i k κ, Continuous (launch i k κ))
    (hColumns : ∀ R (h : A.first ≤ R) i (k : Fin 3),
      (A.cols i R h).enter (ket k) =
        launch i k (QG.Canonical.BH.carrier B R) ⟨R, zero_lt_one.trans (A.floor.trans_le h)⟩)
    (j : ℕ) : ∃ K : Set x.H.E, IsCompact K ∧ ∀ R (h : A.first ≤ R) i,
      active R j → ∀ k : Fin 3, (A.cols i R h).enter (ket k) ∈ K := by
  obtain ⟨V, hV⟩ := finite_carrier_values A j
  let a := max A.first (r j / 4)
  let b := 4 * r j
  let I := Icc a b
  have ha : 0 < a := zero_lt_one.trans (A.floor.trans_le (le_max_left _ _))
  let embed (R : I) : Ioi (0 : ℝ) := ⟨R, ha.trans_le R.property.1⟩
  have he : Continuous embed := continuous_subtype_val.subtype_mk _
  let K := ⋃ (i : Bool) (k : Fin 3) (κ : V), range (launch i k κ ∘ embed)
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨K, isCompact_iUnion fun i => isCompact_iUnion fun k => isCompact_iUnion fun κ =>
    isCompact_range ((hLaunch i k κ).comp he), ?_⟩
  intro R h i hj k
  let κ : V := ⟨QG.Canonical.BH.carrier B R, hV R h hj⟩
  let R' : I := ⟨R, max_le h (active_radius_bounds hj).1, (active_radius_bounds hj).2⟩
  refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨κ, ?_⟩⟩⟩
  exact ⟨R', (hColumns R h i k).symm⟩

/-- The physical wait is jointly norm-continuous on time and state. -/
theorem continuous_elapsed (x : Realized c) :
    Continuous (fun p : ℝ × x.H.E => elapsed x p.1 p.2) := by
  have horbit (v : x.H.E) : Continuous (fun t : ℝ => elapsed x t v) := by
    change Continuous (fun t : ℝ => x.D.S.act (.wait (c.length * t)) v)
    simp only [x.D.wait]
    refine QG.Spectral.continuousBoundedOrbit x.D.energy v (c := 1) ?_ zero_le_one
      (fun t e => (QG.Recognition.forwardNorm c.hbar (c.length * t) e).le)
    unfold Function.uncurry forward
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ := (continuous_snd.tendsto p).dist (tendsto_const_nhds (x := p.2))
  have h₂ := ((horbit p.2).tendsto p.1).comp (continuous_fst.tendsto p)
  have hd := h₂.dist (tendsto_const_nhds (x := elapsed x p.1 p.2))
  apply squeeze_zero (fun _ => dist_nonneg) _
    (by simpa only [dist_self, add_zero] using h₁.add hd)
  intro q
  refine (dist_triangle _ (elapsed x q.1 p.2) _).trans (le_of_eq ?_)
  rw [(elapsed x q.1).isometry.dist_eq]
  rfl

/-- Compact initial columns on each active radius band suffice for the
actual time-evolved sections. Neither the launch nor the activation is
required to be globally continuous in the radius. -/
def compactSections_of_launch (A : QG.Canonical.BH.Occupation B)
    (read : ∀ j, x.H.E →L[ℂ] Lp x.H.E 2 (SavedReserveSelection.sectionMeasure B.clock.s j))
    (hRead : ∀ j, B.clock.s.floor ≤ j → ∀ v, ∃ y : ℝ → x.H.E,
      Canonical.BH.LineFibre B.clock j (Canonical.BH.blockVector B.clock j v) y ∧
      read j v =ᵐ[SavedReserveSelection.sectionMeasure B.clock.s j]
        SavedReserveSelection.switchedSection B.clock B.Y.Z j y)
    (K : ℕ → Set x.H.E) (hK : ∀ j, IsCompact (K j))
    (hColumns : ∀ R (h : A.first ≤ R) i j, active R j → ∀ k : Fin 3,
      (A.cols i R h).enter (ket k) ∈ K j) : SavedReserveSelection.CompactSections A := by
  choose T hT using exists_date_interval B
  let L (j : ℕ) := (fun p : ℝ × x.H.E => elapsed x p.1 p.2) '' (Icc 0 (T j) ×ˢ K j)
  refine SavedReserveSelection.CompactSections.of_read A read hRead L
    (fun j => (isCompact_Icc.prod (hK j)).image (continuous_elapsed x)) ?_
  intro R h i t ht j _ hj k
  exact ⟨(t, (A.cols i R h).enter (ket k)), ⟨hT j R hj t ht, hColumns R h i j hj k⟩, rfl⟩

end QG.Scalar.Binding.SavedLaunchCompact
