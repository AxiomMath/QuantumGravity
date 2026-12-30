import QG.Scalar.Integration.LocalTests.RegisteredColourPair
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareCompare
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareInstalled
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareMove

/-! The ordered inverse comparison on the common opening cut. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Scattering Recognition Fields
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- Compare the two inverse colours in their physical order. The unmasked
true-colour output can be cut into the incident domain for the false colour. -/
theorem opening_square_inverse (c : Constants) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B) :
    ∀ᶠ d : ℝ in atTop, ∀ R ≥ d^(-1/8 : ℝ),
    ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
      {K : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
      {T₀ Tg : Bool → ℕ → Op completedHilbert} {U₀ Ug : Unitary completedHilbert completedHilbert},
    Ordered c s visible first stage K near T₀ C B U₀ →
    Ordered c s visible first stage K near Tg C B Ug →
    (∀ i, NewtonColourRows c s visible first stage (K i) near (T₀ i) d) →
    (∀ i, NewtonColourRows c s visible first stage (K i) near (Tg i) d) →
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    (∀ (i : Bool) (A : Set ℝ), MeasurableSet A → A ⊆ Icc (d/4) (4*d) →
      ∀ (D : Interval c s visible first stage (K i) near (T₀ i) C A)
        (F : Interval c s visible first stage (K i) near (Tg i) C A),
      OpeningSquareForm c D.generator d R ∧
        ∀ x ∈ collisionCore (base c), Sq.P (Iic R) x = x → ∀ y z,
          Graph D.generator.operator x y → Graph F.generator.operator x z → y = z) →
    let E : Spectrum completedHilbert := (base c).F.energy
    ∀ {v : completedHilbert.E}, E.P (newtonColourBand d (1/4)) v = v →
      finiteCount (base c) ⌈d^3⌉₊ v → Sq.P (Iic (R/4)) v = v →
      ‖U₀.symm v - Ug.symm v‖ ≤ 32 * (d^6)⁻¹ * ‖v‖ := by
  let t := -1 / c.hbar
  have ht : |-t| ≤ c.hbar⁻¹ := by
    simp only [t, abs_neg, abs_div, abs_one, abs_of_pos c.quantum, one_div, le_refl]
  filter_upwards [opening_square_installed c hC hB, opening_square_compare c hC,
    opening_square_move c hC, eventually_ge_atTop (1 : ℝ)] with d hInstall hCompare hMove hd
  intro R hR s visible first stage K near T₀ Tg U₀ Ug hU₀ hUg rows₀ rowsg Sq hPair E v hvE hvN hvSq
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  have hR₀ : 0 ≤ R := (Real.rpow_pos_of_pos hd₀ _).le.trans hR
  obtain ⟨A, hA, _, hAwide, hReference⟩ := hInstall
  obtain ⟨X₀, Y₀, rfl, hX₀, hY₀⟩ := hU₀
  obtain ⟨Xg, Yg, rfl, hXg, hYg⟩ := hUg
  let V₀ (i : Bool) := if i then Y₀ else X₀
  let Vg (i : Bool) := if i then Yg else Xg
  have hV₀ (i : Bool) : Installed c s visible first stage (K i) near (T₀ i) C B (V₀ i) := by
    cases i
    · exact hX₀
    · exact hY₀
  have hVg (i : Bool) : Installed c s visible first stage (K i) near (Tg i) C B (Vg i) := by
    cases i
    · exact hXg
    · exact hYg
  choose D hD using fun i => hReference (hV₀ i) (rows₀ i)
  choose F hF using fun i => hReference (hVg i) (rowsg i)
  let δ := (d^6)⁻¹
  have hδ : 0 ≤ δ := by positivity
  have hSmall : (d^8)⁻¹ ≤ δ :=
    inv_anti₀ (pow_pos hd₀ 6) (pow_le_pow_right₀ hd (by decide))
  have hReferenceError (i : Bool) (z : completedHilbert.E)
      (hzE : E.P (newtonColourBand d 1) z = z) (hzN : finiteCount (base c) ⌈d^4⌉₊ z) :
      ‖(V₀ i).symm z - (D i).flow (-t) z‖ ≤ 4 * δ * ‖z‖ := by
    exact (hD i z hzE hzN).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall (by norm_num)) (norm_nonneg _))
  have compare (i : Bool) {z : completedHilbert.E}
      (hzE : E.P (newtonColourBand d 1) z = z) (hzN : finiteCount (base c) ⌈d^4⌉₊ z)
      (hzSq : Sq.P (Iic (R/2)) z = z) :
      ‖(V₀ i).symm z - (Vg i).symm z‖ ≤ 9 * δ * ‖z‖ := by
    have hzCore : z ∈ collisionCore (base c) := by
      let b := d + 1 * (d/1000)
      have h := outer_projection_of_subset E (I := newtonColourBand d 1) (J := Iic b)
        measurableSet_Icc measurableSet_Iic Icc_subset_Iic_self z
      rw [hzE] at h
      exact ⟨⌈d^4⌉₊, b, h, hzN⟩
    have hzLarge : finiteCount (base c) ⌈d^8⌉₊ z :=
      finiteCount_mono (Nat.ceil_mono (pow_le_pow_right₀ hd (by decide))) hzN
    have hForms := hPair i A hA hAwide (D i) (F i)
    have hFlow := hCompare R hR (D i) (F i) hForms.1 hForms.2 ht hzCore hzLarge hzSq
    have hOther : ‖(F i).flow (-t) z - (Vg i).symm z‖ ≤ 4 * δ * ‖z‖ := by
      rw [norm_sub_rev]
      exact (hF i z hzE hzN).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall (by norm_num)) (norm_nonneg _))
    calc
      _ ≤ ‖(V₀ i).symm z - (D i).flow (-t) z‖ + ‖(D i).flow (-t) z - (Vg i).symm z‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ 4 * δ * ‖z‖ + (δ * ‖z‖ + 4 * δ * ‖z‖) :=
        add_le_add (hReferenceError i z hzE hzN)
          ((norm_sub_le_norm_sub_add_norm_sub _ ((F i).flow (-t) z) _).trans
            (add_le_add hFlow hOther))
      _ = _ := by ring
  have hvWide : E.P (newtonColourBand d 1) v = v := by
    have h := outer_projection_of_subset E (I := newtonColourBand d (1/4))
      (J := newtonColourBand d 1) measurableSet_Icc measurableSet_Icc
      (newton_colour_mono hd₀ (by norm_num)) v
    rwa [hvE] at h
  have hvLarge : finiteCount (base c) ⌈d^4⌉₊ v :=
    finiteCount_mono (Nat.ceil_mono (pow_le_pow_right₀ hd (by decide))) hvN
  have hvSqWide : Sq.P (Iic (R/2)) v = v := by
    have h := outer_projection_of_subset Sq (I := Iic (R/4)) (J := Iic (R/2))
      measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr (by linarith)) v
    rwa [hvSq] at h
  have hTrue := compare true hvWide hvLarge hvSqWide
  obtain ⟨w, hwNorm, hwE, hwN, hwSq, hwMove⟩ := hMove R hR (D true)
    ((rows₀ true).form hd₀ (D true) hA hAwide)
    (hPair true A hA hAwide (D true) (F true)).1 ht hvE hvN hvSq
  let u := (V₀ true).symm v
  have hwNear : ‖u - w‖ ≤ 5 * δ * ‖v‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((D true).flow (-t) v) _).trans ?_
    exact (add_le_add (hReferenceError true v hvWide hvLarge) hwMove).trans_eq (by ring)
  have hFalse : ‖(V₀ false).symm u - (Vg false).symm u‖ ≤ 19 * δ * ‖v‖ := by
    calc
      _ ≤ ‖(V₀ false).symm u - (V₀ false).symm w‖ +
        (‖(V₀ false).symm w - (Vg false).symm w‖ + ‖(Vg false).symm w - (Vg false).symm u‖) :=
          (norm_sub_le_norm_sub_add_norm_sub _ ((V₀ false).symm w) _).trans
            (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ ((Vg false).symm w) _))
      _ ≤ 5 * δ * ‖v‖ + (9 * δ * ‖v‖ + 5 * δ * ‖v‖) := by
        rw [← map_sub (V₀ false).symm, ← map_sub (Vg false).symm,
          (V₀ false).symm.norm_map, (Vg false).symm.norm_map, norm_sub_rev w u]
        exact add_le_add hwNear (add_le_add
          ((compare false hwE hwN hwSq).trans (mul_le_mul_of_nonneg_left hwNorm (by positivity)))
          hwNear)
      _ = _ := by ring
  change ‖(V₀ false).symm u - (Vg false).symm ((Vg true).symm v)‖ ≤ _
  calc
    _ ≤ ‖(V₀ false).symm u - (Vg false).symm u‖ +
      ‖(Vg false).symm u - (Vg false).symm ((Vg true).symm v)‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ 19 * δ * ‖v‖ + 9 * δ * ‖v‖ := by
      rw [← map_sub (Vg false).symm, (Vg false).symm.norm_map]
      exact add_le_add hFalse hTrue
    _ ≤ _ := by change 19 * δ * ‖v‖ + 9 * δ * ‖v‖ ≤ 32 * δ * ‖v‖
                nlinarith only [mul_nonneg hδ (norm_nonneg v)]

end QG.Scalar.Dynamics.Einstein
