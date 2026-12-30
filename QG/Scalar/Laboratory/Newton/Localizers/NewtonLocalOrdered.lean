import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourOrdered
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalEnergyPair
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalNumberPair
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalOrbit
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalSlab

/-! The local rotation followed by the two installed colour products at the same opening.
`sp:II:dy:hits`, comparison of the two paths. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering Canonical.RadialDelay QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem local_pair_rate (c : Constants) :
    ∀ᶠ L : ℝ in atTop, 2 * (L⁻¹ + c.hbar⁻¹ * (3 * L^(-31/32:ℝ))) ≤ L^(-15/16:ℝ) := by
  have h := tendsto_rpow_atTop (by norm_num : 0 < (1/32:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ), h.eventually_ge_atTop (2 + 6*c.hbar⁻¹)]
    with L hL hPrice
  have hL₀ := zero_lt_one.trans_le hL
  have hI : L⁻¹ ≤ L^(-31/32:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  calc
    _ ≤ 2 * (L^(-31/32:ℝ) + c.hbar⁻¹ * (3 * L^(-31/32:ℝ))) := by gcongr
    _ = (2 + 6*c.hbar⁻¹) * L^(-31/32:ℝ) := by ring
    _ ≤ L^(1/32:ℝ) * L^(-31/32:ℝ) := mul_le_mul_of_nonneg_right hPrice (by positivity)
    _ = _ := by rw [← Real.rpow_add hL₀]; norm_num

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B b : ℝ}
    {U₀ : Unitary completedHilbert completedHilbert}
    {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}
    (rotation : NewtonLocalRotation Z D)
    (installed : FromRows c s visible first stage K H near T C B U₀)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (hidden : ∀ i, Hidden c visible (K i) C)
    (raw : ∀ i, Raw c visible first stage (K i) (H i) C)
    (form : ∀ i, ∀ᶠ d : ℝ in atTop, NewtonColourRawForm c s visible first stage (K i) (H i) near d)
    (hb : 0 < b)

include rotation installed pos hC hB hidden raw form hb

/-- Test both rows on the *local* partial orbits. In particular the second
entrance is the output of the first physical rotation. -/
theorem newton_local_ordered :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → Amplitude (toEnergy c f) →
      b ≤ normAmp (toEnergy c f)^2 → normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      ∀ {v : completedHilbert.E}, ‖v‖ ≤ 1 →
      (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
      let d := L * normAmp (toEnergy c f)^2
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      (∀ i, NewtonLocalTests c s visible first stage (K i) (H i) near (D i) d L
        (if i then (D false).flow (-1/c.hbar) u else u)) →
      let R : Unitary completedHilbert completedHilbert := Z.inner.map
      ‖R u - U₀ u‖ ≤ L^(-15/16:ℝ) := by
  obtain ⟨X,Y,hU,hX,hY⟩ := installed.ordered
  let V (i : Bool) := if i then Y else X
  have hV (i : Bool) : Installed c s visible first stage (K i) near (T i) (2*C) B (V i) := by
    cases i
    · exact hX
    · exact hY
  have rows (i : Bool) : ∀ᶠ d : ℝ in atTop,
      NewtonColourRows c s visible first stage (K i) near (T i) d := by
    filter_upwards [form i] with d h
    intro σ hσ R n v hv hE
    rw [newton_colour_read installed pos i hv]
    exact h σ hσ n v hv hE
  have slabs := eventually_all.mpr fun i => newton_local_slab (hV i) (by positivity) hB (rows i) hb
  have orbits := eventually_all.mpr fun i =>
    newton_local_orbit installed pos hC (hidden i) (raw i) (D i) hb
  filter_upwards [slabs, orbits, newton_local_energy_pair D hb, newton_local_number_pair D hb,
    newton_colour_energy_width (c := c) completedSectors hb (by norm_num : (0:ℝ) < 1/4),
    local_pair_rate c, eventually_gt_atTop (0:ℝ)] with L slab orbit energy number width rate hL
  intro f hf hw he hLower h₁₇ v hv hvG d u tests
  have hd : b * L ≤ d := (mul_comm b L).trans_le (mul_le_mul_of_nonneg_left hLower hL.le)
  have hu : ‖u‖ ≤ 1 := by simpa only [u,LinearIsometryEquiv.norm_map] using hv
  have free := NewtonWeight.joint.free (c := c) (S := completedSectors)
    (by norm_num : (0:ℝ) ≤ 16) hvG
  have en := energy hd u hu (width hf hw he hLower h₁₇ free)
  have num := number hd hf hw h₁₇ hvG
  let t := -1/c.hbar
  let x (i : Bool) := if i then (D false).flow t u else u
  let δ := L⁻¹ + c.hbar⁻¹ * (3 * L^(-31/32:ℝ))
  have step (i : Bool) : ‖(D i).flow t (x i) - V i (x i)‖ ≤ δ := by
    have hx : ‖x i‖ ≤ 1 := by
      cases i <;> simpa [x] using hu
    obtain ⟨A,F,hA,inside,hForm,cmp⟩ := slab i hd
    have cmp₁ := cmp (x i) hx (en i).1 (num i).1
    have cmp₂ := orbit i hd hA inside F hForm (x i) hx
      (fun ht => ⟨(en i).2 ht,(num i).2 ht⟩) (tests i)
    rw [norm_sub_rev]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F.flow t (x i)) _).trans
      (add_le_add cmp₁ ((norm_sub_rev _ _).trans_le cmp₂))
  intro R
  have hR : R = ((D false).flow t).trans ((D true).flow t) := rotation.1
  rw [hR,hU]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Y (x true)) _).trans ?_
  rw [two_mul] at rate
  refine (add_le_add (step true) ?_).trans rate
  change ‖Y (x true) - Y (X u)‖ ≤ _
  rw [← map_sub,Y.norm_map]
  exact step false

end QG.Scalar.Laboratory
