import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalActive
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalExclusion
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalInactive
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalRaw
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalReplacement
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalVisible
import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenSeries
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayTests

/-! The two spatial estimates for the actual global Newton subtraction.
A common nearby distance works for all compact nonzero targets. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open Canonical.RadialDelay (Bump Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open QG.Scalar.Laboratory (newtonColourInput newtonColourBand newtonColourVisible newtonHitPlacement newtonHitQ
  newton_hit_scale newton_ray_weight NewtonWeight)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

private theorem global_operator_test {L d : ℝ} (hL : 0 < L)
    {X near : Op completedHilbert} (hd : ‖(1-near)*X‖ ≤ d) (h : d ≤ (L^8)⁻¹)
    {u : completedHilbert.E} (hu : ‖u‖ ≤ L^(1/4:ℝ)) :
    ‖near (X u) - X u‖ ≤ (L^8)⁻¹ * L^(1/4:ℝ) := by
  rw [norm_sub_rev]
  exact (((1-near)*X).le_of_opNorm_le (hd.trans h) u).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))

private theorem global_difference_test {L : ℝ} (near : Op completedHilbert)
    (x y : completedHilbert.E) (hx : ‖near x - x‖ ≤ L⁻¹/4)
    (hy : ‖near y - y‖ ≤ L⁻¹/4) :
    ‖near (x-y) - (x-y)‖ ≤ L⁻¹/2 := by
  have h : near (x-y) - (x-y) = near x - x - (near y - y) := by rw [map_sub]; abel
  rw [h]
  exact (norm_sub_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))

/-- The nearby test costs at most L⁻⁷ on the incident placement and
1/(2L) on the difference of the actual masked and visible outputs.
The detector band, both placements and both meeting dyads are physical. -/
theorem newton_global_position {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
      ∀ {W : Windows} {ε Ec δ a : ℝ} {Z : Choice c cube 25 ε j₀ W}
        (Y : NewtonRows Z visible Ec δ a), 0 < δ → 0 < a →
      ∀ (g : Bump) (s : Schedule), ∃ space₀ : ℕ → ℝ, ∀ space ≥ space₀,
      ∀ {P : Set Amp}, (∀ p ∈ P, Amplitude p ∧ 0 < normAmp p) →
      IsCompact (ampLp '' P) → ∀ {b A : ℝ}, 0 < b → 0 < A →
      ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
        Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
        (b ≤ normAmp (toEnergy c f)^2 ∧ normAmp (toEnergy c f)^2 ≤ A) →
        Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight 65) f) ≤ L^(1/4:ℝ) →
        ∀ {d : ℝ}, b*L ≤ d → d ≤ A*L → |L*normAmp (toEnergy c f)^2-d| ≤ d/1000 →
        ∀ (z : Bool) (j j' : ℕ), d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
          d/8 ≤ c.mass*r j' ∧ c.mass*r j' ≤ 8*d →
        ∀ q ≥ (46:ℝ), ∀ v y : completedHilbert.E,
          (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
          Graph ((completedSectors.jointEnergy c.hbar 1).power q) v y →
          ‖y‖ ≤ L^(1/4:ℝ) →
          let w := newtonColourInput c L f v
          let E : Spectrum completedHilbert := (base c).F.energy
          let M := E.bounded (fun e => narrow c s j e * narrow c s j e)
          let F := Y.A true z ⌈L^4⌉₊ j'
          let T := newtonColourVisible c visible (fun k => W.stage (r k)) (Y.K z) d ⌈L^4⌉₊
          let near := nearTest c g space j
          ∀ x, x = w ∨ x = M w →
            ‖near x-x‖ ≤ (L^7)⁻¹ ∧ ‖near ((F-T) x) - (F-T) x‖ ≤ L⁻¹/2 := by
  obtain ⟨G,hG,incident⟩ := newton_global_incident c
  filter_upwards [newton_hidden_series c] with visible acts
  filter_upwards [newton_global_raw c cube,newton_global_active c cube]
    with j₀ raw active W ε Ec δ a Z Y hδ ha g s
  let stage (k : ℕ) := W.stage (r k)
  obtain ⟨D,vis⟩ := newton_global_visible g s stage Y.hidden
    (fun i => acts Y.windows i (Y.common i)) hG
  obtain ⟨D',smooth⟩ := active Z.scheduled Z.start Y.windows g s hδ ha hG
  refine ⟨D ⊔ D',?_⟩
  intro space hSpace P hP hCompact b A hb hA
  obtain ⟨jmin,detected⟩ := eventually_atTop.mp (vis space (le_sup_left.trans hSpace))
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let b₀ := b/(2*c.mass)
  have hb₀ : 0 < b₀ := by unfold b₀; positivity
  have hBase : 2*c.mass*b₀ = b := by unfold b₀; field_simp
  obtain ⟨ρ₁,h₁,intervals⟩ :=
    newton_global_intervals (c := c) completedSectors W Ec hb₀ hP hCompact
  obtain ⟨ρ₂,h₂,inactive⟩ := newton_global_inactive Y s hδ ha hb hA hP hCompact
  obtain ⟨h₀,h₀'⟩ := profile_edges c
  have exclude := newton_global_exclusion Z.scheduled Y.windows (profile_spec c).1
    h₀ h₀' Y.profiles hA hb₀
  refine newton_energy_cover c (fun p hp => (hP p hp).1) hCompact _ ?_
  intro p hp
  obtain ⟨η,hη,m,hm,hit⟩ := incident s p (hP p hp).1 (hP p hp).2 b A hb hA
  refine ⟨min η (min ρ₁ ρ₂),lt_min hη (lt_min h₁ h₂),?_⟩
  filter_upwards [hit,intervals,inactive,exclude,raw Y hb,
    smooth space (le_sup_right.trans hSpace) m hm hb hA, newton_hit_scale c hb hA (max jmin m),
    newton_global_visible_transfer stage Y.hidden, eventually_ge_atTop (2:ℝ)]
    with L select support drop remove pay test scale transfer hL
  intro f hfE hClose hEnergy hf hfW h65 d hd hD hDrift z j j' hMeet hMeet' q hq v y hv hy hY
    w E M F T near x hx
  have hOne := one_le_two.trans hL
  have hL₀ := zero_lt_one.trans_le hOne
  have hQuarter : L^(1/4:ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hOne (by norm_num : (1/4:ℝ) ≤ 1)
  have hNear := (nearTest_position c g space 0).contract j (Nat.zero_le j)
  obtain ⟨hη',hρ⟩ := le_min_iff.mp hClose
  have h17 := newton_ray_weight hf hfW h65 (by decide : 17 ≤ 65)
  obtain ⟨jLate,_,_,_,hCount,hInv⟩ := scale hd hD j hMeet
  obtain ⟨R,hR,hPlace⟩ := select f hf hfW hfE hη' hEnergy.1 h17 d hd hD hDrift j hMeet
  let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hGraph := powerMono hJ (by linarith : (16:ℝ) ≤ q) hy
  obtain ⟨y₀,hy₀,hY₀⟩ := hGraph
  obtain ⟨v₀,hv₀,hV₀⟩ := powerMono hJ (by linarith : (0:ℝ) ≤ q) hy
  rw [← (powerZero _ v v₀).mp hv₀] at hV₀
  have hu : ‖u‖ ≤ L^(1/4:ℝ) := by
    simp only [u,LinearIsometryEquiv.norm_map]
    exact hV₀.trans hY
  obtain ⟨hxN,hxE,hxV,a',hMx,hxR,huR⟩ :=
    hPlace v hv ⟨y₀,hy₀,hY₀.trans hY⟩ (hV₀.trans hY) x hx
  obtain ⟨I,hI,hOut,hSupp⟩ := support p hp hfE (le_min_iff.mp hρ).1 hf hfW h17
  obtain ⟨y₁,hy₁,hY₁⟩ := NewtonWeight.joint.free (c := c) (S := completedSectors)
    (by norm_num : (0:ℝ) ≤ 16) ⟨y₀,hy₀,hY₀⟩
  obtain ⟨v₁,hErr,hSp⟩ := hSupp hy₁
  obtain ⟨hYN,hVN,hXY,hYV⟩ := newton_global_replacement c s hL j m a' d
    ((hG m j).2 R hR) x u v₁ huR
    (hErr.trans (mul_le_mul_of_nonneg_left (hY₁.trans hY) (by positivity))) hxR
  obtain ⟨hX,hT⟩ := detected j ((le_max_left _ _).trans jLate) m ((le_max_right _ _).trans jLate)
    _ hCount z R hR d hMeet a'
  obtain ⟨left,right⟩ := transfer d j z (nearTest c g space) hNear x _ hxN hVN hxR
    (global_operator_test hL₀ hX hInv hu) (global_operator_test hL₀ hT hInv hu)
  refine ⟨left,global_difference_test near (F x) (T x) ?_ right⟩
  refine pay d hd z j' near hNear x _ _ hxN hYN hVN hxE
    (hxV.trans (hV₀.trans (hY.trans hQuarter))) hXY hYV ?_ ?_
    (fun i hi => test hd hD j j' hMeet hMeet' R hR a' u (hu.trans hQuarter) z i hi)
  · intro i keep upper lower
    rw [hMx]
    exact (drop p hp hfE (le_min_iff.mp hρ).2 hEnergy hf hfW h65 hd hD z j' hMeet'
      i keep upper lower q hq v y hv hy hY j a').trans
      (mul_le_mul_of_nonneg_left hQuarter (by positivity))
  · intro i hi
    exact remove z i hi d (by rw [hBase]; exact hd) hD I hI hOut v₁ hSp s j j' _ a'

end QG.Scalar.Fields
