import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingDivision
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingCutTail
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingDivisionJet
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingDivisionRate

/-! A scalar aperture for each localized odd slot, with an arbitrary physical jet accuracy. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff SchwartzMap Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The scalar is cut at the stationary endpoint. The odd tensor being approximated
is centred at the moving point, and all estimates hold on the entire space. -/
theorem pilotGrazingDivisionCut {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    {R α δ κ₀ : ℝ} (hR : 1 ≤ R) (hα : 0 < α) (hδ : 0 < δ) (hκ₀ : 0 < κ₀)
    (q r : ℕ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ᶠ N : ℕ in atTop,
    let w := (N:ℝ)⁻¹
    let D := δ/(N:ℝ)
    let l := Real.sqrt (κ₀*(N:ℝ)^(9/4:ℝ))
    D ≤ 1 → ∀ y p z : Space3,
    ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → α*w ≤ ‖grazingCross y p‖^2 → ‖y-z‖ ≤ D/16 →
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (H i j)) →
    ∃ f ∈ V, ∀ i j : Axis,
      let h := fun x => (N:ℂ)^q * (pilotGrazingInnerCut (D⁻¹ • (x-z)) : ℂ) *
        pilotGrazingModulate l y p f x
      let e := fun x => (N:ℂ)^q * pilotGrazingModulate l y p (H i j) x -
        grazingPolynomialTensor i j h x
      ContDiff ℝ ∞ e ∧ ∀ n : ℕ, n ≤ 1 → ∀ x,
        (1+‖x‖)^4 * ‖iteratedFDeriv ℝ n e x‖ ≤ ((N:ℝ)⁻¹)^r := by
  let k := 8*(q+r+12)
  obtain ⟨V,hV,divide⟩ := pilotGrazingDivision hU hR hα k
  obtain ⟨A,hA,tail⟩ := pilotGrazingCutTail hV hR k
  obtain ⟨C,hC,jet⟩ := pilotGrazingDivisionJet hV hR
  have hCA : 1 ≤ C*A := one_le_mul_of_one_le_of_one_le hC hA
  refine ⟨V,hV,?_⟩
  filter_upwards [pilotGrazingDivisionRate hδ hκ₀ q r hCA,eventually_ge_atTop (1:ℕ)] with N rate hN
  intro w D l hD₁ y p z hy hp hp₂ hCross hyz H hH hOdd
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hN₀ := zero_lt_one.trans_le hN₁
  have hw : 0 < w := inv_pos.mpr hN₀
  have hw₁ : w ≤ 1 := inv_le_one_of_one_le₀ hN₁
  have hD : 0 < D := div_pos hδ hN₀
  have hl₀ : 0 ≤ l := Real.sqrt_nonneg _
  have hlw : 1 ≤ l*w := rate.1
  have hl : 1 ≤ l := hlw.trans (mul_le_of_le_one_right hl₀ hw₁)
  obtain ⟨f,hf,approx⟩ := divide l hl hw hw₁ hlw y p hy hp hp₂ hCross H hH hOdd
  let a := (N:ℂ)^q
  let b := (((l:ℂ)*(w:ℂ))⁻¹)^k
  let F := pilotGrazingModulate l y p f
  let u := fun x => (1 - (pilotGrazingInnerCut (D⁻¹ • (x-z)) : ℂ)) * F x
  have hF : ContDiff ℝ ∞ F := pilotGrazingModulate_smooth ..
  have hu : ContDiff ℝ ∞ u := by
    have hCut : ContDiff ℝ ∞ (fun x : Space3 => (pilotGrazingInnerCut (D⁻¹ • (x-z)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (pilotGrazingInnerCut.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul D⁻¹))
    exact (contDiff_const.sub hCut).mul hF
  let B := A*l^8*((l*D)⁻¹)^k
  have hB : 0 ≤ B := by
    have ha₀ := zero_le_one.trans hA
    dsimp only [B]
    positivity
  have huJet := tail hl hD hD₁ rate.2.1 y p z hy hp₂ hyz f hf
  have hRate : C*‖a‖*(B+l^2*‖b‖) ≤ ((N:ℝ)⁻¹)^r := by
    have ha : ‖a‖ = (N:ℝ)^q := by rw [show a = (N:ℂ)^q from rfl,norm_pow,Complex.norm_natCast]
    have hb : ‖b‖ = ((l*w)⁻¹)^k := by
      dsimp only [b]
      rw [norm_pow,norm_inv,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg hl₀,Real.norm_of_nonneg hw.le]
    rw [ha,hb]
    have hc₀ := zero_le_one.trans hC
    calc
      _ ≤ C*(N:ℝ)^q*(B + A*(l^2*((l*w)⁻¹)^k)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (le_mul_of_one_le_left (by positivity) hA)) (by positivity)
      _ = C*A*(N:ℝ)^q*(l^8*((l*D)⁻¹)^k + l^2*((l*w)⁻¹)^k) := by dsimp only [B]; ring
      _ ≤ _ := rate.2.2
  refine ⟨f,hf,?_⟩
  intro i j h e
  obtain ⟨g,hg,hEq⟩ := approx i j
  have hJet := jet hl y p hy hp₂ g hg hu hB huJet i j a b
  have hScalar : h = fun x => a * F x + (-a) * u x := by
    funext x
    dsimp only [h,a,u,F]
    ring
  have he : e = fun x => a * (grazingPolynomialTensor i j u x + b * pilotGrazingModulate l y p g x) := by
    funext x
    change a * pilotGrazingModulate l y p (H i j) x - grazingPolynomialTensor i j h x = _
    rw [hScalar,pilotGrazingPolynomialLinear i j hF hu,hEq]
    dsimp only [F,b]
    ring
  rw [he]
  exact ⟨hJet.1,fun n hn x => (hJet.2 n hn x).trans hRate⟩

end QG.Scalar.Measurements.Stations
