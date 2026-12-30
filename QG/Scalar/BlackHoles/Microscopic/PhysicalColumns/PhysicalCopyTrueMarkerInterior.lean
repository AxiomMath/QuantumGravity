import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarkerPosition
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeFilling

/-! Uniform original-marker support and translated exterior estimates at
the nearest high-body scale. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Scalar.Laboratory
open scoped Classical ENNReal FourierTransform SchwartzMap Topology

namespace QG.Scalar.Microscopic.PhysicalCopyTrueMarker

open PhysicalFillingGeometry (scale)
open PhysicalFourierRepresentative (radiusScale)
open private common_displacement_small from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellInterior

theorem coefficient_parity (c : Constants) {q : ℕ} (hq : 0 < q) (τ : ℝ)
    (k : Shell 3) (σ : Spins 3) :
    coefficient c hq τ (-k) σ = coefficient c hq τ k σ :=
  coefficient_rotation c hq τ k σ (LinearIsometryEquiv.neg ℝ)

/-- The occupied sector supplies the original marker-band input to the
centered filling propagator. -/
theorem realized_supported {c : Constants} (x : Realized c) {q : ℕ} (hq : 0 < q) {τ : ℝ}
    (hτ : τ ≤ 1 / 8)
    (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
    {v : x.H.E} (hv : x.F.wave 3 v =ᵐ[volume] coefficient c hq τ)
    (hz : ∀ n, 3 ≠ n → x.F.wave n v =ᵐ[volume] 0) :
    BodyPlacement.Supported x v (fun _ k _ => ∀ j,
      frequency c (k j) ∈ BodyPlacement.markerBand (scale q)) := by
  intro n
  by_cases hn : n = 3
  · subst n
    filter_upwards [hv] with k hk σ hne j
    have hcoeff : coefficient c hq τ k σ ≠ 0 := by rwa [hk] at hne
    exact PhysicalFillingGeometry.markerWindow_subset q
      ((coefficient_support c hq hτ (le_refl 1) hw hcoeff).2.2 j)
  · filter_upwards [hz n (Ne.symm hn)] with k hk σ hne
    exact False.elim (hne (by simp [hk]))

/-- On the ordered slice the smooth marker uses the original guard and
does not change the filling energy read or its charge allowance. -/
theorem ordered_charge_support {c : Constants} {b : Radius} (p : Body.Calibration b)
    {m τ C : ℝ} {q : ℕ} (R : PhysicalLargeFilling.Room p m C q)
    (hτ : τ ≤ 1 / 8) (hC : 1 ≤ C)
    (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
    {V : Set ℝ} (hV : V ⊆ PhysicalLargeFilling.admissible p q m (PhysicalLargeFilling.width m τ C))
    {k : Shell (PhysicalFillingGeometry.size q)}
    (hF : ∀ j, frequency c (k (PhysicalFillingGeometry.index q (.inl j))) ∈
      PhysicalFillingGeometry.fillingWindow q)
    (hE : PhysicalFillingGeometry.fillingEnergy c q k ∈ V)
    (hM : ‖PhysicalFillingGeometry.fillingMomentum c q k‖ < PhysicalLargeFilling.width m τ C)
    (hmark : coefficient c R.bands.pos τ
        (fun i => k (PhysicalFillingGeometry.index q (.inr i))) (fun _ => sc) ≠ 0) :
    k ∈ PhysicalFillingGeometry.ordered c q (PhysicalLargeFilling.width m τ C)
        (C * (scale q)^(-1+τ:ℝ)) V ∧
      Body.bandSum c k (Body.filling (scale q)) ∈ V ∧
      ‖BodyPlacement.bandMomentum c k (Body.filling (scale q))‖ +
        |Body.bandSum c k (Body.filling (scale q)) - PhysicalLargeFilling.target p m| <
          C * m^(-1+2*τ:ℝ) := by
  have ⟨_,hMomentum,hLegs⟩ := coefficient_support c R.bands.pos hτ hC hw hmark
  have hp : PhysicalFillingGeometry.positioned c q k := ⟨hF,hLegs⟩
  obtain ⟨hEnergy,hP,_,_,_⟩ := PhysicalFillingGeometry.positioned_reads R.bands hp
  refine ⟨⟨hp,hE,hM,hMomentum⟩, hEnergy ▸ hE, ?_⟩
  rw [hEnergy,hP]
  have hwidth := (hV hE).2
  unfold PhysicalLargeFilling.width at hM hwidth
  linarith

theorem nearestScale_bounds :
    ∀ᶠ m : ℝ in atTop, m / 2 ≤ BodyPlacement.nearestScale m ∧
      BodyPlacement.nearestScale m ≤ 2 * m := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually_ge_atTop 30,
    eventually_ge_atTop (1:ℝ)] with m hlarge hm
  let u := Real.sqrt (Real.sqrt m)
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have hu : 30 ≤ u := by
    unfold u
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : 0 ≤ m)]
    convert hlarge using 1
    norm_num
  have hu4 : u ^ 4 = m := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg m),
      Real.sq_sqrt (by linarith)]
  have hpow : 15 * u ^ 3 ≤ m / 2 := by
    have h := mul_le_mul_of_nonneg_right hu (pow_nonneg hu₀ 3)
    rw [← hu4]
    nlinarith [show u * u ^ 3 = u ^ 4 by ring]
  have hnear := abs_le.mp ((QG.Scalar.Binding.nearestScale_distance_le hm).trans hpow)
  constructor <;> linarith [hnear.1, hnear.2]

private theorem eventual_reference {P : ℝ → Prop} (hP : ∀ᶠ a in atTop, P a) :
    ∀ᶠ m : ℝ in atTop, ∀ q : ℕ, scale q = BodyPlacement.nearestScale m → P (referenceScale q) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp hP
  filter_upwards [nearestScale_bounds, eventually_ge_atTop (max A 1)] with m hm hM q hq
  have h₁ : A ≤ m := (le_max_left _ _).trans hM
  have h₂ : 1 ≤ m := (le_max_right _ _).trans hM
  apply hA
  rw [referenceScale_eq, hq]
  linarith [hm.1]

/-- A single smooth marker per original scale works at every fixed
positive fraction of the mass and every graph order. Its radius and
momentum support use the original physical coordinates. -/
theorem exists_interior_family {c : Constants} (x : Realized c) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 8) :
    ∃ v : ℕ → x.H.E,
      (∀ᶠ m : ℝ in atTop, ∀ (q : ℕ) (hq : 0 < q),
        scale q = BodyPlacement.nearestScale m →
        ‖v q‖ = 1 ∧
        (x.F.wave 3 (v q) =ᵐ[volume] coefficient c hq τ) ∧
        (∀ n, 3 ≠ n → x.F.wave n (v q) =ᵐ[volume] 0) ∧
        ∀ C ≥ 1, ∀ k σ, coefficient c hq τ k σ ≠ 0 →
          σ = (fun _ => sc) ∧
          ‖c.length • ∑ i, k i‖ < C * (scale q)^(-1+τ:ℝ) ∧
          ∀ i, frequency c (k i) ∈ PhysicalFillingGeometry.markerWindow q) ∧
      ∀ β N : ℝ, 0 < β → 0 < N → ∀ l : ℕ, ∀ᶠ m : ℝ in atTop,
        ∀ (q : ℕ), 0 < q → scale q = BodyPlacement.nearestScale m →
        ∀ s : IdleLaw.Setting, threshold s ≤ m →
        BodyPlacement.InteriorGraph x (fun _ : Fin 1 => v q) (β*m)
          ((r s.1)^(1/4:ℝ)) (m^(-N)) l := by
  let P (q : ℕ) := referenceRadius q τ < (20 * (referenceScale q) ^ (3 / 4 : ℝ))⁻¹
  have hExist (q : ℕ) (hq : 0 < q) (hP : P q) :=
    exists_marker x hq (τ := τ) hP.le
  choose u hunit hwave hzero using hExist
  let v (q : ℕ) : x.H.E := if hq : 0 < q then if hP : P q then u q hq hP else 0 else 0
  have hv {q : ℕ} (hq : 0 < q) (hP : P q) : v q = u q hq hP := by
    simp only [v, dite_eq_left hq, dite_eq_left hP]
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [eventual_reference (oneDateMarkerRadius_strict_eventually hτ')]
      with m hM q hq hnear
    obtain ⟨_,_,hP⟩ := hM q hnear
    have hh : P q := hP
    rw [hv hq hh]
    exact ⟨hunit q hq hh, hwave q hq hh, hzero q hq hh,
      fun C hC _ _ hne => coefficient_support c hq hτ' hC hP.le hne⟩
  · intro β N hβ hN l
    let d := β / (32 * Real.pi)
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨K, hK⟩ := exists_nat_ge (2*N+1)
    obtain ⟨C,hC,hTail⟩ := oneDateMarkerComoving_ball_exterior_rapid hτ hτ' hd K
    filter_upwards [eventual_reference hTail, common_displacement_small β hβ,
      nearestScale_bounds, eventually_ge_atTop (max 1 ((4:ℝ)^(2*l)*C))]
      with m hT hshift hnear hm q hq hs s hth
    obtain ⟨ha,hρ,hw,hTail⟩ := hT q hs
    have hm₁ : 1 ≤ m := (le_max_left _ _).trans hm
    have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
    have hC₄ : (4:ℝ)^(2*l)*C ≤ m := (le_max_right _ _).trans hm
    have hAlo : m ≤ referenceScale q := by rw [referenceScale_eq, hs]; linarith [hnear.1]
    have hAhi : referenceScale q ≤ 32*m := by rw [referenceScale_eq, hs]; linarith [hnear.2]
    have hRad : d ≤ radiusScale (positionConstants c hq) * (β*m/2) := by
      rw [positionRadiusScale]
      have hA₀ : 0 < referenceScale q := zero_lt_one.trans_le ha
      have hLo : d ≤ 4 / (2 * Real.pi * (32 * m)) * (β*m/2) := by
        dsimp [d]
        field_simp [hm₀.ne', Real.pi_ne_zero]
        norm_num
      refine hLo.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      calc
        _ ≤ 4 / (2 * Real.pi * referenceScale q) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          gcongr
        _ ≤ _ := div_le_div_of_nonneg_right (dilation_bounds hq).1 (by positivity)
    have hpow : referenceScale q ^ (-(K:ℝ)) ≤ m ^ (-(2*N+1)) :=
      (Real.rpow_le_rpow_of_nonpos hm₀ hAlo (neg_nonpos.mpr (Nat.cast_nonneg K))).trans
        (Real.rpow_le_rpow_of_exponent_le hm₁ (by linarith))
    have hmass : (4:ℝ)^(2*l) *
        (∫ p in {p : OneDateMarkerCartesian | d ≤ ‖p‖},
          ‖(𝓕⁻ (oneDateMarkerComoving ha hρ hw)) p‖ ^ 2) ≤ (m ^ (-N)) ^ 2 := calc
      _ ≤ (4:ℝ)^(2*l) * (C * referenceScale q ^ (-(K:ℝ))) :=
        mul_le_mul_of_nonneg_left hTail (by positivity)
      _ = ((4:ℝ)^(2*l)*C) * referenceScale q ^ (-(K:ℝ)) := by ring
      _ ≤ m * m ^ (-(2*N+1)) := mul_le_mul hC₄ hpow (by positivity) hm₀.le
      _ = _ := by
        nth_rw 1 [← Real.rpow_one m]
        rw [← Real.rpow_add hm₀, ← Real.rpow_mul_natCast hm₀.le]
        congr 1
        push_cast
        ring
    let hh : P q := hw
    have hGraph := interior_of_comoving_tail x hq ha hρ hw (hwave q hq hh)
      (hzero q hq hh) (R := β*m/2) hRad hmass
    rw [show β*m/2 + β*m/2 = β*m by ring] at hGraph
    rw [hv hq hh]
    exact fun X hX => hGraph X (hX.trans (hshift s hth))

/-- At masses bounded below by a fixed fraction of the opening radius,
the same marker family has the exact error scale used by
`Link.bodyInterior`. -/
theorem link_scale_interior {c : Constants} {x : Realized c} {v : ℕ → x.H.E} {β : ℝ}
    (hV : ∀ N > (0:ℝ), ∀ l : ℕ, ∀ᶠ m : ℝ in atTop,
      ∀ q : ℕ, 0 < q → scale q = BodyPlacement.nearestScale m →
      ∀ s : IdleLaw.Setting, threshold s ≤ m →
      BodyPlacement.InteriorGraph x (fun _ : Fin 1 => v q) (β*m)
        ((r s.1)^(1/4:ℝ)) (m^(-N)) l)
    {σ N : ℝ} (hσ : 0 < σ) (hN : 0 < N) (l : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j → ∀ m : ℝ, σ * r j ≤ m →
      threshold s ≤ m → ∀ q : ℕ, 0 < q → scale q = BodyPlacement.nearestScale m →
      BodyPlacement.InteriorGraph x (fun _ : Fin 1 => v q) (β*m)
        ((r j)^(1/4:ℝ)) ((r j)^(-N)) l := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hV (N+1) (by positivity) l)
  filter_upwards [hr.eventually_ge_atTop (max (M/σ) (σ ^ (-(N+1))))] with j hj s hs m hm hth q hq hScale
  have hr₀ : 0 < r j := by unfold r; positivity
  have hm₀ : 0 < m := (mul_pos hσ hr₀).trans_le hm
  have hbig : M ≤ m := by
    have h := (div_le_iff₀ hσ).mp ((le_max_left _ _).trans hj)
    exact (by simpa only [mul_comm (r j) σ] using h : M ≤ σ*r j).trans hm
  have hError : m ^ (-(N+1)) ≤ (r j)^(-N) := calc
    _ ≤ (σ*r j) ^ (-(N+1)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hσ hr₀) hm (by linarith)
    _ = σ ^ (-(N+1)) * (r j) ^ (-(N+1)) := Real.mul_rpow hσ.le hr₀.le
    _ ≤ (r j) * (r j) ^ (-(N+1)) :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hj) (by positivity)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one (r j)]
      rw [← Real.rpow_add hr₀]
      congr 1
      ring
  intro X hX coeff hc
  have hX' : ‖X‖ ≤ (r s.1)^(1/4:ℝ) := by rwa [hs]
  obtain ⟨z,hz,ht⟩ := hM m hbig q hq hScale s hth X hX' coeff hc
  exact ⟨z,hz,ht.trans (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (Real.rpow_nonneg hm₀.le _) hError 2))⟩

end QG.Scalar.Microscopic.PhysicalCopyTrueMarker
