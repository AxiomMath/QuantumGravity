import QG.Scalar.Scattering.DatedPackets.DatedRestoreSlot

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private orderedLabels orderedLabelWave orderedLabelWave_norm
  from QG.Scalar.Scattering.Products.OrderedDense
open private datedPacket_wave_eq datedPacket_ordered datedPacket_wave_linear
  from QG.Scalar.Scattering.DatedPackets.DatedPacketPartition
open private datedRestore_product_ae from QG.Scalar.Scattering.DatedPackets.DatedRestoreSlot

private def softMarkSupport_mask (c : Constants) {n : ℕ} (P : Set (Shell n)) :
    Sector n →ₗ[ℂ] Sector n where
  toFun u := ((fun q : Shell n => c.hbar⁻¹ • q) ⁻¹' P).indicator u
  map_add' u v := by
    funext q
    by_cases hq : c.hbar⁻¹ • q ∈ P <;> simp [hq]
  map_smul' z u := by
    funext q
    by_cases hq : c.hbar⁻¹ • q ∈ P <;> simp [hq]

private theorem softMarkSupport_cartesian (c : Constants) {n : ℕ} (P : Set (Shell n))
    (u : Sector n) : cartesian c (softMarkSupport_mask c P u) = P.indicator (cartesian c u) := by
  funext q a
  by_cases hq : q ∈ P <;> simp [softMarkSupport_mask, cartesian, inv_smul_smul₀ c.quantum.ne', hq]

private theorem softMarkSupport_ordered {c : Constants} {n : ℕ} {P : Set (Shell n)}
    (hP : MeasurableSet P) {u : Sector n} (hu : Ordered (cartesian c u)) :
    Ordered (cartesian c (softMarkSupport_mask c P u)) := by
  rw [softMarkSupport_cartesian]
  refine ⟨fun a => ?_, ?_⟩
  · convert (hu.1 a).indicator hP.nullMeasurableSet using 1
    funext q
    by_cases hq : q ∈ P <;> simp [hq]
  · filter_upwards [hu.2] with q hq a i
    by_cases hmem : q ∈ P
    · simpa only [indicator_of_mem hmem] using hq a i
    · simp only [indicator_of_notMem hmem]
      exact screen_zero (q i)

private theorem softMarkSupport_contract {c : Constants} {n : ℕ} {P : Set (Shell n)}
    (hP : MeasurableSet P) {u : Sector n} (hu : Ordered (cartesian c u)) :
    normSector (cartesian c (softMarkSupport_mask c P u)) ≤ normSector (cartesian c u) := by
  have hv := softMarkSupport_ordered hP hu
  simp only [normSector, sectorInner_diag_re]
  apply Real.sqrt_le_sqrt
  refine integral_mono
    (integrable_finsetSum _ fun a _ => (hv.1 a).integrable_norm_pow (by decide))
    (integrable_finsetSum _ fun a _ => (hu.1 a).integrable_norm_pow (by decide)) fun q => ?_
  rw [softMarkSupport_cartesian]
  by_cases hq : q ∈ P
  · simp [hq]
  · simpa [hq] using Finset.sum_nonneg (fun (a : Spins n) _ => sq_nonneg ‖cartesian c u q a‖)

private theorem softMarkSupport_amplitude {P : Set Space3} (hP : MeasurableSet P)
    {g : Amp} (hg : Amplitude g) : Amplitude (P.indicator g) := by
  refine ⟨fun a => ?_, ?_⟩
  · convert (hg.1 a).indicator hP.nullMeasurableSet using 1
    funext q
    by_cases hq : q ∈ P <;> simp [hq]
  · filter_upwards [hg.2] with q hq
    by_cases hmem : q ∈ P
    · simpa only [indicator_of_mem hmem] using hq
    · simpa only [indicator_of_notMem hmem] using screen_zero q

private theorem softMarkSupport_product {n : ℕ} (P : Fin n → Set Space3) (g : Fin n → Amp) :
    productLabel (fun i => (P i).indicator (g i)) =
      (univ.pi P).indicator (productLabel g) := by
  funext q a
  by_cases hq : ∀ i, q i ∈ P i
  · have hmem : q ∈ univ.pi P := fun i _ => hq i
    rw [indicator_of_mem hmem]
    exact Finset.prod_congr rfl fun i _ => congrFun (indicator_of_mem (hq i) (g i)) (a i)
  · have hmem : q ∉ univ.pi P := fun h => hq (fun i => h i (mem_univ i))
    rw [indicator_of_notMem hmem, Pi.zero_apply]
    obtain ⟨i, hi⟩ := not_forall.mp hq
    exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun (indicator_of_notMem hi (g i)) (a i))

private theorem softMarkSupport_mask_product (c : Constants) {n : ℕ}
    (P : Fin n → Set Space3) (g : Fin n → Amp) :
    softMarkSupport_mask c (univ.pi P) (invariant c (productLabel g)) =
      invariant c (productLabel (fun i => (P i).indicator (g i))) := by
  rw [softMarkSupport_product]
  funext q a
  by_cases hq : c.hbar⁻¹ • q ∈ univ.pi P <;> simp [softMarkSupport_mask, invariant, hq]

set_option maxHeartbeats 1100000 in
private theorem softMarkSupport_commute {c : Constants} {n : ℕ} {s : Fin n → Amp → Amp}
    {B : ℝ} (A : DatedPacketMap c s B)
    (h : ∀ i g, Amplitude g → ∀ P : Set Space3, MeasurableSet P →
      s i (P.indicator g) =ᵐ[volume] P.indicator (s i g))
    (P : Fin n → Set Space3) (hP : ∀ i, MeasurableSet (P i))
    {u : Sector n} (hu : Ordered (cartesian c u)) :
    cartesian c (A.act (softMarkSupport_mask c (univ.pi P) u)) =ᵐ[volume]
      cartesian c (softMarkSupport_mask c (univ.pi P) (A.act u)) := by
  have hRect : MeasurableSet (univ.pi P) := MeasurableSet.pi (to_countable _) fun i _ => hP i
  let W := orderedLabelWave c n
  let T := datedPacket_ordered A
  let M : orderedLabels c n →ₗ[ℂ] orderedLabels c n :=
    (softMarkSupport_mask c (univ.pi P)).restrict fun _ hv => softMarkSupport_ordered hRect hv
  let F (v : orderedLabels c n) := W (T (M v)) - W (M (T v))
  have hT (v : orderedLabels c n) : ‖W (T v)‖ ≤ max B 0 * ‖W v‖ := by
    rw [orderedLabelWave_norm, orderedLabelWave_norm]
    exact (A.bound _ v.property).trans
      (mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.sqrt_nonneg _))
  have hM (v : orderedLabels c n) : ‖W (M v)‖ ≤ ‖W v‖ := by
    rw [orderedLabelWave_norm, orderedLabelWave_norm]
    exact softMarkSupport_contract hRect v.property
  have hBound (v : orderedLabels c n) : ‖F v‖ ≤ (max B 0 + max B 0) * ‖W v‖ := by
    rw [add_mul]
    exact (norm_sub_le _ _).trans <| add_le_add
      ((hT (M v)).trans (mul_le_mul_of_nonneg_left (hM v) (le_max_right B 0)))
      ((hM (T v)).trans (hT v))
  have hLinear (v d : orderedLabels c n) (z : ℂ) : F (z • v + d) = z • F v + F d := by
    have hOut : W (M (T (z • v + d))) = z • W (M (T v)) + W (M (T d)) := by
      rw [← map_smul, ← map_add, ← map_smul, ← map_add]
      apply datedPacket_wave_eq.mpr
      have he := A.linear _ _ v.property d.property z
      change cartesian c (softMarkSupport_mask c (univ.pi P) (A.act (z • (v : Sector n) + d))) =ᵐ[volume]
        cartesian c (softMarkSupport_mask c (univ.pi P) (z • A.act v + A.act d))
      simp only [softMarkSupport_cartesian]
      filter_upwards [he] with q hq
      by_cases hm : q ∈ univ.pi P <;> simp [hm, hq]
    dsimp only [F]
    rw [map_add M, map_smul M, datedPacket_wave_linear A, hOut, smul_sub, add_sub_add_comm]
  let G (v : Sector n) := if hv : Ordered (cartesian c v) then F ⟨v, hv⟩ else 0
  have hG (v : Sector n) (hv : Ordered (cartesian c v)) : G v = F ⟨v, hv⟩ := dite_eq_left hv
  have hZero : G u = 0 := by
    apply datedFlight_vanish G (B := max B 0 + max B 0) _ _ _ hu
    · intro v hv
      rw [hG _ hv, ← orderedLabelWave_norm ⟨v, hv⟩]
      exact hBound ⟨v, hv⟩
    · intro v d hv hd z
      let V : orderedLabels c n := ⟨v, hv⟩
      let D : orderedLabels c n := ⟨d, hd⟩
      change G ((z • V + D : orderedLabels c n) : Sector n) = z • G v + G d
      rw [hG _ (z • V + D).property, hG _ hv, hG _ hd]
      exact hLinear V D z
    · intro g hg
      let v : orderedLabels c n := ⟨_, ordered_productPacket c hg⟩
      rw [hG _ v.property]
      apply sub_eq_zero.mpr
      apply datedPacket_wave_eq.mpr
      change cartesian c (A.act (softMarkSupport_mask c (univ.pi P) (invariant c (productLabel g)))) =ᵐ[volume]
        cartesian c (softMarkSupport_mask c (univ.pi P) (A.act (invariant c (productLabel g))))
      rw [softMarkSupport_mask_product, softMarkSupport_cartesian]
      refine (A.product _ (fun i => softMarkSupport_amplitude (hP i) (hg i))).trans ?_
      refine (datedRestore_product_ae (fun i => h i (g i) (hg i) (P i) (hP i))).trans ?_
      rw [softMarkSupport_product]
      filter_upwards [A.product g hg] with q hq
      by_cases hqP : q ∈ univ.pi P <;> simp [hqP, hq]
  rw [hG _ hu] at hZero
  exact datedPacket_wave_eq.mp (sub_eq_zero.mp hZero)

private theorem softMarkSupport_zero_on_box {c : Constants} {n : ℕ} {s : Fin n → Amp → Amp}
    {B : ℝ} (A : DatedPacketMap c s B)
    (h : ∀ i g, Amplitude g → ∀ P : Set Space3, MeasurableSet P →
      s i (P.indicator g) =ᵐ[volume] P.indicator (s i g))
    (P : Fin n → Set Space3) (hP : ∀ i, MeasurableSet (P i))
    {u : Sector n} (hu : Ordered (cartesian c u))
    (hs : ∀ᵐ q ∂volume, q ∈ univ.pi P → cartesian c u q = 0) :
    ∀ᵐ q ∂volume, q ∈ univ.pi P → cartesian c (A.act u) q = 0 := by
  let W := orderedLabelWave c n
  let T := datedPacket_ordered A
  have hRect : MeasurableSet (univ.pi P) := MeasurableSet.pi (to_countable _) fun i _ => hP i
  let V : orderedLabels c n := ⟨softMarkSupport_mask c (univ.pi P) u, softMarkSupport_ordered hRect hu⟩
  have hV : cartesian c (V : Sector n) =ᵐ[volume] cartesian c (0 : Sector n) := by
    change cartesian c (softMarkSupport_mask c (univ.pi P) u) =ᵐ[volume] _
    rw [softMarkSupport_cartesian]
    filter_upwards [hs] with q hq
    have h0 : cartesian c (0 : Sector n) q = 0 := by
      funext a
      simp [cartesian]
    rw [h0]
    by_cases hm : q ∈ univ.pi P
    · rw [indicator_of_mem hm, hq hm]
    · rw [indicator_of_notMem hm]
  have hWV : W V = 0 := by
    rw [← map_zero W]
    exact datedPacket_wave_eq.mpr hV
  have hBound : ‖W (T V)‖ ≤ B * ‖W V‖ := by
    rw [orderedLabelWave_norm, orderedLabelWave_norm]
    exact A.bound _ V.property
  rw [hWV, norm_zero, mul_zero] at hBound
  have hWT : W (T V) = 0 := norm_eq_zero.mp (le_antisymm hBound (norm_nonneg _))
  rw [← map_zero W] at hWT
  have hOut := (softMarkSupport_commute A h P hP hu).symm.trans (datedPacket_wave_eq.mp hWT)
  rw [softMarkSupport_cartesian] at hOut
  filter_upwards [hOut] with q hq hm
  rw [indicator_of_mem hm] at hq
  rw [hq]
  funext a
  simp [cartesian]

/-- A tensor of slot maps commuting with measurable momentum indicators
preserves every closed Cartesian support of an ordered packet. -/
theorem DatedPacketMap.closed_support {c : Constants} {n : ℕ} {s : Fin n → Amp → Amp}
    {B : ℝ} (A : DatedPacketMap c s B)
    (h : ∀ i g, Amplitude g → ∀ P : Set Space3, MeasurableSet P →
      s i (P.indicator g) =ᵐ[volume] P.indicator (s i g))
    {K : Set (Shell n)} (hK : IsClosed K) {u : Sector n} (hu : Ordered (cartesian c u))
    (hs : ∀ᵐ q ∂volume, cartesian c u q ≠ 0 → q ∈ K) :
    ∀ᵐ q ∂volume, cartesian c (A.act u) q ≠ 0 → q ∈ K := by
  let Outside : Set (Shell n) := Kᶜ
  choose r hr hsub using fun x : Outside => Metric.isOpen_iff.mp hK.isOpen_compl x x.property
  let U (x : Outside) := Metric.ball (x : Shell n) (r x)
  obtain ⟨t, ht, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun _ => Metric.isOpen_ball)
  have : Countable t := ht.to_subtype
  have hBox (x : t) : ∀ᵐ q ∂volume, q ∈ U x → cartesian c (A.act u) q = 0 := by
    rw [show U x = univ.pi (fun i => Metric.ball ((x : Outside).1 i) (r x)) from
      ball_pi _ (hr x)]
    apply softMarkSupport_zero_on_box A h _ (fun _ => Metric.isOpen_ball.measurableSet) hu
    filter_upwards [hs] with q hq hmem
    exact not_ne_iff.mp fun hne => (hsub x (by rwa [ball_pi _ (hr x)])) (hq hne)
  filter_upwards [ae_all_iff.mpr hBox] with q hq hne
  by_contra hqK
  let x : Outside := ⟨q, hqK⟩
  have hmem : q ∈ ⋃ x ∈ t, U x := by
    rw [hcover]
    exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩
  obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.mp hmem
  exact hne (hq ⟨y, hy⟩ hqy)

end QG.Scalar.Scattering
