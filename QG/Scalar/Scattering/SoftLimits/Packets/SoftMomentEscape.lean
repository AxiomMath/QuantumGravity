import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentActive
import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentInput

/-! For escaping formation dates the incoming profile and its radial
conjugate have vanishing fixed angular moments. Each physical band
therefore disappears in the ordered dual norm, at any insertion date. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands Canonical.LogMass Canonical.RadialForms
open private softQuartic_interior from QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticSeries
open private softQuartic_entry_lift_zero from QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticRead
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm

variable {c : Constants} {x : Realized c} {U V : Set (Shell 2)} {a t : ℕ → ℝ}

private theorem softMoment_symm (p : Packets x) {v : Sector 2}
    (hv : Ordered (cartesian c v)) :
    Ordered (cartesian c (symmetrize v)) ∧
      normSector (cartesian c (symmetrize v)) ≤ normSector (cartesian c v) := by
  rw [fastTimed_cartesian_symmetrize]
  have hs := ordered_symmetrize hv
  refine ⟨⟨hs.1,hs.2.2⟩,?_⟩
  calc
    _ = ‖p.inject 2 v‖ := by
      rw [normSector,← inject_inner p hv hv]
      exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) _).symm
    _ ≤ _ := inject_norm_le_normSector p hv

set_option maxHeartbeats 900000 in
private theorem softMoment_band (p : Packets x) (A : CollisionData) (d : Data) (ϑ : Cutoff)
    (hc : ∃ C ≥ (0 : ℝ), ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ C * y * (1 + |Real.log y|))
    (h : Hard U V) {f : ℕ → Sector 2}
    (ho : ∀ n, Ordered (cartesian c (f n))) (hf : ∀ n, supported U (f n))
    (hz : ∀ n, ∀ q ∉ U, ∀ i, f n q i = 0) (hs : ∀ n, symmetrize (f n) = f n)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᶠ n in atTop, normSector (cartesian c (f n)) ≤ M)
    (hdec : ∀ i, SoftMomentDecay (fun n => softMomentWave ϑ (ho n) i))
    (ha : Tendsto a atTop (𝓝[>] 0)) (s : ℕ → ℝ) (μ : ℂ) (l : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v, supported V v → (∀ q ∉ V, ∀ i, v q i = 0) →
      ‖softSliceBand p A d ϑ (a n) (s n) (f n) v (2*l+1) +
        μ * entry p (softQuarticBand d c l) (symmetrize (f n)) (symmetrize v)‖ ≤
        ε * normSector (cartesian c v) := by
  obtain ⟨hU,hV,_,hδ,hl,hr,_⟩ := hard_permutedShellSet h
  obtain ⟨P,hP,hPf,hPU⟩ := softQuartic_interior hU
    (fun u hu => ordinary_total_future_of_mass_pos u (hδ.trans_le (hl u hu).2))
  obtain ⟨Q,hQ,hQf,hQV⟩ := softQuartic_interior hV
    (fun v hv => ordinary_total_future_of_mass_pos v (hδ.trans_le (hr v hv).2))
  let η := ε/2/(M+1)
  have hη : 0 < η := by unfold η; positivity
  have hzero := ha.eventually (softMoment_zero p ϑ d A l hc h hP hQ hPf hQf hPU hQV hη)
  have hact := softMoment_active p ϑ d A l hc hP hQ hPf hQf
    (fun q hq => hPU q ⟨Equiv.refl _,hq⟩) ho hz hdec
    (fun n => a n * s n / c.hbar) μ (half_pos hε)
  filter_upwards [hzero,hact,hb] with n h₀ h₁ hn v hv hv₀
  have hvo := (hard_cartesian c h (hf n) hv).2
  obtain ⟨hsv,hsv'⟩ := softMoment_symm p hvo
  have hvn : 0 ≤ normSector (cartesian c v) := Real.sqrt_nonneg _
  have ht := (softQuartic_read p ϑ d A l h hPU hQV (ho n) hvo (hz n) hv₀).1
  rw [softQuartic_entry_lift_zero p _ (ho n) hvo] at ht
  have hu := h₀ (s n) (hf n) hv (hz n) hv₀
  rw [← ht,hs n]
  rw [hs n] at hu
  have hb' : η * normSector (cartesian c (f n)) ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left (hn.trans (le_add_of_nonneg_right zero_le_one)) hη.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity : M+1 ≠ 0)
  have h₁' := (h₁ _ hsv).trans (mul_le_mul_of_nonneg_left hsv' (half_pos hε).le)
  have h₂ := add_le_add (hu.trans (mul_le_mul_of_nonneg_right hb' hvn)) h₁'
  rw [← add_mul,add_halves] at h₂
  simpa only [← add_assoc,sub_add_cancel] using (norm_add_le _ _).trans h₂

set_option maxHeartbeats 1100000 in
theorem softSlice_escape (p : Packets x) (A : CollisionData) (d : Data) (ϑ : Cutoff)
    (hc : ∃ C ≥ (0 : ℝ), ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ C * y * (1 + |Real.log y|))
    (h : Hard U V) {F : Set (Sector 2)} (hF : SmoothPackets c F U)
    {u : ℕ → Sector 2} (hu : ∀ n, u n ∈ F) (ha : Tendsto a atTop (𝓝[>] 0))
    (ht : Tendsto (fun n => a n ^ 6 * t n) atTop (cocompact ℝ)) (s : ℕ → ℝ) (μ : ℂ) :
    SoftSliceLimit p A d ϑ V a t s u μ := by
  intro k j hk ε hε
  let f n := softSliceIdeal c (a n) (t n) (u n) k j
  have hPV := softInput_enclosure h
  have hi n := softSlice_ideal h.1 Subset.rfl hF (hu n) (a n) (t n) k j hk
  have hf (n) : supported (permutedShellSet U) (f n) := (hi n).1
  obtain ⟨_,hδ,hleg,_⟩ := hPV.2.2
  have ho (n) : Ordered (cartesian c (f n)) :=
    ordered_cartesian_supported c hPV.1 (fun q hq i =>
      norm_pos_iff.mp (hδ.trans_le ((hleg q hq).1 i))) (hf n)
  have hdec (i) : SoftMomentDecay (fun n => softMomentWave ϑ (ho n) i) :=
    softMoment_input h hF hu ht k j hk ϑ i (fun n => softMomentWave_ae ϑ (ho n) i)
  obtain ⟨M,hM,hb⟩ := (softSlice_close (half_pos (planck_pos c)) le_rfl hPV
    (norm_pos_iff.mpr hk) ‖k 0‖ h.1 hF hu ha t).1
  have hb' : ∀ᶠ n in atTop, normSector (cartesian c (f n)) ≤ M := by
    filter_upwards [hb] with n hn
    have hcut : normSector (cartesian c ((permutedShellSet U).indicator (f n))) ≤ M :=
      (hn k ⟨le_rfl,le_rfl⟩ j).2
    rwa [show (permutedShellSet U).indicator (f n) = f n from (hi n).2.2.1] at hcut
  obtain ⟨J,hJ⟩ := softQuartic_finite p A d hPV
  let η := ε / (J.card + 1 : ℝ)
  have hη : 0 < η := by unfold η; positivity
  have hband l := softMoment_band p A d ϑ hc hPV ho hf (fun n => (hi n).2.1)
    (fun n => (hi n).2.2.2) hM hb' hdec ha s μ l hη
  filter_upwards [ha.eventually self_mem_nhdsWithin,
    (eventually_all_finset J).mpr (fun l _ => hband l)] with n hn hband' v hv hv₀
  obtain ⟨hbr,hseries⟩ := hJ (hf n) hv (hi n).2.1 hv₀
  have hsum : softSlicePair p A d ϑ (a n) (s n) (f n) v =
      ∑ l ∈ J, softSliceBand p A d ϑ (a n) (s n) (f n) v (2*l+1) := by
    have he := ((hseries (a n) hn ϑ (s n/c.hbar)).div_const ((a n ^ 2 : ℝ) : ℂ)).tsum_eq
    rw [Finset.sum_div] at he
    exact he
  change ‖softSlicePair p A d ϑ (a n) (s n) (f n) v + μ * bracketTree p (f n) v‖ ≤ _
  rw [hsum,hbr,Finset.mul_sum,← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l hl => hband' l hl v hv hv₀).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq
    (div_mul_cancel₀ _ (by positivity : (J.card : ℝ)+1 ≠ 0))

end QG.Scalar.Scattering
