import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceProfile
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceDominate
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSlicePhysical

/-! Integrate the hard-dual limit on the incident profile against
varying ordered tests. The physical shift is used inside the derivative. -/

noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical
open private softSlice_vanish from QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceLift

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B r R : ℝ}
  {U V : Set (Shell 2)} {F : Set (Sector 2)}
  {u : ℕ → Sector 2} {v : ℕ → Sector 3} {a t s : ℕ → ℝ} {μ : ℂ}

private theorem softSlice_price {α β γ : ℂ} {X Y : Op x.H} {C M : ℝ}
    (hC : 0 ≤ C) (hX : ‖X‖ ≤ C) {f g w : Sector 2}
    (hf : Ordered (cartesian c f)) (hg : Ordered (cartesian c g))
    (hw : Ordered (cartesian c w)) (hfM : normSector (cartesian c f) ≤ M)
    (hgM : normSector (cartesian c g) ≤ M)
    (hα : α = ⟪p.inject 2 w,X (p.inject 2 f)⟫_ℂ)
    (hβ : β = ⟪p.inject 2 w,X (p.inject 2 g)⟫_ℂ)
    (hγ : γ = ⟪p.inject 2 w,Y (p.inject 2 g)⟫_ℂ) (μ : ℂ) :
    let N := normSector (cartesian c w)
    ‖α + μ * γ‖ ≤ ((C + ‖μ‖ * ‖Y‖) * M) * N ∧
    ‖α + μ * γ‖ ≤ C * normSector (cartesian c (f - g)) * N + ‖β + μ * γ‖ := by
  intro N
  have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans hfM
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have ha := (inject_norm_le_normSector p hf).trans hfM
  have hb := (inject_norm_le_normSector p hg).trans hgM
  have hn := inject_norm_le_normSector p hw
  constructor
  · rw [hα,hγ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (norm_inner_le_norm _ _) (mul_le_mul_of_nonneg_left
      (norm_inner_le_norm _ _) (norm_nonneg _))).trans ?_
    have he := (X.le_opNorm _).trans (mul_le_mul hX ha (norm_nonneg _) hC)
    have he' := (Y.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    calc
      _ ≤ N * (C * M) + ‖μ‖ * (N * (‖Y‖ * M)) := by gcongr
      _ = _ := by ring
  refine (norm_le_norm_sub_add (α + μ * γ) (β + μ * γ)).trans (add_le_add_left ?_ _)
  rw [add_sub_add_right_eq_sub,hα,hβ,← inner_sub_right,← map_sub,mul_comm _ N]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul hn
    ((X.le_opNorm _).trans (mul_le_mul hX (softSlice_inject_sub p hf hg) (norm_nonneg _) hC))
    (norm_nonneg _) hN)

set_option maxHeartbeats 1600000 in
theorem softSlice_compare (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (hcore : FullCollisionCoreBounds p A)
    (hc : ∃ C ≥ (0 : ℝ), ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ C * y * (1 + |Real.log y|))
    (h : Hard U V) (hF : SmoothPackets c F U) (hu : ∀ n, u n ∈ F)
    (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (hs : Tendsto (fun n => a n * s n) atTop (times out)) (hr : 0 < r)
    (hv : ∀ n, supported {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R} (v n))
    (hv₀ : ∀ n, ∀ y ∉ {z : Shell 3 | firstTwo z ∈ V ∧ ‖z 2‖ ∈ Icc r R}, ∀ i, v n y i = 0)
    (hv₁ : ∀ n, normSector (cartesian c (v n)) ≤ 1)
    (hlim : SoftSliceLimit p A d ϑ V a t s u μ) :
    Tendsto (fun n => softSliceDerivative L hp (a n) (t n) (s n) (u n) (v n) +
      μ * softRead (v n) (softIncidentShift c (a n) (t n) (u n))) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,P,hP,hU⟩ := softSlice_margin h
  have hUP : U ⊆ P := fun q hq => hU q hq q ((dist_self _).trans_le hδ.le)
  have hPV := softInput_enclosure hP
  let f n := softSliceIncoming c B P (a n) (t n) (u n)
  let g n := softSliceIdeal c (a n) (t n) (u n)
  let T n := softSlicePair p A d ϑ (a n) (s n)
  let H n := softSliceRead r R (T n) (f n) (v n)
  let J n := softSliceRead r R (bracketTree p) (g n) (v n)
  let Z (n : ℕ) (j : Spins 1) (k : Shell 1) := H n j k + μ * J n j k
  have hJ (n) : (∀ j, Integrable (J n j) volume) ∧
      softRead (v n) (softIncidentShift c (a n) (t n) (u n)) = ∑ j, ∫ k, J n j k :=
    softSlice_bracket p h hF (hu n) hr (hv n) (a n) (t n)
  have hH (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, (∀ j, Integrable (H n j) volume) ∧
      ‖softSliceDerivative L hp (a n) (t n) (s n) (u n) (v n) - ∑ j, ∫ k, H n j k‖ < ε := by
    filter_upwards [ha.eventually (softSlice_physical L hp hcore h hP hδ hU hF hr R hε)] with n hn
    exact hn _ (hu n) _ (hv n) (hv₀ n) (hv₁ n) (t n) (s n)
  obtain ⟨X,Y,C,hC,hX,hread,_⟩ := softSlice_operators p A d ϑ hc hPV ha out hs
  obtain ⟨⟨M,hM,hm⟩,hclose⟩ := softSlice_close L.shifts.small.1 hp.half hPV hr R h.1 hF hu ha t
  let D := (C + ‖μ‖ * ‖Y‖) * M
  have hD : 0 ≤ D := by unfold D; positivity
  let N n j k := normSector (cartesian c (softSlice (v n) k j))
  have hprice : ∀ᶠ n in atTop, ∀ j, ∀ᵐ k : Shell 1 ∂volume, ‖k 0‖ ∈ Icc r R →
      let w := softSlice (v n) k j
      supported V w ∧
      ‖Z n j k‖ ≤ onShell k * (D * N n j k) ∧
      ‖Z n j k‖ ≤ onShell k * (C * normSector (cartesian c (f n k j - g n k j)) * N n j k +
        ‖T n (g n k j) w + μ * bracketTree p (g n k j) w‖) := by
    filter_upwards [ha.eventually self_mem_nhdsWithin,hm,hread] with n hn hbound he j
    filter_upwards [softSlice_incoming L.shifts.small.1 hp.half hP hn (hF.1 _ (hu n)).2.1 (t n) j,
      softSlice_supported (hv n) j] with k hf hw hk w
    have hk₀ := norm_pos_iff.mp (hr.trans_le hk.1)
    obtain ⟨hg,hg₀,hge,_⟩ := softSlice_ideal h.1 hUP hF (hu n) (a n) (t n) k j hk₀
    obtain ⟨hfm,hgm⟩ := hbound k hk j
    dsimp only [softSliceIdeal] at hge
    rw [hge] at hgm
    have hf₀ : ∀ q ∉ permutedShellSet P, ∀ i, f n k j q i = 0 :=
      fun _ hq i => congrFun (indicator_of_notMem hq _) i
    have hw₀ := softSlice_vanish (hv₀ n) k j
    obtain ⟨ho,hwo⟩ := hard_cartesian c hPV hf hw
    have hgo := (hard_cartesian c hPV hg hw).1
    obtain ⟨hβ,hγ⟩ := he hg hw hg₀ hw₀
    have hpair := softSlice_price hC (hX n) ho hgo hwo hfm hgm
      (he hf hw hf₀ hw₀).1 hβ hγ μ
    have hwgt : ‖Z n j k‖ = onShell k *
        ‖T n (f n k j) w + μ * bracketTree p (g n k j) w‖ := by
      dsimp only [Z,H,J,softSliceRead,w]
      rw [ite_eq_left hk,ite_eq_left hk,mul_left_comm μ,← mul_add,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (onShell_nonneg _)]
    rw [hwgt]
    exact ⟨hw,mul_le_mul_of_nonneg_left hpair.1 (onShell_nonneg _),
      mul_le_mul_of_nonneg_left hpair.2 (onShell_nonneg _)⟩
  have hZ : Tendsto (fun n => ∑ j, ∫ k, Z n j k) atTop (𝓝 0) := by
    refine softSlice_dominate h hr hv hv₁ ?_ ?_ hD ?_ ?_
    · exact (hH 1 one_pos).mono fun n hn j => (hn.1 j).add (((hJ n).1 j).const_mul μ)
    · intro n j k hk
      simp only [Z,H,J,softSliceRead,ite_eq_right hk,mul_zero,add_zero]
    · exact hprice.mono fun _ hn j => (hn j).mono fun _ hk hz => (hk hz).2.1
    intro j
    obtain ⟨m,hm⟩ := eventually_atTop.mp hprice
    have hbase : ∀ᵐ k : Shell 1 ∂volume, ∀ n ≥ m, ‖k 0‖ ∈ Icc r R →
        let w := softSlice (v n) k j
        supported V w ∧
        ‖Z n j k‖ ≤ onShell k * (C * normSector (cartesian c (f n k j - g n k j)) * N n j k +
          ‖T n (g n k j) w + μ * bracketTree p (g n k j) w‖) := by
      refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun hn => ?_
      exact (hm n hn j).mono fun _ hk hz => ⟨(hk hz).1,(hk hz).2.2⟩
    filter_upwards [hbase,hclose j] with k hk hconv hk' ε hε
    have hk₀ := norm_pos_iff.mp (hr.trans_le hk'.1)
    have hdiff : Tendsto (fun n => C * normSector (cartesian c (f n k j - g n k j))) atTop (𝓝 0) := by
      have he (n) := (softSlice_ideal h.1 hUP hF (hu n) (a n) (t n) k j hk₀).2.2.1
      dsimp only [softSliceIdeal] at he
      simpa only [he,mul_zero,f,g,softSliceIncoming,softSliceIdeal] using (hconv hk').const_mul C
    filter_upwards [eventually_ge_atTop m,hdiff.eventually_le_const (half_pos hε),
      hlim k j hk₀ _ (half_pos hε)] with n hn he hl
    obtain ⟨hw,hz⟩ := hk n hn hk'
    refine hz.trans (mul_le_mul_of_nonneg_left ?_ (onShell_nonneg _))
    have hN : 0 ≤ normSector (cartesian c (softSlice (v n) k j)) := Real.sqrt_nonneg _
    exact (add_le_add (mul_le_mul_of_nonneg_right he hN)
      (hl _ hw (softSlice_vanish (hv₀ n) k j))).trans_eq (by rw [← add_mul,add_halves])
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hH _ (half_pos hε),hZ.norm.eventually_lt_const
    (by rw [norm_zero]; exact half_pos hε : ‖(0:ℂ)‖ < ε/2)] with n hn hz
  dsimp only [Z] at hz
  simp_rw [integral_add (hn.1 _) (((hJ n).1 _).const_mul μ),integral_const_mul,
    Finset.sum_add_distrib,← Finset.mul_sum] at hz
  rw [dist_zero_right,(hJ n).2]
  have hh := (norm_add_le _ _).trans_lt ((add_lt_add hn.2 hz).trans_eq (add_halves ε))
  rw [← add_assoc,sub_add_cancel] at hh
  exact hh

end QG.Scalar.Scattering
