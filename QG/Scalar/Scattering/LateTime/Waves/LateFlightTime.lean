import QG.Scalar.Scattering.LateTime.Waves.LateFlightFree
import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.Scattering.Radial.FockSectorStrong
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! Comparison of fixed-occupation Cartesian waves after free inversion. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

/-- For a fixed sector, bounded Cartesian representatives on the unit
momentum box have norm bounded linearly by their component bound. -/
theorem late_flight_box_norm (m : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ {δ D : ℝ} {u : Sector m}, 0 ≤ D →
      LateTreeBox u δ D → FastTreeL2 u → normSector u ≤ A*D := by
  let B := Metric.closedBall (0 : Shell m) 1
  let N := (Fintype.card (Spins m) : ℝ)
  let W := (volume : Measure (Shell m)).real B * N
  have hW : 0 ≤ W := mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)
  refine ⟨Real.sqrt W, Real.sqrt_nonneg _, ?_⟩
  intro δ D u hD hBox hL2
  have hInt : Integrable (fun k => ∑ i : Spins m, ‖u k i‖^2) volume :=
    integrable_finsetSum _ (fun i _ => (hL2 i).integrable_norm_pow (by decide))
  have hOutside : ∀ᵐ k ∂volume, k ∉ B → (∑ i : Spins m, ‖u k i‖^2) = 0 := by
    refine Eventually.of_forall fun k hk => Finset.sum_eq_zero fun i _ => ?_
    have hz : u k i = 0 := by
      by_contra hne
      apply hk
      exact mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
        (fun j => (hBox.support k i hne j).2))
    simp [hz]
  have hDiag : (sectorInner u u).re ≤ W*D^2 := by
    rw [sectorInner_diag_re, ← setIntegral_eq_integral_of_ae_compl_eq_zero hOutside]
    calc
      _ ≤ ∫ _ in B, N * D^2 ∂volume := by
        apply integral_mono_ae hInt.integrableOn (integrableOn_const measure_closedBall_lt_top.ne)
        refine Eventually.of_forall fun k => ?_
        calc
          _ ≤ ∑ _i : Spins m, D^2 := Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hBox.size k i) 2
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
      _ = _ := by rw [setIntegral_const, smul_eq_mul]; unfold W; ring
  exact (Real.sqrt_le_sqrt hDiag).trans_eq (by
    rw [Real.sqrt_mul hW, Real.sqrt_sq hD])

private theorem lateFlightTime_below {n m : ℕ} {a b δ η D : ℝ} {u : ℝ → Sector m}
    (h : LateTreeFlight n a b δ η u D) (hm : m < n) (ha : 0 < a) (hη : 0 ≤ η)
    (t : ℝ) (ht : 1 ≤ |t| * η^6) :
    ∃ e : Sector m, LateTreeBox e δ (D*η) ∧ u t =ᵐ[volume] e := by
  induction h with
  | @mode ρ v D hD _ hb =>
    refine ⟨0, ⟨fun _ _ => by simpa using mul_nonneg hD hη, fun _ _ hne => (hne rfl).elim⟩, ?_⟩
    apply Eventually.of_forall
    intro k
    funext i
    have hz : v k i = 0 := by
      by_contra hne
      have hc := Fintype.card_le_of_surjective ρ (hb.onto ha hne)
      simp only [Fintype.card_fin] at hc
      exact hm.not_ge hc
    simp only [lateGroupMode, hz, mul_zero, Pi.zero_apply]
  | @error v D _ _ _ he => exact ⟨v t, he t ht, EventuallyEq.rfl⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨e₁, h₁, he₁⟩ := ih₁
    obtain ⟨e₂, h₂, he₂⟩ := ih₂
    refine ⟨e₁+e₂, ?_, he₁.add he₂⟩
    rw [add_mul]
    refine ⟨fun k i => (norm_add_le _ _).trans (add_le_add (h₁.size k i) (h₂.size k i)), ?_⟩
    intro k i hne
    by_cases hz : e₁ k i = 0
    · exact h₂.support k i (by simpa only [Pi.add_apply, hz, zero_add] using hne)
    · exact h₁.support k i hz
  | congr _ he ih =>
    obtain ⟨e, hE, he'⟩ := ih
    exact ⟨e, hE, (he t).symm.trans he'⟩
  | mono _ hle ih =>
    obtain ⟨e, hE, he⟩ := ih
    exact ⟨e, hE.mono le_rfl (mul_le_mul_of_nonneg_right hle hη), he⟩

private theorem lateFlightTime_cancel (hbar t E : ℝ) :
    forward hbar (-t) E * forward hbar t E = 1 := by
  unfold forward
  rw [← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- A common undated representative cancels between the freely inverted
waves at equal occupation. At smaller occupation only the error remains. -/
theorem late_flight_time {c : Constants} {x : Realized c} {S : Sectors x.H}
    (hF : x.F = S.fock c.hbar) (n m : ℕ) (hm : m ≤ n) :
    ∃ C ≥ (0 : ℝ), ∀ {a b δ η D : ℝ} {v : ℝ → x.H.E},
      LateTreeFlight n a b δ η (fun t => S.wave m (v t)) D →
      0 < a → 0 ≤ η → ∀ t s, 1 ≤ |t| * η^6 → 1 ≤ |s| * η^6 →
      let z := fun t => x.F.free (-t) (orderedCount S m (v t))
      ‖z t - z s‖ ≤ C*D*η ∧ (m < n → ‖z t‖ ≤ C*D*η) := by
  obtain ⟨A, hA, hBoxNorm⟩ := late_flight_box_norm m
  refine ⟨2*A, by positivity, ?_⟩
  intro a b δ η D v h ha hη t s ht hs z
  have hD := h.nonneg
  have hSize {w : x.H.E} {f : Sector m} {B : ℝ} (hB : 0 ≤ B)
      (hOther : ∀ j, j ≠ m → S.wave j w =ᵐ[volume] 0)
      (hRep : S.wave m w =ᵐ[volume] f) (hf : LateTreeBox f δ B) : ‖w‖ ≤ A*B := by
    have hSq : ‖w‖^2 = (sectorInner (S.wave m w) (S.wave m w)).re := by
      have hSum := fock_sector_diagonal_hasSum (S.fock c.hbar) w
      apply hSum.unique
      apply hasSum_single m
      intro j hj
      change (sectorInner (S.wave j w) (S.wave j w)).re = 0
      rw [Boson.sectorInner_congr (hOther j hj) (hOther j hj)]
      simp [sectorInner]
    have hL2 (i : Spins m) : MemLp (fun k => f k i) 2 volume :=
      ((S.valid m w).1 i).ae_eq (hRep.mono fun _ hk => congrFun hk i)
    have he : ‖w‖ = normSector f := by
      unfold normSector
      rw [← Boson.sectorInner_congr hRep hRep, ← hSq, Real.sqrt_sq (norm_nonneg _)]
    rw [he]
    exact hBoxNorm hB hf hL2
  have hExtract : ∃ u : Sector m, (m < n → u = 0) ∧
      ∀ τ, 1 ≤ |τ| * η^6 → ∃ e : Sector m, LateTreeBox e δ (D*η) ∧
        S.wave m (v τ) =ᵐ[volume] fun k i =>
          forward c.hbar τ (freeTotal c.hbar k).1 * u k i + e k i := by
    rcases lt_or_eq_of_le hm with hl | rfl
    · refine ⟨0, fun _ => rfl, fun τ hτ => ?_⟩
      obtain ⟨e, hE, he⟩ := lateFlightTime_below h hl ha hη τ hτ
      exact ⟨e, hE, by simpa only [Pi.zero_apply, mul_zero, zero_add] using he⟩
    · obtain ⟨u, _, _, hu⟩ := h.free c ha hη
      refine ⟨u, fun hn => (lt_irrefl _ hn).elim, fun τ hτ => ?_⟩
      obtain ⟨e, hE, _, he⟩ := hu τ (Or.inl hτ)
      exact ⟨e, hE, he⟩
  obtain ⟨u, hVac, hExtract⟩ := hExtract
  have hFree (j : ℕ) (τ : ℝ) : ∀ᵐ k ∂volume, S.wave j (z τ) k =
      forward c.hbar (-τ) (freeTotal c.hbar k).1 • S.wave j (orderedCount S m (v τ)) k := by
    dsimp only [z]
    rw [← show x.F.wave = S.wave from by rw [hF]; rfl, Fock.free]
    exact fock_energy_bounded_wave x.F (forwardBB c.hbar (-τ)) j _
  have hOther (τ : ℝ) (j : ℕ) (hj : j ≠ m) : S.wave j (z τ) =ᵐ[volume] 0 := by
    filter_upwards [hFree j τ, orderedCount_wave_other S hj (v τ)] with k hk hz
    simp only [hk, hz, Pi.zero_apply, smul_zero]
  have hRot (τ : ℝ) (hτ : 1 ≤ |τ| * η^6) : ∃ e : Sector m, LateTreeBox e δ (D*η) ∧
      S.wave m (z τ) =ᵐ[volume] u + e := by
    obtain ⟨e, hE, he⟩ := hExtract τ hτ
    let R (k : Shell m) := forward c.hbar (-τ) (freeTotal c.hbar k).1
    have hR (k : Shell m) : ‖R k‖ = 1 := by
      dsimp only [R]
      rw [forwardWave, waveNorm]
    refine ⟨fun k i => R k * e k i, ⟨?_, ?_⟩, ?_⟩
    · intro k i
      rw [norm_mul, hR, one_mul]
      exact hE.size k i
    · intro k i hne
      exact hE.support k i (right_ne_zero_of_mul hne)
    · filter_upwards [hFree m τ, orderedCount_wave_same S m (v τ), he] with k hk hc hEq
      funext i
      simp only [hk, hc, hEq, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
        ← mul_assoc, lateFlightTime_cancel, one_mul, R]
  obtain ⟨e₁, hE₁, he₁⟩ := hRot t ht
  obtain ⟨e₂, hE₂, he₂⟩ := hRot s hs
  have hSub (j : ℕ) : S.wave j (z t-z s) =ᵐ[volume] S.wave j (z t) - S.wave j (z s) :=
    fock_wave_sub (S.fock c.hbar) j _ _
  constructor
  · have hDiff : S.wave m (z t-z s) =ᵐ[volume] e₁-e₂ := by
      refine (hSub m).trans ?_
      filter_upwards [he₁, he₂] with k hk₁ hk₂
      funext i
      simp only [Pi.sub_apply, hk₁, hk₂, Pi.add_apply]
      ring
    have hBox : LateTreeBox (e₁-e₂) δ (D*η+D*η) := by
      refine ⟨fun k i => (norm_sub_le _ _).trans (add_le_add (hE₁.size k i) (hE₂.size k i)), ?_⟩
      intro k i hne
      by_cases hz : e₁ k i = 0
      · exact hE₂.support k i (fun he => hne (by simp only [Pi.sub_apply, hz, he, sub_zero]))
      · exact hE₁.support k i hz
    have hNorm := hSize (add_nonneg (mul_nonneg hD hη) (mul_nonneg hD hη))
      (fun j hj => (hSub j).trans (by
        simpa only [sub_zero] using ((hOther t j hj).sub (hOther s j hj)))) hDiff hBox
    exact hNorm.trans_eq (by ring)
  · intro hlt
    have hRep : S.wave m (z t) =ᵐ[volume] e₁ := by
      simpa only [hVac hlt, zero_add] using he₁
    exact (hSize (mul_nonneg hD hη) (hOther t) hRep hE₁).trans
      (by nlinarith only [mul_nonneg hA (mul_nonneg hD hη)])

end QG.Scalar.Scattering
