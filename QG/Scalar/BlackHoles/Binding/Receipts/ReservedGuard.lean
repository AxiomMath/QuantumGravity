import QG.Scalar.BlackHoles.Binding.Receipts.ReservedProduct
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFeedProduct

/-! Shell support of the exact coherent product with the installed reserved letters. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Canonical.BodyPlacement (Supported)
open QG.Scalar.Binding.ReservedRegister QG.Scalar.Fields
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding

open private ordered ordered_valid valid_smul joined join_pairing factorialRoot parts parts_preserving
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFeedProduct
open private exists_singleOccupation from QG.Scalar.Scattering.Radial.Injections
open private vacancyFock_coherent_single_pairing from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry
open private exponential_total from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.TwoWaves
open private insertVector from QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister

set_option maxHeartbeats 600000

variable {c : Constants} {x : Realized c}

private theorem joined_transfer {r s : ℕ} {u : Sector r} {v : Sector s}
    {left right result : ∀ n, Shell n → Spins n → Prop}
    (combine : ∀ {r s} (q : Shell (r+s)) (σ : Spins (r+s)),
      left r (parts r s q).1 (parts r s σ).1 → right s (parts r s q).2 (parts r s σ).2 →
        result (r+s) q σ)
    (permute : ∀ {n} (π : Equiv.Perm (Fin n)) (q : Shell n) (σ : Spins n),
      result n (q ∘ π) (σ ∘ π) → result n q σ)
    (hu : ∀ᵐ q ∂volume, ∀ σ, u q σ ≠ 0 → left r q σ)
    (hv : ∀ᵐ q ∂volume, ∀ σ, v q σ ≠ 0 → right s q σ) :
    ∀ᵐ q ∂volume, ∀ σ, joined u v q σ ≠ 0 → result (r+s) q σ := by
  have hp := (parts_preserving r s).quasiMeasurePreserving
  have ho : ∀ᵐ q ∂volume, ∀ σ, ordered u v q σ ≠ 0 → result (r+s) q σ := by
    filter_upwards [hp.ae (Measure.quasiMeasurePreserving_fst.ae hu),
      hp.ae (Measure.quasiMeasurePreserving_snd.ae hv)] with q hleft hright σ hne
    change u (parts r s q).1 (parts r s σ).1 * v (parts r s q).2 (parts r s σ).2 ≠ 0 at hne
    obtain ⟨hUnonzero, hVnonzero⟩ := mul_ne_zero_iff.mp hne
    exact combine q σ (hleft (parts r s σ).1 hUnonzero) (hright (parts r s σ).2 hVnonzero)
  filter_upwards [ae_all_iff.mpr (fun π : Equiv.Perm (Fin (r+s)) =>
    (shell_perm_preserving π).quasiMeasurePreserving.ae ho)] with q hq σ hne
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (r+s)), ordered u v (q ∘ π) (σ ∘ π) ≠ 0 := by
    by_contra! hz
    exact hne (by simp [joined, symmetrize, hz])
  exact permute π q σ (hq π (σ ∘ π) hπ)

private theorem countCapped_pairing {u : x.H.E} {N : ℕ}
    (hu : Supported x u (fun n _ _ => n ≤ N)) {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec f,u⟫_ℂ =
      ∑ n ∈ Finset.range (N+1), sectorInner (exponentialSector f n) (x.F.wave n u) := by
  apply (x.F.inner (x.F.expVec f) u).unique
  refine (hasSum_sum_of_ne_finset_zero ?_).congr_fun (fun n =>
    sectorInner_congr (x.F.exponential f hf n) EventuallyEq.rfl)
  intro n hn
  have hz : x.F.wave n u =ᵐ[volume] 0 := by
    filter_upwards [hu n] with q hq
    funext σ
    exact not_ne_iff.mp (fun hne => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (hq σ hne))))
  rw [sectorInner_congr EventuallyEq.rfl hz]
  simp [sectorInner]

/-- Count-capped coherent products transfer any test that joins on ordered
slots and is invariant under simultaneous permutations of the physical labels. -/
private theorem coherent_product_support_of_concat {u v y : x.H.E} {N M : ℕ}
    {left right result : ∀ n, Shell n → Spins n → Prop}
    (combine : ∀ {r s} (q : Shell (r+s)) (σ : Spins (r+s)),
      left r (parts r s q).1 (parts r s σ).1 → right s (parts r s q).2 (parts r s σ).2 →
        result (r+s) q σ)
    (permute : ∀ {n} (π : Equiv.Perm (Fin n)) (q : Shell n) (σ : Spins n),
      result n (q ∘ π) (σ ∘ π) → result n q σ)
    (hu : Supported x u (fun n q σ => n ≤ N ∧ left n q σ))
    (hv : Supported x v (fun n q σ => n ≤ M ∧ right n q σ))
    (pairing : ∀ f, Amplitude f → ⟪x.F.expVec f,y⟫_ℂ = ⟪x.F.expVec f,u⟫_ℂ * ⟪x.F.expVec f,v⟫_ℂ) :
    Supported x y (fun n q σ => n ≤ N+M ∧ result n q σ) := by
  have sector (r s : ℕ) : ∃ w : x.H.E,
      Supported x w (fun n q σ => n ≤ N+M ∧ result n q σ) ∧
      ∀ f, Amplitude f → ⟪x.F.expVec f,w⟫_ℂ =
        sectorInner (exponentialSector f r) (x.F.wave r u) *
        sectorInner (exponentialSector f s) (x.F.wave s v) := by
    have hU := x.F.valid r u
    have hV := x.F.valid s v
    have hJ := valid_smul (QG.Scalar.Scattering.ordered_symmetrize (ordered_valid hU hV))
      (factorialRoot (r+s) / (factorialRoot r * factorialRoot s))
    obtain ⟨w, hw, hz⟩ := exists_singleOccupation x hJ
    refine ⟨w, ?_, fun f hf => ?_⟩
    · intro n
      by_cases hn : r+s=n
      · subst n
        have htrans := joined_transfer (r := r) (s := s)
          (left := fun n q σ => n ≤ N ∧ left n q σ)
          (right := fun n q σ => n ≤ M ∧ right n q σ)
          (result := fun n q σ => n ≤ N+M ∧ result n q σ)
          (fun q σ h h' => ⟨Nat.add_le_add h.1 h'.1, combine q σ h.2 h'.2⟩)
          (fun π q σ h => ⟨h.1, permute π q σ h.2⟩) (hu r) (hv s)
        filter_upwards [hw, htrans] with q hq htest σ hne
        exact htest σ (fun he => hne ((congrFun hq σ).trans he))
      · filter_upwards [hz n hn] with q hq σ hne
        exact (hne (congrFun hq σ)).elim
    · rw [vacancyFock_coherent_single_pairing x.F hw (fun n hn => hz n (Ne.symm hn)) f hf]
      exact join_pairing hU hV hf
  choose w hw using sector
  let z := ∑ r ∈ Finset.range (N+1), ∑ s ∈ Finset.range (M+1), w r s
  have hz : Supported x z (fun n q σ => n ≤ N+M ∧ result n q σ) :=
    QG.Scalar.Microscopic.PhysicalOrderedFeedProduct.supported_sum (fun r _ =>
      QG.Scalar.Microscopic.PhysicalOrderedFeedProduct.supported_sum (fun s _ => (hw r s).1))
  have huCount : Supported x u (fun n _ _ => n ≤ N) := fun n => (hu n).mono fun _ h σ hs => (h σ hs).1
  have hvCount : Supported x v (fun n _ _ => n ≤ M) := fun n => (hv n).mono fun _ h σ hs => (h σ hs).1
  have hzy : z = y := by
    apply QG.Recognition.eqByTotal (exponential_total x.F)
    intro f
    rw [pairing f f.property, countCapped_pairing huCount f.property,
      countCapped_pairing hvCount f.property, Finset.sum_mul]
    simp only [z, inner_sum, Finset.mul_sum, (hw _ _).2 _ f.property]
  exact hzy ▸ hz

private theorem sumEnergy_parts (c : Constants) {r s : ℕ} (q : Shell (r+s)) (g : ℝ → ℝ) :
    sumEnergy c q g = sumEnergy c (parts r s q).1 g + sumEnergy c (parts r s q).2 g := by
  unfold sumEnergy
  rw [Fin.sum_univ_add]
  rfl

private theorem sumEnergy_perm (c : Constants) {n : ℕ} (π : Equiv.Perm (Fin n))
    (q : Shell n) (g : ℝ → ℝ) : sumEnergy c (q ∘ π) g = sumEnergy c q g :=
  Equiv.sum_comp π (fun i => g (frequency c (q i)))

private theorem reserved_guard_nonnegative (c : Constants) {n : ℕ} (q : Shell n) :
    0 ≤ Body.energy c q ∧ 0 ≤ Guard.A c q ∧ 0 ≤ Guard.B c q := by
  have hf (i : Fin n) : 0 ≤ frequency c (q i) := by
    unfold frequency Constants.length
    positivity
  have hr (i : Fin n) : 0 ≤ rounded (frequency c (q i)) := rounded_nonneg (hf i)
  unfold Body.energy Guard.A Guard.B sumEnergy
  refine ⟨Finset.sum_nonneg fun i _ => hf i, Finset.sum_nonneg fun i _ => hr i, ?_⟩
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _)
    (add_nonneg zero_le_one (hr i))

variable (x) {H : Harmonics} (a : Body.Reserve H)

/-- A finite sum of the installed register insertions retains all three
lower shell cutoffs and adds the vacuum-or-two-particle letter budgets to
the corresponding upper cutoffs, almost everywhere in the physical shells. -/
theorem reservedInsert_sum_guard_support (j k : ℕ) (hk : k ∈ Body.neighbours j)
    (s : Finset ℕ) (z : ℕ → ℂ) {v : x.H.E} {N : ℕ} {L E LA A LB B : ℝ}
    (hv : Supported x v (fun n q _ => n ≤ N ∧ Body.energy c q ∈ Icc L E ∧
      Guard.A c q ∈ Icc LA A ∧ Guard.B c q ∈ Icc LB B)) :
    Supported x (∑ m ∈ s, z m • (registerMap a x).insert j k m v)
      (fun n q _ => n ≤ N+2 ∧ Body.energy c q ∈ Icc L (E + 2 * a.δ k) ∧
        Guard.A c q ∈ Icc LA (A + 2 * a.δ k) ∧ Guard.B c q ∈ Icc LB (B + 2 * (a.δ k)^2)) := by
  let u := (registerMap a x).Q j v
  let w := ∑ m ∈ s, z m • (↑(insertVector a x j k hk m) : x.H.E)
  let δ := a.δ k
  have hu : Supported x u (fun n q _ => n ≤ N ∧ Body.energy c q ∈ Icc L E ∧
      Guard.A c q ∈ Icc LA A ∧ Guard.B c q ∈ Icc LB B) := by
    intro n
    filter_upwards [vacancy_wave a x j n v, hv n] with q hq ht σ hn
    change x.F.wave n (vacancy a x j v) q σ ≠ 0 at hn
    rw [hq σ] at hn
    split_ifs at hn with h
    · exact ht σ hn
    · exact (hn rfl).elim
  have hw : Supported x w (fun n q _ => n ≤ 2 ∧ Body.energy c q ∈ Icc 0 (2*δ) ∧
      Guard.A c q ∈ Icc 0 (2*δ) ∧ Guard.B c q ∈ Icc 0 (2*δ^2)) := by
    intro n
    filter_upwards [reservedSingletSpan_shell_bounds x a k (reservedInsert_sum_mem_singletSpan x a j k hk s z) n]
      with q hq σ hne
    obtain ⟨hn, huE, huA, huB⟩ := hq σ hne
    obtain ⟨hlE, hlA, hlB⟩ := reserved_guard_nonnegative c q
    exact ⟨hn, ⟨hlE, huE⟩, ⟨hlA, huA⟩, ⟨hlB, huB⟩⟩
  refine coherent_product_support_of_concat ?_ ?_ hu hw
    (fun f hf => reservedInsert_sum_coherent_pairing x a j k hk s z v hf)
  · intro r s q σ hleft hright
    have he : Body.energy c q = Body.energy c (parts r s q).1 + Body.energy c (parts r s q).2 :=
      sumEnergy_parts c q id
    have ha : Guard.A c q = Guard.A c (parts r s q).1 + Guard.A c (parts r s q).2 :=
      sumEnergy_parts c q rounded
    have hb : Guard.B c q = Guard.B c (parts r s q).1 + Guard.B c (parts r s q).2 :=
      sumEnergy_parts c q (fun h => rounded h ^ 2/(1+rounded h))
    rw [he, ha, hb]
    exact ⟨⟨hleft.1.1.trans (le_add_of_nonneg_right hright.1.1), add_le_add hleft.1.2 hright.1.2⟩,
      ⟨hleft.2.1.1.trans (le_add_of_nonneg_right hright.2.1.1), add_le_add hleft.2.1.2 hright.2.1.2⟩,
      ⟨hleft.2.2.1.trans (le_add_of_nonneg_right hright.2.2.1), add_le_add hleft.2.2.2 hright.2.2.2⟩⟩
  · intro n π q σ h
    have he : Body.energy c (q ∘ π) = Body.energy c q := sumEnergy_perm c π q id
    have ha : Guard.A c (q ∘ π) = Guard.A c q := sumEnergy_perm c π q rounded
    have hb : Guard.B c (q ∘ π) = Guard.B c q :=
      sumEnergy_perm c π q (fun t => rounded t ^ 2/(1+rounded t))
    simpa only [he, ha, hb] using h

end QG.Scalar.Binding
