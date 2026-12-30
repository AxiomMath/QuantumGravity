import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateSector
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateFockMarker
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateShiftedReads

/-! The weighted, ordered sector has the primary-last frozen row factorization. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct

namespace QG.Scalar.Binding.PrivateSectorRow

open MovingBlockSymmetrization (orderedCoefficient)
open private appendBlocks appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private appendShellEquiv appendShell_preserving from QG.Scalar.Laboratory.Controls.LabFrameInsertion
open private momentum_append from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow

variable {b : Radius} {p : Body.Calibration b} {c : Constants}

private theorem cast_sector_apply {m n : ℕ} (e : m = n) (u : Sector m)
    (k : Shell n) (σ : Spins n) :
    (e ▸ u : Sector n) k σ = u (k ∘ Fin.cast e) (σ ∘ Fin.cast e) := by
  cases e
  rfl

private theorem append_reassoc {α : Type*} {t h m : ℕ}
    (x : Fin t → α) (y : Fin h → α) (w : Fin m → α) (z : Fin 3 → α) :
    Fin.append (Fin.append x (Fin.append y w)) z ∘ Fin.cast (PrivateSector.size t h m) =
      Fin.append x (Fin.append y (Fin.append w z)) := by
  rw [Fin.append_assoc x (Fin.append y w) z, Fin.append_assoc y w z, Fin.append_cast_right]
  rfl

private theorem coefficient_append {t h m : ℕ}
    (g : Shell t × Shell h × Shell m → Spins t → Spins m → ℂ)
    (x : Shell t) (y : Shell h) (w : Shell m) (σt : Spins t) (σh : Spins h) (σw : Spins m) :
    orderedCoefficient g (Fin.append x (Fin.append y w)) (Fin.append σt (Fin.append σh σw)) =
      if σh = (fun _ => sc) then g (x, y, w) σt σw else 0 := by
  change orderedCoefficient g (appendBlocks t h m (x, y, w))
    (appendBlocks t h m (σt, σh, σw)) = _
  simp [orderedCoefficient]

private theorem cast_weighted_append {t h m : ℕ} (A : PrivateSector.Weight t h)
    (u : Sector m) (v : Sector 3) (x : Shell t) (y : Shell h) (w : Shell m) (z : Shell 3)
    (σt : Spins t) (σh : Spins h) (σw : Spins m) (ρ : Spins 3) :
    (PrivateSector.size t h m ▸ PrivateSector.weighted c A (addSlot u v) :
      Sector (t+(h+m)+3))
      (Fin.append (Fin.append x (Fin.append y w)) z)
      (Fin.append (Fin.append σt (Fin.append σh σw)) ρ) =
      if σh = (fun _ => sc) then
        A x σt y (Body.momentum c w + Body.momentum c z) * (u w σw * v z ρ)
      else 0 := by
  rw [cast_sector_apply (PrivateSector.size t h m) (PrivateSector.weighted c A (addSlot u v))
      (Fin.append (Fin.append x (Fin.append y w)) z)
      (Fin.append (Fin.append σt (Fin.append σh σw)) ρ),
    append_reassoc, append_reassoc, PrivateSector.weighted, coefficient_append]
  simp [addSlot, momentum_append]

/-- The primary-last cast exposes the literal shifted-row coefficient. The
weight retains its dependence on the original combined filling and primary momentum. -/
theorem exists_orderedTerm {a : Cell} {t n l first : ℕ} {C τ : ℝ}
    {A : PrivateSector.Weight t a.hardCount} {u : Sector (n+l)}
    (hA : PrivateSector.Allowed c a A)
    (hu : ∀ᵐ k ∂volume, ∀ σ, u k σ ≠ 0 → PrivateMarkedLayout.inner p c a C τ (n := n) l k σ)
    (h10 : 10 ≤ a.scaleIndex) (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (hb : MovingFilling.Bands p a) (hC : 0 ≤ C) (hτ : τ ≤ 1 / 2048)
    (hfloor : 2 + C ≤ a.scale ^ (1 / 10 : ℝ))
    (hn : (n : ℝ) ≤ a.scale ^ 3)
    (hprimary : ∀ y ρ, PrivateFockMarker.wave c true a.scale τ y ρ ≠ 0 →
      ‖Body.momentum c y‖ ≤ a.scale ^ (-1 + τ : ℝ)) :
    ∃ g, (PrivateSector.size t a.hardCount (n+l) ▸
      PrivateSector.weighted c A (addSlot u (PrivateFockMarker.wave c true a.scale τ)) :
        Sector (t+(a.hardCount+(n+l))+3)) =ᵐ[volume]
      MovingShiftedRow.orderedTerm p c a.scale true true Set.univ g := by
  let N := t + (a.hardCount + (n+l))
  let v := PrivateFockMarker.wave c true a.scale τ
  let W : Sector (N+3) := PrivateSector.size t a.hardCount (n+l) ▸
    PrivateSector.weighted c A (addSlot u v)
  let g (q : Space3) : Sector N :=
    orderedCoefficient fun k σ ρ =>
      A k.1 σ k.2.1 (Body.momentum c k.2.2 + q) * u k.2.2 ρ *
        PrivateFockMarker.primaryEnvelope c a.scale τ q
  refine ⟨g, ?_⟩
  have hBoth : ∀ᵐ k : Shell (N+3) ∂volume, ∀ σ,
      let y := k ∘ Fin.natAdd N
      let z := k ∘ Fin.castAdd 3
      let q := Body.momentum c y
      (W k σ = if ∀ i : Fin 3, σ (Fin.natAdd N i) = sc then
        (∏ i, Body.marker a.scale true (frequency c (y i))) * g q z (σ ∘ Fin.castAdd 3)
        else 0) ∧
      (W k σ ≠ 0 → Body.row p c a.scale true true q z (σ ∘ Fin.castAdd 3) ∧
        Body.price p c a.scale true z ∈ Set.univ) := by
    let e := appendShellEquiv N 3
    let er := appendMeasurableEquiv t a.hardCount (n+l)
    let μ := (volume : Measure (Shell t)).prod
      ((volume : Measure (Shell a.hardCount)).prod (volume : Measure (Shell (n+l))))
    have her : MeasurePreserving er μ volume := appendBlocks_preserving t a.hardCount (n+l)
    let P (z : Shell N) : Prop :=
      ∀ ρ, u (er.symm z).2.2 ρ ≠ 0 → PrivateMarkedLayout.inner p c a C τ (n := n) l (er.symm z).2.2 ρ
    have hu' : ∀ᵐ z : Shell N ∂volume, P z := by
      rw [← her.map_eq, er.measurableEmbedding.ae_map_iff]
      simpa only [P, MeasurableEquiv.symm_apply_apply] using
        (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hu) :
          ∀ᵐ z ∂μ,
            ∀ ρ, u z.2.2 ρ ≠ 0 → PrivateMarkedLayout.inner p c a C τ (n := n) l z.2.2 ρ)
    have he : MeasurePreserving e := appendShell_preserving N 3
    rw [← he.map_eq, e.measurableEmbedding.ae_map_iff]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu'] with z hz
    rcases z with ⟨r, y⟩
    obtain ⟨⟨travel, hard, w⟩, rfl⟩ := er.surjective r
    have hw : ∀ ρ, u w ρ ≠ 0 → PrivateMarkedLayout.inner p c a C τ (n := n) l w ρ := by
      simpa only [P, MeasurableEquiv.symm_apply_apply] using hz
    intro σ
    let es := ((appendBlocks (V := Component) t a.hardCount (n+l)).prodCongr
      (Equiv.refl (Spins 3))).trans (Fin.appendEquiv (α := Component) N 3)
    obtain ⟨⟨⟨σt, σh, σw⟩, ρ⟩, rfl⟩ := es.surjective σ
    have hem : e (er (travel, hard, w), y) =
        Fin.append (PrivateShiftedReads.residual travel hard w) y := rfl
    have hes : es ((σt, σh, σw), ρ) = Fin.append (Fin.append σt (Fin.append σh σw)) ρ := rfl
    simp only [hem, hes, Function.comp_def, N, Fin.append_left, Fin.append_right]
    have hW : W (Fin.append (PrivateShiftedReads.residual travel hard w) y)
        (Fin.append (Fin.append σt (Fin.append σh σw)) ρ) =
        if σh = (fun _ => sc) then
          A travel σt hard (Body.momentum c w + Body.momentum c y) * (u w σw * v y ρ)
        else 0 :=
      cast_weighted_append A u v travel hard w y σt σh σw ρ
    have hg : g (Body.momentum c y) (PrivateShiftedReads.residual travel hard w)
        (Fin.append σt (Fin.append σh σw)) =
        if σh = (fun _ => sc) then
          A travel σt hard (Body.momentum c w + Body.momentum c y) * u w σw *
            PrivateFockMarker.primaryEnvelope c a.scale τ (Body.momentum c y)
        else 0 :=
      coefficient_append _ travel hard w σt σh σw
    rw [hW, hg]
    by_cases hhard : σh = (fun _ => sc)
    · simp only [ite_eq_left hhard]
      refine ⟨?_, ?_⟩
      · by_cases hρ : ρ = (fun _ => sc)
        · rw [ite_eq_left (fun i => congrFun hρ i), hρ]
          unfold v
          rw [PrivateFockMarker.primary_factor c hb.scale]
          ring
        · have hwzero : v y ρ = 0 := by
            by_contra h
            exact hρ (PrivateFockMarker.scalar c true a.scale τ y ρ h)
          rw [ite_eq_right (fun h => hρ (funext h)), hwzero, mul_zero, mul_zero]
      · intro hne
        have hinner := hw σw (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
        have hq := hprimary y ρ (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
        obtain ⟨hcell, hleg⟩ := hA travel σt hard (Body.momentum c w + Body.momentum c y)
          (left_ne_zero_of_mul hne)
        have hread := PrivateShiftedReads.ordered_reads h10 hfirst hband hb hC hτ hfloor
          hcell hleg hinner hn hq σt
        rw [hhard]
        exact ⟨hread.row, Set.mem_univ _⟩
    · simp [hhard]
  exact MovingShiftedRow.orderedTerm_of_factor
    (hBoth.mono fun _ hk σ => (hk σ).1)
    (hBoth.mono fun _ hk σ hne => (hk σ).2 hne)


end QG.Scalar.Binding.PrivateSectorRow
