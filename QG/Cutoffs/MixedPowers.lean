import QG.Cutoffs.PowerFamilies

/-! Uniform control through every suffix on compact tests. The input
may vary jointly with the cutoff, test and auxiliary parameter. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Construction Oscillator Spectral

variable {c : Constants} {p : Plan c} {a : Site} {n : ℕ} {Ω : Type}

theorem evenTail (a : Site) (b : Series) : ∀ᶠ m in degreeTail a b, Even m.1 :=
  degreeEventually.mpr ⟨0,fun _ _ h _ _ => h⟩

theorem PowerControl.mixedPowers {ι : Type} {l : Filter ι} {H : Hilbert}
    {g s : ℕ} {hbar : ℝ} {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}
    {D : ι → Dynamics H hbar} {B : ι → Resolution g s} {d : ι → Occupation (g+s) → ℝ}
    (P : PowerControl l hh U B D d)
    {X : ι → Ω → Values H} {v : ι → Ω → H.E}
    {K : Set (Sample n)} {z : Ω → Sample n}
    (hK : IsCompact K) (hz : ∀ t, z t ∈ K)
    (hr : ∀ᶠ m in l, ∀ t, Runs (D m) (X m t) (v m t))
    (hv : BoundedPowers l (profileSpectrum hh U d) v) (u : Mixed n) :
    BoundedPowers l (profileSpectrum hh U d) (fun m t => X m t n u (z t)) := by
  induction u with
  | nil =>
    intro k
    obtain ⟨C,hC,hc⟩ := hv k
    refine ⟨C,hC,?_⟩
    filter_upwards [hr,hc] with m hm hi t
    rw [(hm t).start]
    exact hi t
  | cons b u ih =>
    have he := P.powerEquiv.mp ih
    cases b with
    | energy =>
      apply P.powerEquiv.mpr
      intro k
      obtain ⟨M,hM,hm⟩ := he (k+1)
      refine ⟨M+M,add_nonneg hM hM,?_⟩
      filter_upwards [hr,hm] with m h hbound t
      obtain ⟨y,hy,hy'⟩ := hbound t
      obtain ⟨x,hx,hx'⟩ := (energy_succ (D m).positive k _ _).mp hy
      obtain ⟨w,hw,hw'⟩ := energy_mono (D m).positive (Nat.le_succ k) hy
      have hg := graph_sub hx' hw
      rw [add_sub_cancel_left,graphUnique hx ((h t).step _ .energy u (z t))] at hg
      exact ⟨_,hg,(norm_sub_le _ _).trans (add_le_add hy' (hw'.trans hy'))⟩
    | heat i =>
      apply P.powerEquiv.mpr
      intro k
      obtain ⟨M,hM,hm⟩ := he k
      refine ⟨M,hM,?_⟩
      filter_upwards [hr,hm] with m h hbound t
      obtain ⟨y,hy,hy'⟩ := hbound t
      rw [(h t).heat]
      obtain ⟨ht,ht'⟩ := flightPower (D := (D m)) hy
        ((z t).1 i).2.2 ((z t).2 i)
      exact ⟨_,ht,ht'.trans hy'⟩
    | disp i =>
      exact P.displacementPowers hK hz (f := fun z => labelAt z i)
        (by unfold labelAt; fun_prop) (hr.mono fun _ h t => (h t).disp i u (z t)) ih
    | gen i =>
      exact P.fieldPowers hK hz (f := fun z => labelAt z i)
        (by unfold labelAt; fun_prop) (hr.mono fun _ h t => (h t).step _ (.gen i) u (z t)) ih
    | dir i =>
      exact P.fieldPowers hK hz (f := fun z => (z.1 i).2.1) (by fun_prop)
        (hr.mono fun _ h t => (h t).step _ (.dir i) u (z t)) ih

namespace Visits
variable (V : Visits p)

theorem eventualRuns (a : Site) :
    ∀ᶠ m in degreeTail a p.series, Runs (V.walled a m).dyn (V.values a m) :=
  (evenTail a p.series).mono fun m hm => V.runs a m.1 hm m.2

variable (L : Layers p a) {X : ℕ × Wall → Ω → Values (p.H a)}
    {v : ℕ × Wall → Ω → (p.H a).E}
    {K : Set (Sample n)} {z : Ω → Sample n}

theorem mixedPowers (hK : IsCompact K) (hz : ∀ t, z t ∈ K)
    (hr : ∀ᶠ m in degreeTail a p.series, ∀ t, Runs (V.walled a m).dyn (X m t) (v m t))
    (hv : BoundedPowers (degreeTail a p.series) L.scaleAt v) (u : Mixed n) :
    BoundedPowers (degreeTail a p.series) L.scaleAt (fun m t => X m t n u (z t)) :=
  (V.powerControl a L).mixedPowers hK hz hr hv u

theorem groundPowers (u : Mixed n) (hK : IsCompact K) :
    BoundedPowers (degreeTail a p.series) L.scaleAt
      (fun m (z : K) => V.values a m n u z) :=
  V.mixedPowers L (X := fun m _ => V.values a m) hK
    (fun z : K => z.property) ((V.eventualRuns a).mono fun _ h _ => h) (V.vacuumPowers a L) u

end Visits
end QG.Cutoffs
