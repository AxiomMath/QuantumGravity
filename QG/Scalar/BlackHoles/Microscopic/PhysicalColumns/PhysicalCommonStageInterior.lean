import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalScheduledStoredInterior
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedBodyWidth
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryInteriorSlice

/-! The same hard and stored factors for both canonical position graphs. -/

noncomputable section
open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalCommonStageInterior

open PhysicalStationaryOpening (RoundedContact StageDesign roundedCutoffExponent)
open PhysicalSelectedBodyWidth (width width_gt_ports opening_bounds)
open PhysicalInstalledStoredInterior (Stage exists_hard_with_live_interior)
open PhysicalInstalledStoredFrame (exists_family)
open PhysicalStationaryInteriorSlice (bodyInterior)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}

/-- At the width of the actual fixed design and filling shell, choose one
physical hard family before any opening or requested graph order. The graph
uses the stored frame and the filling read in the realized `Stage`. -/
structure Fixed (B : QG.Canonical.BH.System w f J F) (p : Body.Calibration b)
    (τ : ℝ) (k : ℕ) (D : StageDesign) (rate shellCount ext : ℝ) (bd : ℕ → ℝ) where
  hard : ℝ → x.H.E
  hard_physical : ∀ m > 0, BodyPlacement.Hard x b m τ (width k D shellCount) (hard m)
  interior : ∀ σ > (0:ℝ), ∀ q > (0:ℝ), ∀ l : ℕ, ∀ᶠ j in atTop,
    ∀ s : Live B, s.val.1 = j → ∀ m,
      σ*r j ≤ mass s.val m → threshold s.val < mass s.val m → mass s.val m ≤ 2*s.val.2.1 →
      ∀ (P : QG.Canonical.BH.IdleLaw.Opening B s.val)
        (U : Stage p P τ (width k D shellCount) rate shellCount ext bd hard),
        U.assembly.install.interior m (dagger b.b*mass s.val m) (r j^(1/4:ℝ)) (r j^(-q)) l

/-- The hard family comes from the uniform ordinary eight-scalar shell
construction at the selected width. -/
theorem exists_fixed (p : Body.Calibration b) (k : ℕ) (D : StageDesign)
    {τ rate shellCount ext : ℝ} {bd : ℕ → ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hCount : 0 ≤ shellCount)
    (hExt : 0 < ext) (hInside : ext < dagger b.b) :
    Nonempty (Fixed B p τ k D rate shellCount ext bd) := by
  have hC : 0 < width k D shellCount :=
    (by norm_num : (0:ℝ) < 392).trans (width_gt_ports k D shellCount)
  obtain ⟨hard, hPhysical, hInterior⟩ :=
    exists_hard_with_live_interior (B := B) p (rate := rate) (bd := bd) hτ hτ' hC hCount hExt hInside
  exact ⟨⟨hard, hPhysical, hInterior⟩⟩

/-- Choose the normalized six- and seven-scalar columns on the exact
rounded opening. Both strict envelope margins follow from its actual ports
and mesh, and the family precedes every decay request. -/
theorem exists_stored_on_opening (A : PhysicalStationaryOpening.Family B)
    {s : Live B} {L : LivePartnerLayout B.clock.s s.val} {τ : ℝ} {k : ℕ} {D : StageDesign}
    (E : RoundedContact B s L k D) (hE : A.atKey s = E.inputs) (shellCount : ℝ) :
    Nonempty (PhysicalInstalledStoredFrame.Family (A.table.atKey s) τ (width k D shellCount)) := by
  obtain ⟨hPorts, hMesh, _⟩ := opening_bounds A E hE shellCount
  exact exists_family hPorts hMesh

variable {τ rate shellCount ext : ℝ} {k : ℕ} {D : StageDesign} {bd : ℕ → ℝ}

/-- Both original graphs hold on the same assembled axes at each fixed
stage. The ordinary graph is the fixed stored slice of the full one. -/
theorem Fixed.both (V : Fixed B p τ k D rate shellCount ext bd) :
    ∀ σ > (0:ℝ), ∀ q > (0:ℝ), ∀ l : ℕ, ∀ᶠ j in atTop,
      ∀ s : Live B, s.val.1 = j → ∀ m,
        σ*r j ≤ mass s.val m → threshold s.val < mass s.val m → mass s.val m ≤ 2*s.val.2.1 →
        ∀ (P : QG.Canonical.BH.IdleLaw.Opening B s.val)
          (U : Stage p P τ (width k D shellCount) rate shellCount ext bd V.hard),
          BodyPlacement.InteriorGraph x (U.bodies.axis m)
            (dagger b.b*mass s.val m) (r j^(1/4:ℝ)) (r j^(-q)) l ∧
          U.assembly.install.interior m (dagger b.b*mass s.val m) (r j^(1/4:ℝ)) (r j^(-q)) l := by
  intro σ hσ q hq l
  filter_upwards [V.interior σ hσ q hq l] with j hj s hs m hm ht hTop P U
  have h := hj s hs m hm ht hTop P U
  exact ⟨bodyInterior U.assembly.install h, h⟩

/-- The same dyad cutoff carries the width, physical geometry and graph
readiness for one chosen hard family. -/
def Fixed.Ready (V : Fixed B p τ k D rate shellCount ext bd) (j : ℕ) : Prop :=
  PhysicalSelectedBodyWidth.Ready B τ k D shellCount j ∧
    PhysicalScheduledStoredInterior.Ready B p τ (width k D shellCount) rate shellCount ext bd V.hard k j

theorem Fixed.eventually_ready (V : Fixed B p τ k D rate shellCount ext bd)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) : ∀ᶠ j in atTop, V.Ready j := by
  have hτ₁ : τ ≤ 1 := hτ'.trans (by norm_num)
  have hσ : 0 < roundedCutoffExponent k := by unfold roundedCutoffExponent; positivity
  exact (PhysicalSelectedBodyWidth.eventually_ready (B := B) p hτ hτ₁ k D shellCount).and
    (V.interior (roundedCutoffExponent k) hσ ((k:ℝ)+1) (by positivity) k)

/-- A retained ready dyad pays both fixed-stage graph tests at a live
mass in the original window of the selected opening. -/
theorem Fixed.both_at_ready (V : Fixed B p τ k D rate shellCount ext bd) {j : ℕ}
    (h : V.Ready j) {s : Live B} (hs : s.val.1 = j) {m : ℕ}
    (hm : roundedCutoffExponent k * r j ≤ mass s.val m)
    (ht : threshold s.val < mass s.val m) (hTop : mass s.val m ≤ 2*s.val.2.1)
    {P : QG.Canonical.BH.IdleLaw.Opening B s.val}
    (U : Stage p P τ (width k D shellCount) rate shellCount ext bd V.hard) :
    BodyPlacement.InteriorGraph x (U.bodies.axis m) (dagger b.b*mass s.val m)
      (r j^(1/4:ℝ)) (r j^(-((k:ℝ)+1))) k ∧
    U.assembly.install.interior m (dagger b.b*mass s.val m) (r j^(1/4:ℝ)) (r j^(-((k:ℝ)+1))) k := by
  have hg := h.2 s hs m hm ht hTop P U
  exact ⟨bodyInterior U.assembly.install hg, hg⟩

/-- On the selected cofinal stages, identify the high partner axes of the
actual feed with those of the same assembly. The partner's canonical
fixed slice is already the base body axis of that feed. -/
theorem feed_interiors {τ : ℝ} {stage : ℕ → ℕ} {D : ℕ → StageDesign}
    {rate shellCount ext : ℕ → ℝ} {bd : ℕ → ℕ → ℝ}
    {P : ∀ s : Live B, QG.Canonical.BH.IdleLaw.Opening B s.val}
    (V : ∀ k, Fixed B p τ k (D k) (rate k) (shellCount k) (ext k) (bd k))
    (G : ∀ s : Live B, Feed p (P s)) (hStage : Tendsto stage atTop atTop)
    (hReady : ∀ᶠ j in atTop, (V (stage j)).Ready j)
    (hInstalled : ∀ᶠ j in atTop, ∀ s : Live B, s.val.1 = j →
      ∃ U : Stage p (P s) τ (width (stage j) (D (stage j)) (shellCount (stage j)))
          (rate (stage j)) (shellCount (stage j)) (ext (stage j)) (bd (stage j)) (V (stage j)).hard,
        ∀ m, threshold s.val < mass s.val m → (G s).partner.axis m = U.assembly.install.axis m) :
    ∀ σ > (0:ℝ), ∀ q > (0:ℝ), ∀ l : ℕ, ∀ᶠ j in atTop,
      ∀ s : Live B, s.val.1 = j → ∀ m,
        σ*r j ≤ mass s.val m → threshold s.val < mass s.val m → mass s.val m ≤ 2*s.val.2.1 →
        BodyPlacement.InteriorGraph x ((G s).bodies.axis m)
          (dagger b.b*mass s.val m) (r j^(1/4:ℝ)) (r j^(-q)) l ∧
        (G s).partner.interior m (dagger b.b*mass s.val m) (r j^(1/4:ℝ)) (r j^(-q)) l := by
  intro σ hσ q hq l
  have hStored := PhysicalScheduledStoredInterior.storedInterior_of_ready
    (C := fun k => width k (D k) (shellCount k)) (hard := fun k => (V k).hard)
    G hStage (hReady.mono fun _ h => h.2) hInstalled σ hσ q hq l
  filter_upwards [hStored] with j hj s hs m hm ht hTop
  have h := hj s hs m hm ht hTop
  exact ⟨bodyInterior (G s).partner h, h⟩

end QG.Scalar.Microscopic.PhysicalCommonStageInterior
