import PlaneClassify
import PlaneUniform

/-! Explicit gauge functions are equivalent to the two equality profiles.
The classification includes boundary centers without identifying the positive
set with its interior. -/
noncomputable section
open Set
namespace Planar.Geometry

variable {g : Plane → ℝ} {u c r : ℝ}

theorem Shape.gauge_iff (h : Shape g)
    (hu : u ∈ Ico (0:ℝ) 1) (hc : 0 < c) (hb : c*(1-u) ≤ 1) :
    (∀ t ∈ Ioo (0:ℝ) 1, radius g t = 1-c*max (t-u) 0) ↔
    ∃! z, z ∈ closure (positive g) ∧ g = gaugeHeight (closure (positive g)) z u c := by
  constructor
  · intro he
    obtain ⟨z,⟨hz,hz'⟩,hun⟩ := h.classify hu hc hb he
    exact ⟨z,⟨hz,(gaugeHeight_iff h h.body hz hu hc hb).mpr hz'⟩,
      fun y hy => hun y ⟨hy.1,(gaugeHeight_iff h h.body hy.1 hu hc hb).mp hy.2⟩⟩
  · rintro ⟨z,⟨hz,he⟩,_⟩ t ht
    have hr := (gaugeHeight_shape h.body hz hu hc hb).2.2 t ⟨ht.1.le,ht.2.le⟩
    exact (congrArg (fun f => radius f t) he).trans hr

theorem Shape.cone_iff (h : Shape g) (hr : r ∈ Ico (0:ℝ) 1) :
    (∀ t ∈ Ioo (0:ℝ) 1, radius g t = 1-(1-r)*t) ↔
    ∃! z, z ∈ closure (positive g) ∧ g = gaugeCone (closure (positive g)) z r := by
  constructor
  · intro he
    obtain ⟨z,⟨hz,hz'⟩,hun⟩ := h.classify_affine hr he
    exact ⟨z,⟨hz,(gaugeCone_iff h h.body hz hr).mpr hz'⟩,
      fun y hy => hun y ⟨hy.1,(gaugeCone_iff h h.body hy.1 hr).mp hy.2⟩⟩
  · rintro ⟨z,⟨hz,he⟩,_⟩ t ht
    have hd := (gaugeCone_shape h.body hz hr).2.2.1 t ⟨ht.1.le,ht.2.le⟩
    exact (congrArg (fun f => radius f t) he).trans hd

end Planar.Geometry

