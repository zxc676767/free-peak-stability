import BBWShift
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBW
open Dimension ND Ref HG BAP YH XT BAT BBF NP
variable {n : ℕ} {s c d y t a z : ℝ} {K P W A : Set (Space (n+1))}
    {F : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {f g : Space (n+1) → ℝ}

variable {l : Dual (n+1)} {b : ℕ → ℝ} {β u C : ℝ} {ι : Type*} [Fintype ι] {V : ι → Set (Space (n+1))} {D : ℕ → ℝ} {r : ℕ → ℝ → ℝ}
  {Z : ℕ → Space (n+1)} {L : ℕ → Set (Space (n+1))}
  {G H : ℕ → Space (n+1) → ℝ}


theorem shifted (w : Patch K l) (ht : t=1 ∨ w.q=0) (u d β : ℝ) (x : Space (n+1)) :
    probe w.region K (pull K P u d (u+d*β) x) d t =
    probe (window w.e w.F w.a) (NJ.center K w.q)
      (pull (NJ.center K w.q) P u d (u+d*β) (x+β • w.q)) d t := by
  have eq : t • w.region = (fun y => w.q+y) '' (t • window w.e w.F w.a) := by
    rcases ht with rfl|h
    · simp [Patch.region]
    · simp [Patch.region,h]
  rw [probe,probe,eq,translate,translate,recenter]

theorem scale (hD : Tendsto D atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 β)) (u : ℝ) :
    Tendsto (fun j => u+D j*b j) atTop (𝓝 u) := by
  simpa only [zero_mul,add_zero] using (hD.mul hb).const_add u

set_option maxHeartbeats 500000 in
theorem projected (w : Patch K l) (hk : PR.Solid K) (hp : PR.Solid P)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 β))
    (hZ : Tendsto Z atTop (𝓝 x)) (hu : 0<u) (ht : t∈Ioc (0:ℝ) 1) (h : t=1 ∨ w.q=0) :
    Tendsto (fun j => probe w.region K (pull K P u (D j) (u+D j*b j) (Z j)) (D j) t)
      atTop (𝓝 (volume.real w.F/w.z*(supVal P l-l x-β*supVal K l)*u⁻¹*t^n)) := by
  obtain ⟨p,hp₀,he,hh⟩ := sup_bound hp l
  have he' : ∀ y∈P, (w.e y).1 ≤ (w.e p).1 := by
    intro y hy
    rw [w.he,w.he]
    exact hh y hy
  have hz : Tendsto (fun j => Z j+b j • w.q) atTop (𝓝 (x+β • w.q)) :=
    hZ.add (hb.smul tendsto_const_nhds)
  have hr := model_probe w.hj w.hz w.hF w.hv w.h0 w.ha (OP.center_body hk w.q).compact
    (half w) w.zone hp.compact hp₀ he' hd hD hz hu (scale hD hb u) ht
  simp_rw [shifted w h]
  rw [signedArea,w.he,w.he,map_add,map_smul,smul_eq_mul,w.support hk,← he,← sub_sub] at hr
  exact hr

theorem anchor (w : Patch K l) (h : w.q=0) :
    Convex ℝ w.region ∧ 0∈w.region ∧ Flat w.region K := by
  have he : w.region=window w.e w.F w.a := by simp [Patch.region,h]
  rw [he]
  have hh := (window_props w.hF w.hv w.h0 w.ha w.e).2
  refine ⟨hh.1,hh.2,window_flat w.hv w.h0 w.ha ?_⟩
  intro y hy
  have h' : y∈NJ.center K w.q ↔ (w.e y).1≤0 := ⟨half w y, interior_subset (w.zone hy)⟩
  simpa [NJ.center,h] using h'

end Planar.BBW
