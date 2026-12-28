import QEMotion
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {r s y z : ℝ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R₀ : ℕ → Trial m} {F : Dir (m+2) → ℝ}

theorem sep_limit (s : ℝ) (hy : 0<y) (hyz : y<z) (hl : Tendsto l atTop (𝓝 0)) :
    Tendsto (fun j => separation s (l j) y z) atTop (𝓝 (1/T s y-1/T s z)) := by
  have ha := T_pos s hy
  have hb := T_pos s (hy.trans hyz)
  have h := hl.const_mul 2
  rw [mul_zero] at h
  have ha' := h.const_add (T s y)
  have hb' := h.const_add (T s z)
  rw [add_zero] at ha' hb'
  rw [show 1/T s y-1/T s z=(T s z-T s y)/(T s y*T s z) by field_simp]
  exact tendsto_const_nhds.div (ha'.mul hb') (mul_pos ha hb).ne'

theorem sep_pos (s : ℝ) (hy : 0<y) (hyz : y<z) {u : ℝ} (hu : 0<u) :
    0<separation s u y z :=
  div_pos (sub_pos.mpr (T_strict s hyz)) (mul_pos
    (add_pos (T_pos s hy) (by positivity)) (add_pos (T_pos s (hy.trans hyz)) (by positivity)))

open PC

theorem pair_limit (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2)))
    (hr : Recovery Y 0 2 F E d R₀) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (hG : ∀ j, ∀ y≥0, level (G (p j)) y=T s y • OQ.mid (R₀ (p j)).A (R₀ (p j)).B +
      l (p j) • ((2:ℝ) • (R₀ (p j)).B))
    (hy : 0<y) (hyz : y<z) :
    let C := fun (t : ℝ) j => sectionAt s (l (p j)) t (G (p j))
    let D := fun j => l (p j)*separation s (l (p j)) y z*d (p j)
    QC.Motion Y (C y) (C z) D F := by
  let C : ℝ → ℕ → Set (Space (m+2)) :=
    fun t j => sectionAt s (l (p j)) t (G (p j))
  let U := fun j => (R₀ (p j)).A
  let H := fun j => (R₀ (p j)).B
  let D := fun j => l (p j)*separation s (l (p j)) y z*d (p j)
  have hD (j) : 0<D j := mul_pos (mul_pos (hl _) (sep_pos s hy hyz (hl _))) (hd _)
  have hD' : Tendsto D atTop (𝓝 0) := by
    have hw := ((hl'.comp hp).mul ((sep_limit s hy hyz hl').comp hp)).mul (hd'.comp hp)
    rw [zero_mul,zero_mul] at hw
    exact hw
  have ha' : Near Y U := (show Tendsto _ _ _ from hr.nearA).comp hp
  have hb' : Near Y H := (show Tendsto _ _ _ from hr.nearB).comp hp
  have hc (t : ℝ) (ht : 0<t) : (∀ j, PR.Solid (C t j)) ∧ Near Y (C t) ∧
      Tendsto (fun j => error 2 (C t j) (C z j) (C y j) 0 (D j) F) atTop (𝓝 0) := by
    let v := fun j => phase s (l (p j)) t
    have hv (j) : v j∈Ioo (0:ℝ) 1 := phase_in s (hl _) ht
    have hv' (j) := Ioo_subset_Icc_self (hv j)
    have hU (j) : PR.Solid (U j) := (R₀ _).G.H.left
    have hH (j) : PR.Solid (H j) := (R₀ _).G.H.right
    have hh : C t=fun j => ON.segment (U j) (H j) (v j) :=
      funext fun j => sections (R₀ _) (hl _) (hG j) ht
    rw [hh]
    refine ⟨fun j => OQ.stable (hU j) (hH j) (hv' j),
      ha'.interval hb' hk hU hH hv',?_⟩
    have hm := uniform_parameters (W:=fun j x =>
      error 2 (ON.segment (R₀ j).A (R₀ j).B x) (R₀ j).A (R₀ j).B 0 (d j) F)
      hr.trace hp hv
    exact hm.congr' (Eventually.of_forall fun j =>
      (two_error (R₀ (p j)) (hl _) (hG j) hy hyz _ _).symm)
  obtain ⟨hU,hU',hT⟩ := hc y hy
  obtain ⟨hH,hH',hT'⟩ := hc z (hy.trans hyz)

  have hM : QC.Motion Y (C y) (C z) D F :=
    ⟨by omega,hk,hz,hU,hH,hU',hH',hD,hD',hf,hT,hT'⟩
  exact hM

end Planar.XU
