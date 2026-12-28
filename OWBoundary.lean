import OWTail
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OW
open Dimension ND NP NJ OQ OR OP LU JGTV LK LT JS Ref
variable {n : ℕ} {s u v y l p q t α β : ℝ}
  {f : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {A B C : Set (Space n)}

variable {m : ℕ} {X : Set (Space (m+2))} {E : ℝ}
  {F : ℕ → Space (m+2) → ℝ} {g : Dir (m+2) → ℝ}
  {M : ℕ → Set (Space (m+2))} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {o w w' : ℕ → Space (m+2)} {z : Space (m+2)}

def Budget (s u v : ℝ) (F : ℕ → Space (m+2) → ℝ) (E : ℝ) :=
  OT.constant s u v*E≤1 ∧
  Tendsto (fun j => (∫ y in Ioi (0:ℝ), |bills s u v (F j) y-OT.sharpWeight m s u v y*E|)+
    offsetCost s u v (F j)) atTop (𝓝 (1-OT.constant s u v*E)) ∧
  (OT.constant s u v*E=1 ↔
      Tendsto (fun j => ∫ y in Ioi (0:ℝ), |bills s u v (F j) y-OT.sharpWeight m s u v y*E|)
        atTop (𝓝 0) ∧ Tendsto (fun j => offsetCost s u v (F j)) atTop (𝓝 0))

theorem boundary (hcl : Closure (m+2)) (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned X
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      M (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : Moving X 0 2 g E) (hE' : 0≤E) :
    Budget s u v F E := by
  have h₁ := sub_pos.mpr (T_strict s h.hi)
  have h₂ := h.lo.trans h.hi
  have hl : ∀ y>0, Lower (fun j => bills s u v (F j) y) (OT.sharpWeight m s u v y*E) := by
    intro y hy
    refine OT.all_bills (o:=o) (w:=w) (z:=z) hs h hf he hal
      ((finite_iff hal.body (good_two hal.square)).mpr hE) ?_ ?_ hy
    · intro b hb
      have hd := sub_pos.mpr (T_strict s (hb.2.trans h.hi))
      have h₃ : bracket s b v u∈Ioo (0:ℝ) 1 :=
        ⟨div_pos h₁ hd,(div_lt_one hd).mpr (sub_lt_sub_left (T_strict s hb.2) _)⟩
      have h₄ : bracket s b v u*T s b+(1-bracket s b v u)*T s v=T s u := by
        unfold bracket;field_simp;ring
      exact radius (o:=o) (w:=fun j => -w j) (w':=w) (z:=z) hcl hs h hf hb.1 (.inl hb.2)
        h₂ h.lo h₃ h₄ (.inr rfl) (.inl rfl) he hal hE
    intro b hb
    have hd := sub_pos.mpr (T_strict s (h.hi.trans hb))
    let r := (T s v-T s u)/(T s b-T s u)
    have h₃ : r∈Ioo (0:ℝ) 1 :=
      ⟨div_pos h₁ hd,(div_lt_one hd).mpr (sub_lt_sub_right (T_strict s hb) _)⟩
    have h₄ : r*T s b+(1-r)*T s u=T s v := by unfold r;field_simp;ring
    have hh := radius (o:=o) (w:=w) (w':=fun j => -w j) (z:=z) hcl hs h hf
      (h₂.trans hb) (.inr hb) h.lo h₂ h₃ h₄ (.inl rfl) (.inr rfl) he
      (OT.swap hal) (OT.reverse hE)
    simpa only [coeff,add_zero,r] using hh
  have hv := OT.sharp_budget hs h hf hE' hl
  exact ⟨hv.1,hv.2,OT.sharp_saturation hs h hf hE' hl⟩

end Planar.OW
