import IKResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAH
open IGH
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L E : ℝ}
  {F : Dir (m+2) → ℝ} {δ d l : ℕ → ℝ}
  {G : ℕ → Space (m+2) → ℝ} {R : ℕ → Trial m}


open JS OP LU OW
variable {u v : ℝ}

theorem explicit_nesting {n : ℕ} {F : ℕ → Space n → ℝ}
    (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s))
    (e : ℕ → Space n ≃L[ℝ] Space n) (o w : ℕ → Space n) (z : Space n) :
    let a := fun j => (Ref.T s u + offsetF s u v (F j))/(Ref.T s v + offsetF s u v (F j))
    let Z := fun j => IBN.anchor (a j) (o j) (w j) z
    Tendsto a atTop (𝓝 (Ref.T s u/Ref.T s v)) ∧
      ∀ᶠ j in atTop, a j∈Ioo (0:ℝ) 1 ∧ ∀ x∈move (normalized (F j) u (e j) (o j)) (w j) z,
        a j • x + (1-a j) • Z j ∈ move (normalized (F j) v (e j) (o j)) (-w j) z := by
  intro a Z
  have hu := Ref.T_pos s h.lo
  have hv := Ref.T_pos s (h.lo.trans h.hi)
  have ht := (offset_limit hn hs h).comp hf
  have he := (ht.const_add (Ref.T s u)).div (ht.const_add (Ref.T s v))
    (show Ref.T s v+0≠0 by simpa using hv.ne')
  rw [add_zero,add_zero] at he
  have hl : Tendsto a atTop (𝓝 (Ref.T s u / Ref.T s v)) := he
  have hr : Ref.T s u / Ref.T s v ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hu hv,(div_lt_one hv).mpr (Ref.T_strict s h.hi)⟩
  refine ⟨hl,?_⟩
  filter_upwards [hf.eventually (near_data n s),hf.eventually (near_cross hn hs h),
    hl.eventually (isOpen_Ioo.mem_nhds hr)] with j hj hc ha
  have hq : profile s (F j) u / profile s (F j) v = a j := by
    rw [hc.2.2.lo,hc.2.2.hi,secant,JS.model,JS.model,BP.high,BP.high,mul_div_mul_left _ _ hc.1.ne']
  refine ⟨ha,IBN.normalized_nesting hj.1 h.hi ha ?_ (e j) (o j) (w j) z⟩
  rw [← hq]
  exact IBN.ratio_eq hj.1 (hq.symm ▸ ha.1)

/-- The exact anchor used by the recovered law is retained on the selected subsequence. -/
theorem near_input (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto G atTop (near (m+2) s)) :
    ∃ (p : ℕ → ℕ) (e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2))
      (o w : ℕ → Space (m+2)) (K : Set (Space (m+2))) (V₀ : LV.Velocity (m+2)),
      StrictMono p ∧ (∀ j, MeasurePreserving (e j) volume volume) ∧
      PR.Solid K ∧ volume.real K=1 ∧
      let A := fun j => normalized (G (p j)) u (e j) (o j)
      let B := fun j => normalized (G (p j)) v (e j) (o j)
      ∀ z∈interior K, ∃ W : NJ.Edge (m+2), NJ.IsTrace K z V₀ W ∧ Factored K z W ∧
        Aligned (NJ.center K z) (fun j => move (B j) (-w j) z)
          (fun j => move (A j) (w j) z) (fun j => NJ.center (OP.mid (A j) (B j)) z)
          (fun j => Real.sqrt (V.errorV s (G (p j)))) (component K z W) ∧
        OS.Certificate s u v (G ∘ p) (NJ.center K z) (component K z W) ∧
        Budget s u v (G ∘ p) (OR.relaxed (NJ.center K z) (component K z W)) ∧
        Report s (NJ.center K z) (component K z W) ∧
        let a := fun j => (Ref.T s u + offsetF s u v (G (p j)))/(Ref.T s v + offsetF s u v (G (p j)))
        let Z := fun j => IBN.anchor (a j) (o j) (w j) z
        ∃ (l : ℕ → ℕ) (x : Space (m+2)), StrictMono l ∧ x∈NJ.center K z ∧
          Tendsto (Z ∘ l) atTop (𝓝 x) ∧ Tendsto (a ∘ l) atTop (𝓝 (Ref.T s u/Ref.T s v)) ∧
          (∀ᶠ j in atTop, a (l j)∈Ioo (0:ℝ) 1 ∧
            ∀ y∈move (A (l j)) (w (l j)) z, a (l j) • y+(1-a (l j)) • Z (l j) ∈
              move (B (l j)) (-w (l j)) z) ∧
          Realized s (Ref.T s u/Ref.T s v) (NJ.center K z) (component K z W)
            (fun j => NJ.center (OP.mid (A (l j)) (B (l j))) z)
            (fun j => Real.sqrt (V.errorV s (G (p (l j))))) (Z ∘ l) x := by
  obtain ⟨p,e,o,w,K,V,hp,he,hK,hv,hh⟩ := OW.sequence hs h hf
  refine ⟨p,e,o,w,K,V,hp,he,hK,hv,?_⟩
  intro A B z hz
  obtain ⟨W,hW,hfac,hal,hb,hE,_⟩ := hh z hz
  refine ⟨W,hW,hfac,hal,hb,hE,report hal hs,?_⟩
  intro a Z
  obtain ⟨ha,hm⟩ := explicit_nesting (by omega) hs h (hf.comp hp.tendsto_atTop) e o w z
  have hu := Ref.T_pos s h.lo
  have hv' := Ref.T_pos s (h.lo.trans h.hi)
  have hr : Ref.T s u/Ref.T s v∈Ioo (0:ℝ) 1 :=
    ⟨div_pos hu hv',(div_lt_one hv').mpr (Ref.T_strict s h.hi)⟩
  obtain ⟨l,hl,x,hx,ht⟩ := IAC.focus hal ha hr hm
  have hi := hl.tendsto_atTop
  exact ⟨l,x,hl,hx,ht,ha.comp hi,hi.eventually hm,
    nested (IK.sub hal hl) hs (ICY.component_factored hK hz hfac) hx ht
      (ha.comp hi) hr (hi.eventually hm)⟩
end Planar.BAH
