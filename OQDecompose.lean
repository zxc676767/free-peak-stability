import OQResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

open NP NJ

/-- The representing summands are allowed to collapse to lower dimension. -/
structure Summand (A : Set (Space n)) : Prop where
  compact : IsCompact A
  convex : Convex ℝ A
  nonempty : A.Nonempty

theorem Summand.enlarge (h : Summand A) (hk : PR.Solid K) :
    PR.Solid (A+K) ∧ volume.real K ≤ volume.real (A+K) := by
  have hc := h.compact.add hk.compact
  obtain ⟨x,hx⟩ := h.nonempty
  have hu : (fun y => x+y) '' K ⊆ A+K := by
    rintro _ ⟨y,hy,rfl⟩
    exact Set.add_mem_add hx hy
  have hv := (PR.vol_translate K x).symm.trans_le (measureReal_mono hu hc.measure_lt_top.ne)
  exact ⟨⟨hc,h.convex.add hk.convex,hk.pos.trans_le hv⟩,hv⟩

theorem Summand.support (h : Summand A) (hk : PR.Solid K) (p : Dual n) :
    supVal (A+K) p=supVal A p+supVal K p := by
  obtain ⟨x,hx,he,hx'⟩ := h.compact.exists_sSup_image_eq_and_ge h.nonempty p.continuous.continuousOn
  obtain ⟨y,hy,hf,hy'⟩ := sup_bound hk p
  obtain ⟨_,⟨a,ha,b,hb,rfl⟩,hg,hm⟩ := sup_bound (h.enlarge hk).1 p
  have hh := hm (x+y) (Set.add_mem_add hx hy)
  rw [hg,show supVal A p=p x from he,hf,map_add]
  exact le_antisymm (add_le_add (hx' _ ha) (hy' _ hb)) (by rwa [map_add,map_add] at hh)

theorem Summand.select (hk : PR.Solid K) (ha : IsCompact A)
    (hu : ∀ j, Summand (U j)) (hb : ∀ j, U j⊆A) :
    ∃ (φ : ℕ → ℕ) (Z : Set (Space n)), StrictMono φ ∧ PR.Solid Z ∧
      Near Z (fun j => U (φ j)+K) := by
  have h₁ (j) := ((hu j).enlarge hk).1
  have h₂ (j) : U j+K ⊆ A+K := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Set.add_mem_add (hb j hx) hy
  have h₃ := ha.add hk.compact
  obtain ⟨φ,Z,hφ,hz,hn,_,hZ⟩ := MD.select h₃ h₁ h₂
  have hV := MD.volume_limit hz hn (fun j => h₁ (φ j)) hZ h₃ (fun j => h₂ (φ j))
  have hp : volume.real K ≤ volume.real Z := ge_of_tendsto hV
    (Eventually.of_forall fun j => ((hu (φ j)).enlarge hk).2)
  exact ⟨φ,Z,hφ,⟨hz,MD.convex_limit hz hn (fun j => h₁ (φ j)) hZ,hk.pos.trans_le hp⟩,hZ⟩

def Bounded (U V : ℕ → Set (Space n)) (δ : ℕ → ℝ) :=
  ∃ A : Set (Space n), IsCompact A ∧ ∀ j, ∃ F G : Set (Space n),
    Summand F ∧ Summand G ∧ F⊆A ∧ G⊆A ∧ Diff (U j) (V j) F G (δ j)

theorem Bounded.extract (hk : PR.Solid K) (h : Bounded U V δ) (q : ℕ → ℕ)
    :
    ∃ (φ : ℕ → ℕ) (Z W : Set (Space n)) (F G : ℕ → Set (Space n)),
      Tendsto φ atTop atTop ∧ PR.Solid Z ∧ PR.Solid W ∧
      (∀ j, PR.Solid (F j)) ∧ (∀ j, PR.Solid (G j)) ∧ Near Z F ∧ Near W G ∧
      ∀ j, Diff (U (q (φ j))) (V (q (φ j))) (F j) (G j) (δ (q (φ j))) := by
  obtain ⟨A,ha,h⟩ := h
  choose F G hf hg hF hG he using fun j => h (q j)
  obtain ⟨φ,Z,hφ,hz,hZ⟩ := Summand.select hk ha hf hF
  obtain ⟨ψ,W,hψ,hw,hW⟩ := Summand.select hk ha (fun j => hg (φ j)) (fun j => hG (φ j))
  let g := φ ∘ ψ
  refine ⟨g,Z,W,fun j => F (g j)+K,fun j => G (g j)+K,(hφ.comp hψ).tendsto_atTop,
    hz,hw,fun j => ((hf (g j)).enlarge hk).1,fun j => ((hg (g j)).enlarge hk).1,
    (show Tendsto _ _ _ from hZ).comp hψ.tendsto_atTop,hW,?_⟩
  intro j p
  rw [(hf _).support hk,(hg _).support hk,add_sub_add_right_eq_sub,he (g j) p]

end Planar.OQ
