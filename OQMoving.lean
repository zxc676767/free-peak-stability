import OQEnvelope

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

open NJ NP
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T L : ℕ → Set (Space (m+2))}

variable {k : ℕ} {z : Space (m+2)} {f : Dir (m+2) → ℝ} {E : ℝ}

theorem solid_scaled (ha : PR.Solid A) (hr : 0<r) : PR.Solid (r • A) := by
  refine ⟨ha.compact.smul _,ha.convex.smul _,?_⟩
  rw [smul_volume A hr.le]
  exact mul_pos (pow_pos hr _) ha.pos

theorem sup_scaled (ha : PR.Solid A) (hr : 0<r) (p : Dual n) :
    supVal (r • A) p=r*supVal A p := by
  obtain ⟨x,hx,he,hx'⟩ := sup_bound ha p
  obtain ⟨_,⟨y,hy,rfl⟩,hf,hy'⟩ := sup_bound (solid_scaled ha hr) p
  rw [hf,he,map_smul,smul_eq_mul]
  exact le_antisymm (mul_le_mul_of_nonneg_left (hx' _ hy) hr.le)
    (by simpa only [map_smul,smul_eq_mul] using hy' (r • x) (Set.smul_mem_smul_set hx))

theorem convert_error {z : Space n} {f : Dir n → ℝ} (h : Diff A B C D a) (ha : 0<a) :
    error k K A B z a f=error k K C D z 1 f := by
  unfold error loss
  simp_rw [h _,mul_div_cancel_left₀ _ ha.ne',div_one]

theorem Moving.bound (hx : PR.Solid X) (h : Moving X z k f E) {c : ℝ} (hc : c<E) :
    ∃ ε>0, ∀ A B : Set (Space (m+2)), PR.Solid A → PR.Solid B →
      ∀ a>0, ∀ t∈Ioo (0:ℝ) 1, z∈interior (ON.segment A B t) →
      hausdorffDist X A<ε → hausdorffDist X B<ε →
      error k (ON.segment A B t) A B z a f<ε → c≤energy A B a t := by
  obtain ⟨d,hd,hb⟩ := h c hc
  refine ⟨d/2,half_pos hd,?_⟩
  intro A B ha hb' a ha' t ht hz hA hB he
  have ht' := Ioo_subset_Icc_self ht
  have hf : Diff A B (a⁻¹ • A) (a⁻¹ • B) a := by
    intro p
    rw [sup_scaled ha (inv_pos.mpr ha'),sup_scaled hb' (inv_pos.mpr ha')]
    field_simp
  have hg := segment_dist hx hx ha hb' ht' hA hB
  rw [mix_self hx ht'] at hg
  rw [convert_error hf ha'] at he
  have hu := solid_scaled ha (inv_pos.mpr ha')
  have hv := solid_scaled hb' (inv_pos.mpr ha')
  rw [←identify ha hb' hu hv hf ha' ht]
  exact hb _ _ _ (stable ha hb' ht') hu hv hz (hg.trans_lt (half_lt_self hd))
    (he.trans (half_lt_self hd))

theorem Moving.finite (hx : PR.Solid X) (h : Moving X z k f E) : FiniteTest X z k f E := by
  intro c hc
  obtain ⟨ε,he,hb⟩ := h.bound hx hc
  refine ⟨ε,he,?_⟩
  intro A B G a ha t ht hz hA hB hl
  rw [data_energy G a ht]
  exact hb _ _ G.H.left G.H.right _ ha.1 _ ht hz hA hB hl

theorem Moving.lsc (hx : PR.Solid X) (hz : z∈interior X)
    (h : Moving X z k f E) (hs : ∀ j, PR.Solid (S j)) (ht : ∀ j, PR.Solid (T j))
    (hS : Near X S) (hT : Near X T) (hd : ∀ j, 0<δ j)
    {τ : ℕ → ℝ} (hr : ∀ j, τ j∈Ioo (0:ℝ) 1)
    (he : Tendsto (fun j => error k (ON.segment (S j) (T j) (τ j))
      (S j) (T j) z (δ j) f) atTop (𝓝 0)) {c : ℝ} (hc : c<E) :
    ∀ᶠ j in atTop, c≤energy (S j) (T j) (δ j) (τ j) := by
  obtain ⟨ε,hε,hb⟩ := h.bound hx hc
  have hi := fun j => Ioo_subset_Icc_self (hr j)
  have hn := centers hx hz (fun j => stable (hs j) (ht j) (hi j)) (hS.interval hT hx hs ht hi)
  filter_upwards [hn,Tendsto.eventually_lt_const hε hS,Tendsto.eventually_lt_const hε hT,
    he.eventually_lt_const hε] with j hj h₁ h₂ h₃
  exact hb _ _ (hs j) (ht j) _ (hd j) _ (hr j) hj h₁ h₂ h₃

end Planar.OQ
