import LDContact

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open KY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ
local notation "R₊" => Ioi (0 : ℝ)
local notation "S" => sphere (0:E) 1

variable {K G H : Profile μ} {ω : sphere (0:E) 1}
  {z p q : E →L[ℝ] ℝ} {δ a : ℝ} {b : E}

/-- Affine image giving the trial level in coordinates centered at a
    common interior point. b includes translation of that point. -/
def Trial (G H : Profile μ) (δ a : ℝ) (b : E) :=
  H.body = (fun x => δ • b + (1+δ*a) • x) '' G.body

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem trial_squeeze (h : Trial G H δ a b) (hδ : 0<δ) (ha : 0≤1+δ*a)
    (hg : 0<G.r ω ∧ G.r ω • ω.1 ∈ G.body)
    (hh : 0<H.r ω ∧ H.r ω • ω.1 ∈ H.body)
    (hp : Contact G ω p) (hq : Contact H ω q) :
    H.r ω * q b + G.r ω * a ≤ (H.r ω - G.r ω)/δ ∧
    (H.r ω - G.r ω)/δ ≤ G.r ω * p b + G.r ω * a := by
  have h₁ := hq.1 _ (show δ • b + (1+δ*a) • (G.r ω • ω.1) ∈ H.body by
    rw [h];exact ⟨_,hg.2,rfl⟩)
  obtain ⟨x,hx,hx'⟩ := (show H.r ω • ω.1 ∈
      (fun x => δ • b + (1+δ*a) • x) '' G.body by rw [← h];exact hh.2)
  have h₂ := congrArg p hx'
  simp only [map_add,map_smul,smul_eq_mul] at h₁ h₂
  have h₃ : H.r ω * p ω.1 ≤ δ*p b + (1+δ*a)*1 := by
    rw [← h₂]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hp.1 x hx) ha)
  rw [le_div_iff₀ hδ,div_le_iff₀ hδ]
  constructor
  · have h₄ := mul_le_mul_of_nonneg_left h₁ hh.1.le
    have h₅ := congrArg (fun v : ℝ => (1+δ*a) * G.r ω * v) hq.2
    dsimp only at h₅
    linarith only [h₄,h₅]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hg.1.le
  have h₅ := congrArg (fun v : ℝ => H.r ω * v) hp.2
  dsimp only at h₅
  linarith only [h₄,h₅]

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem contact_exists (K : Profile μ) (h : 0<K.r ω ∧
    K.r ω • ω.1 ∈ K.body ∧ K.r ω • ω.1 ∉ interior K.body) :
    ∃ p, Contact K ω p := by
  obtain ⟨p,hp,he,_⟩ := touch K.hc K.hi h.2.2
  exact ⟨p,hp,by simpa only [map_smul,smul_eq_mul] using he⟩

omit [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem trial_pointwise {G H : ℕ → Profile μ} {δ a : ℕ → ℝ} {b : ℕ → E}
    (hG : closeTo K G) (hH : closeTo K H)
    (hr : Tendsto (fun j => (G j).r ω) atTop (𝓝 (K.r ω)))
    (hu : Tendsto (fun j => (H j).r ω) atTop (𝓝 (K.r ω)))
    (hδ : ∀ j, 0<δ j) (hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ b))
    (ha : IsBoundedUnder (· ≤ ·) atTop (norm ∘ a))
    (hh : ∀ᶠ j in atTop, 0 ≤ 1+δ j*a j ∧ Trial (G j) (H j) (δ j) (a j) (b j))
    (hz : Regular K ω z)
    (hg : ∀ j, 0<(G j).r ω ∧ (G j).r ω • ω.1 ∈ (G j).body ∧
      (G j).r ω • ω.1 ∉ interior (G j).body)
    (hk : ∀ j, 0<(H j).r ω ∧ (H j).r ω • ω.1 ∈ (H j).body ∧
      (H j).r ω • ω.1 ∉ interior (H j).body) :
    Tendsto (fun j => ((H j).r ω - (G j).r ω)/δ j - K.r ω*(z (b j)+a j))
      atTop (𝓝 0) := by
  choose p hp using fun j => contact_exists (G j) (hg j)
  choose q hq using fun j => contact_exists (H j) (hk j)
  have aux {p : ℕ → E →L[ℝ] ℝ} {r : ℕ → ℝ}
      (ht : Tendsto p atTop (𝓝 z)) (hv : Tendsto r atTop (𝓝 (K.r ω))) :
      Tendsto (fun j => r j * p j (b j) + (G j).r ω * a j -
        K.r ω*(z (b j)+a j)) atTop (𝓝 0) := by
    have h₁ := (hv.smul ht).sub_const (K.r ω • z)
    have h₂ := hr.sub_const (K.r ω)
    rw [sub_self] at h₁ h₂
    have h₃ := (h₁.op_zero_isBoundedUnder_le hb (fun L x => L x)
      (fun L x => L.le_opNorm x)).add (h₂.zero_mul_isBoundedUnder_le ha)
    rw [add_zero] at h₃
    refine h₃.congr' (Eventually.of_forall fun j => ?_)
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have h₁ := aux (contact_tendsto hH hu hq hz) hu
  have h₂ := aux (contact_tendsto hG hr hp hz) hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hh] with j hj
    exact sub_le_sub (trial_squeeze hj.2 (hδ j) hj.1 ⟨(hg j).1,(hg j).2.1⟩
      ⟨(hk j).1,(hk j).2.1⟩ (hp j) (hq j)).1 le_rfl
  filter_upwards [hh] with j hj
  exact sub_le_sub (trial_squeeze hj.2 (hδ j) hj.1 ⟨(hg j).1,(hg j).2.1⟩
    ⟨(hk j).1,(hk j).2.1⟩ (hp j) (hq j)).2 le_rfl

end Planar.LD

