import JSProfile

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


def near (n : ℕ) (s : ℝ) : Filter (Space n → ℝ) :=
  comap (V.errorV s) (𝓝[>] 0) ⊓ principal {f | Law s f}

theorem near_iff {P : (Space n → ℝ) → Prop} :
    (∀ᶠ f in near n s, P f) ↔ ∃ ε>0, ∀ f, Law s f → V.errorV s f ∈ Ioo 0 ε → P f := by
  rw [near,eventually_inf_principal,eventually_comap]
  constructor
  · intro h
    obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    exact ⟨ε,hε,fun f hf h => he h f rfl hf⟩
  rintro ⟨ε,hε,he⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hε)]
    with v hv hv'
  intro f hf h
  exact he f h (by rw [hf]; exact ⟨hv,hv'⟩)

theorem near_data (n : ℕ) (s : ℝ) : ∀ᶠ f in near n s, Law s f ∧ 0<V.errorV s f :=
  near_iff.mpr ⟨1,one_pos,fun _ hf he => ⟨hf,he.1⟩⟩

theorem error_limit (n : ℕ) (s : ℝ) : Tendsto (V.errorV s) (near n s) (𝓝 0) :=
  (tendsto_comap.mono_left inf_le_left).mono_right
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem deficit_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    Tendsto (TS.deficit n s) (near n s) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨c,hc,hc'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((V.flat_limit hn hs).1.eventually (eventually_lt_nhds (show (1:ℝ)<2 by norm_num)))
  obtain ⟨δ,hδ,hd⟩ := V.local_match hn hs (lt_min (half_pos hε) hc)
  refine near_iff.mpr ⟨δ,hδ,?_⟩
  intro f hf he
  obtain ⟨t,ht,hm,_⟩ := hd f hf he.1 he.2
  have hp : 0<V.loss n s t := sub_pos.mpr (high_range hn hs ht.1).2
  rw [Real.dist_eq,sub_zero,TS.deficit,hm,← V.loss,abs_of_pos hp]
  have ht' := lt_min_iff.mp ht.2
  have hr : V.loss n s t/t<2 := hc' ⟨ht.1,ht'.2⟩
  linarith only [(div_lt_iff₀ ht.1).mp hr,ht'.1]

theorem profile_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hx : 0<x) :
    Tendsto (fun f : Space n → ℝ => profile s f x) (near n s) (𝓝 (target n s*T s x)) := by
  have ht := (deficit_limit hn hs).const_mul (V.Cmp.coef n s x)
  rw [mul_zero] at ht
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [near_data n s,ht.eventually (eventually_lt_nhds hε)] with f hf he
  rw [Real.dist_eq]
  exact (V.Cmp.root_error hn hs hf.1 (profile_arc hf.1 hn) (profile_tilt hf.1 hn) hx).trans_lt he

def slopeF (s u v : ℝ) (f : Space n → ℝ) := slope s u v (profile s f)
def offsetF (s u v : ℝ) (f : Space n → ℝ) := offset s u v (profile s f)
def secant (s u v : ℝ) (f : Space n → ℝ) := model s (slopeF s u v f) (offsetF s u v f)

theorem slope_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    Tendsto (slopeF s u v) (near n s) (𝓝 (target n s)) := by
  have he := ((profile_limit hn hs (h.lo.trans h.hi)).sub (profile_limit hn hs h.lo)).div_const
    (T s v-T s u)
  rw [← mul_sub,mul_div_cancel_right₀ _ (sub_pos.mpr (T_strict s h.hi)).ne'] at he
  exact he

theorem offset_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    Tendsto (offsetF s u v) (near n s) (𝓝 0) := by
  have he := ((profile_limit hn hs h.lo).div (slope_limit hn hs h)
    (target_pos hs).ne').sub_const (T s u)
  rw [mul_div_cancel_left₀ _ (target_pos hs).ne',sub_self] at he
  exact he

end Planar.JS
