import BBZPair
import BBZSelect
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBZ
open Dimension ND HG BL Ref
variable {n : ℕ} {s y t C a r u v : ℝ} {K P W : Set (Space n)} {x : Space n}
  {f g : Space n → ℝ} {G H : ℕ → Space n → ℝ} {d : ℕ → ℝ}


/-- Compactness of the scaled apex and height shift for arbitrary competitors
of order d in TV against a fixed Minkowski family with a marked point in K. -/
theorem extract (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hk : PR.Solid K) (hz : 0∈K) (hp : PR.Solid P) (hp₀ : 0∈P)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • K+d j • P)
    (hH : ∀ᶠ j in atTop, Law s (H j) ∧ BL.mean (H j)=Center.mu n s)
    (ha : 0<a) (hm : Tendsto (fun j => M (G j)) atTop (𝓝 a))
    (htv : ∀ᶠ j in atTop, BL.tv (G j) (H j) ≤ C*d j) :
    ∃ (i : ℕ → ℕ) (W : ℕ → Set (Space n)) (b : ℕ → ℝ) (Z : ℕ → Space n)
      (β : ℝ) (x : Space n), StrictMono i ∧
      Tendsto b atTop (𝓝 β) ∧ Tendsto Z atTop (𝓝 x) ∧
      (∀ᶠ j in atTop, IsCompact (W j) ∧ Convex ℝ (W j) ∧ 0∈W j) ∧
      (∀ y>0, ∀ᶠ j in atTop, HI.slice (H (i j)) (M (G (i j))) y =
        BL.shell (W j) (d (i j) • Z j) (T s y+d (i j)*b j)) := by
  obtain ⟨y,t,B,hy,ht,p,hp',hc⟩ := select hd (hG.mono fun _ hj => hj.1)
    (hH.mono fun _ hj => hj.1) ha hm htv
  have hu := hp'.tendsto_atTop
  obtain ⟨q,W,b,Z,β,x,hq,hb,hz',hh⟩ := pair (G:=G ∘ p) (H:=H ∘ p) (d:=d ∘ p)
    hn hs hk hz hp hp₀ (fun _ => hd _) (hd'.comp hu) (hu.eventually hG)
    (hu.eventually hH) hy ht hc
  refine ⟨p ∘ q,W,b,Z,β,x,hp'.comp hq,hb,hz',?_,?_⟩
  · exact hh.mono fun _ hj => ⟨hj.2.body.compact,hj.2.body.convex,hj.1⟩
  intro u h₀
  have hf := ((hd'.comp (hp'.comp hq).tendsto_atTop).mul hb).const_add (T s u)
  rw [zero_mul,add_zero] at hf
  filter_upwards [hh,hf.eventually_const_lt (T_pos s h₀)] with j hj hj'
  exact hj.2.slices u hj'

end Planar.BBZ

