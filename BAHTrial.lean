import BAHBelow
import BAQShift
import BAQFrame
import OTSharp
import ORDiagonal

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAH
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v y B C t : ℝ} {f g : Space n → ℝ}
  {F G : ℕ → Space n → ℝ} {τ : ℕ → ℝ} {L : ℝ → ℝ} {j : ℕ}

variable {e : ℕ → Space n ≃L[ℝ] Space n} {o w : ℕ → Space n} {z x : Space n}
  {U : ℕ → Set (Space n)} {a b : ℝ}

theorem pointwise (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s)) (he : ∀ j, MeasurePreserving (e j) volume volume)
    (ht : Tendsto (fun j => BAQ.shift s u v (F j) (U j)) atTop (𝓝 0))
    (hg : ∀ᶠ j in atTop, BAQ.Matches s u v (F j) (G j) (e j) (o j) (w j) z (U j) a x)
    (hy : 0<y)
    (hp : Tendsto (fun j => HG.delta (BAP.slice s u v (F j) (e j) (o j) (w j) z y)
      (BAQ.fit s u v (F j) (U j) a x y) / rate s F j) atTop (𝓝 t)) :
    Tendsto (fun j => term s F G j y) atTop
      (𝓝 (Real.exp (-y)*T s y^n/FG.J n s 0*t)) := by
  have hu := (slope_limit hn hs h).mul ((offset_limit hn hs h).const_add (T s y))
  rw [add_zero] at hu
  have hv : Tendsto (fun j => secant s u v (F j) y) atTop (𝓝 (target n s*T s y)) :=
    hu.comp hf
  have hw := ((hv.pow n).const_mul (Real.exp (-y))).mul hp
  have hq : target n s^n=(FG.J n s 0)⁻¹ :=
    eq_inv_of_mul_eq_one_left (OT.target_normalization hn hs)
  rw [mul_pow,hq,inv_mul_eq_div,←mul_div_assoc] at hw
  have hτ := ht.neg
  rw [neg_zero] at hτ
  refine hw.congr' ?_
  filter_upwards [hg,hf.eventually (near_data n s),hf.eventually (near_cross hn hs h),
    hτ.eventually_lt_const hy] with j hj hj' hc hr
  rw [term,reading hn hj'.1 hc.1 hc.2.1 (he j) hy hr hj,mul_div_assoc]

/-- Construct genuine comparison laws, normalize the volume by their exact
peak shifts and integrate the first variation over all levels. -/
theorem trial (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s)) (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hu : ∀ᶠ j in atTop, PR.Solid (U j) ∧
      IBN.anchor ((T s u+offsetF s u v (F j))/(T s v+offsetF s u v (F j))) (o j) (w j) z ∈ U j)
    (hv : Tendsto (fun j => (volume.real (U j)-1)/rate s F j) atTop
      (𝓝 (-a*(n:ℝ)*YH.q n s*b)))
    (hp : ∀ y, 0<y → Tendsto (fun j => HG.delta (BAP.slice s u v (F j) (e j) (o j) (w j) z y)
      (BAQ.fit s u v (F j) (U j) a x y) / rate s F j) atTop (𝓝 (L y)))
    (hd : ∀ G : ℕ → Space n → ℝ,
      (∀ᶠ j in atTop, BAQ.Matches s u v (F j) (G j) (e j) (o j) (w j) z (U j) a x) →
      ∃ C>0, ∃ A≥0, Dominated s u v F G (fun j => BAQ.shift s u v (F j) (U j)) C A) :
    let H := fun y => Real.exp (-y)*T s y^n/FG.J n s 0*L y
    IntegrableOn H (Ioi 0) ∧
    (∃ G : ℕ → Space n → ℝ,
      (∀ᶠ j in atTop, BAQ.Matches s u v (F j) (G j) (e j) (o j) (w j) z (U j) a x) ∧
      Tendsto (fun j => BL.tv (F j) (G j)/rate s F j) atTop (𝓝 ((∫ y in Ioi 0, H y)/2))) ∧
    ∀ c, (∫ y in Ioi 0, H y)/2<c → ∀ᶠ j in atTop, FP.dist s (F j)/rate s F j<c := by
  intro H
  have hh : ∀ᶠ j in atTop, ∃ g, BAQ.Matches s u v (F j) g (e j) (o j) (w j) z (U j) a x := by
    filter_upwards [hu,hf.eventually (near_data n s),hf.eventually (near_cross hn hs h)]
      with j hj hk hc
    exact BAQ.exists_matches hn hs h hk.1 hc.1 hc.2.1 (he j) _ _ _ hj.1 hj.2 _ _
  obtain ⟨G,hG⟩ := OR.choose_eventual
    (fun j g => BAQ.Matches s u v (F j) g (e j) (o j) (w j) z (U j) a x) hh
  obtain ⟨C,hC,A,hA,hb⟩ := hd G hG
  obtain ⟨ht,_,hl⟩ := BAQ.shift_limit hn hs h hf hv
  have hg := hG.mono fun _ hgj => fit_of_matches hgj
  have hq : ∀ y, 0<y → Tendsto (fun j => term s F G j y) atTop (𝓝 (H y)) :=
    fun y hy => pointwise hn hs h hf he ht hG hy (hp y hy)
  have hc := clock_of_limit hf hl
  obtain ⟨hi,hv'⟩ := comparison hn hs h hf hc hg hq hb hC hA
  exact ⟨hi,⟨G,hG,hv'⟩,fun _ h' => upper hn hs h hf hc hg hq hb hC hA h'⟩

end Planar.BAH