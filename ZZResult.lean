import ZZExpand
import ZZMass
import ZZRead
import ZZSplit
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Ref PC
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


theorem necessary (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (h₀ : (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0)
    (hD : Tendsto (fun j => FP.dist s (G j)/(l j*d j)) atTop
      (𝓝 (QC.best Y F * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0))))) :
    ∃ x, QC.best Y F=QC.cost Y F 0 x := by
  have hn : 0<m+2 := by omega
  obtain ⟨g,hg,he⟩ := (XT.distance_iff hk hz hf hr hd hd' hl hl' hs hG).mp hD
  let D := fun j => l j*d j
  let e := fun j => XU.density (G j) (g j) (D j)
  have hh : ∀ᶠ j in atTop, Law s (G j) ∧ Law s (g j) ∧ BL.mean (g j)=Center.mu (m+2) s :=
    (hG.and hg).mono fun _ h => ⟨h.1.1,h.2⟩
  have hi : ∀ᶠ j in atTop, Integrable (e j) :=
    hh.mono fun _ h => XU.density_int h.1 h.2.1 _
  have hw := XT.profile_int hn hs (QC.best Y F)
  have hm := XT.mass_of_l1 hi hw he
  obtain ⟨p,hp,ha⟩ := select_ae hw hi he
  obtain ⟨c,hc,hv⟩ := read_vol hk hz hf hr hd hd' hl hl' hs hG h₀
  have ht := hp.tendsto_atTop
  have hD' : Tendsto D atTop (𝓝 0) := by simpa using hl'.mul hd'
  have hp' (j) : 0<D j := mul_pos (hl j) (hd j)
  obtain ⟨q,A,L,hq,hq'⟩ := expand (D:=D ∘ p) (l:=l ∘ p) (f₁:=G ∘ p) (g₁:=g ∘ p)
    hn hs (fun _ => hp' _) (hD'.comp ht) (fun _ => hl _) (hl'.comp ht)
    (ht.eventually hh) hk.pos (hc.comp ht) (fun y hy => (hv y hy).comp ht) ha
  have hu := (hp.comp hq).tendsto_atTop
  have ha' := ha.mono fun _ hj => hj.comp hq.tendsto_atTop
  refine fit_sub hk hz hf hr hd hd' hl hl' hs hG h₀ hg (hp.comp hq) ha' ?_
  exact flatten (D:=D ∘ p ∘ q) (f₁:=G ∘ p ∘ q) (g₁:=g ∘ p ∘ q) hn hs (fun _ => hp' _)
    (hu.eventually hh) ha' (hm.comp hu) hq'

theorem distance_iff (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (h₀ : (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0)
    (hE : 0<E) (he : Tendsto (fun j => Planar.V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E)) :
    Tendsto (fun j => FP.dist s (G j)/(l j*d j)) atTop
      (𝓝 (QC.best Y F * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0)))) ↔
    ∃ x, QC.best Y F=QC.cost Y F 0 x :=
  ⟨necessary hk hz hf hr hd hd' hl hl' hs hG h₀,
    fun hx => (ZW.sharp hk hz hf hr hd hd' hl hl' hs hG hE he (.inl ⟨h₀,hx⟩)).2.1⟩

end Planar.ZZ
