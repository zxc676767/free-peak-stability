import IIRTrial
import IGHSequence
import ICYNormal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IGH
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L E : ℝ}
  {F : Dir (m+2) → ℝ} {δ d l : ℕ → ℝ}
  {G : ℕ → Space (m+2) → ℝ} {R : ℕ → Trial m}


open JS OP LU OW

def RecoveryAt (s : ℝ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ)
    (S T H : ℕ → Set (Space (m+2))) (δ : ℕ → ℝ) (p : Space (m+2)) :=
  ∃ (b : ℝ) (x : Space (m+2)) (c : ℝ), c∈Ioo (-1:ℝ) 1 ∧
    let R := ICY.raw K F b x
    IGM.fit s K F (ICW.supportMask K p) b x = IGM.peak s K F p ∧
    Integrable (ICY.actual K p s c R) (IBF.weight K) ∧
    (∫ ω, ICY.actual K p s c R ω ∂IBF.weight K) = IGM.peak s K F p ∧
    Integrable (ICY.trial K p s c R) (σ (m+2)) ∧
    ∀ (t : ℝ) (Z : ℕ → Space (m+2)), t∈Icc (0:ℝ) 1 →
      (∀ᶠ j in atTop, Z j ∈ ON.segment (S j) (T j) t) → Tendsto Z atTop (𝓝 p) →
      ∃ U : ℕ → Set (Space (m+2)),
        (∀ᶠ j in atTop, PR.Solid (U j) ∧ 0∈interior (U j) ∧ Z j∈U j) ∧
        OQ.Near K U ∧
        Tendsto (fun j => ∫ ω, IAC.price K (H j) (U j) (δ j)
          (fun ω => (2*t-1)*F ω + ICY.trial K p s c R ω) ω ∂σ (m+2)) atTop (𝓝 0)

theorem geometry (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hf : ICX.Factored K F) {p : Space (m+2)} (hp : p∈K) :
    RecoveryAt s K F S T H δ p := by
  obtain ⟨_,_,_,hm⟩ := motion h hs
  obtain ⟨b,x,hx⟩ := IGM.attained hm (by omega) hs (ICW.mask_compact h.center h.body p).measurableSet
  obtain ⟨c,hc,hi,he,ht,_⟩ := ICY.aligned_best (by omega) hs h hf hp b x
  exact ⟨b,x,c,hc,hx,hi,he.trans hx,ht,fun _ _ ht' hm' hz =>
    IIR.aligned (by omega) hs h hf ht' hm' hz hc b x⟩

variable {u v : ℝ}
theorem extraction (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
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
        ∀ a∈NJ.center K z, RecoveryAt s (NJ.center K z) (component K z W)
          (fun j => move (B j) (-w j) z) (fun j => move (A j) (w j) z)
          (fun j => NJ.center (OP.mid (A j) (B j)) z) (fun j => Real.sqrt (V.errorV s (G (p j)))) a := by
  obtain ⟨p,e,o,w,K,V,hp,he,hK,hv,hh⟩ := OW.sequence hs h hf
  refine ⟨p,e,o,w,K,V,hp,he,hK,hv,?_⟩
  intro A B z hz
  obtain ⟨W,hW,hfac,hal,hb,hE,_⟩ := hh z hz
  exact ⟨W,hW,hfac,hal,hb,hE,report hal hs,fun _ ha =>
    geometry hal hs (ICY.component_factored hK hz hfac) ha⟩
end Planar.IGH