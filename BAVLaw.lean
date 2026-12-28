import OUAll

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAV
open Dimension ND NP NJ Ref
variable {m n : ℕ} {s ε η τ y : ℝ} {K P : Set (Space n)} {p : Space n}

/-- A fixed point of the base body, including any boundary point, can be
made the origin for the whole expanding family. The summit is exactly τP. -/
def Realizes (s : ℝ) (K P : Set (Space n)) (p : Space n)
    (f : ℝ → Space n → ℝ) :=
  ∀ τ>0, Law s (f τ) ∧
    (∀ y≥0, level (f τ) y=T s y • NJ.center K p+τ • P) ∧
    level (f τ) 0=τ • P ∧
    M (f τ)=1/(∫ y in Ioi (0:ℝ), Real.exp (-y)*volume.real (T s y • NJ.center K p+τ • P)) ∧
    ∀ y≥0, ∀ l : Dual n, supVal (level (f τ) y) l =
      T s y * (supVal K l-l p) + τ * supVal P l

theorem realizes (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hk : PR.Solid K) (hb : PR.Solid P) (hp : p∈K) :
    ∃ f, Realizes s K P p f := by
  have hc := OP.center_body hk p
  have hz : 0∈NJ.center K p := by
    change p+0∈K; rwa [add_zero]
  obtain ⟨f,hf⟩ := OU.all_scales hn hc hb hz hs
  refine ⟨f,?_⟩
  intro τ hτ
  obtain ⟨hl,he,hm⟩ := hf τ hτ
  refine ⟨hl,he,?_,hm,?_⟩
  · rw [he 0 le_rfl,T_zero]
    ext x
    constructor
    · rintro ⟨_,⟨z,_,rfl⟩,a,ha,rfl⟩
      simpa using ha
    intro hx
    exact ⟨_,Set.smul_mem_smul_set hz,x,hx,by simp⟩
  intro y hy l
  have ht : 0≤T s y := by
    simpa only [T_zero] using (T_strict s).monotone hy
  rw [he y hy,OU.layer_support hc hb ht hτ,OP.center_sup hk]

theorem level_volume {f : ℝ → Space n → ℝ} (hf : Realizes s K P p f)
    (hτ : 0<τ) (hy : 0≤y) :
    volume.real (level (f τ) y) = volume.real (T s y • K + τ • P) := by
  have hh : T s y • NJ.center K p+τ • P =
      (fun x => -(T s y • p)+x) '' (T s y • K + τ • P) := by
    ext x
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,a,ha,rfl⟩
      refine ⟨_,Set.add_mem_add (Set.smul_mem_smul_set (show p+z∈K from hz)) ha,?_⟩
      dsimp only
      rw [smul_add,add_assoc,neg_add_cancel_left]
    rintro ⟨_,⟨_,⟨z,hz,rfl⟩,a,ha,rfl⟩,rfl⟩
    have hz' : z-p ∈ NJ.center K p := by
      change p+(z-p)∈K; simpa using hz
    refine ⟨_,Set.smul_mem_smul_set hz',a,ha,?_⟩
    dsimp only
    rw [smul_sub,sub_eq_add_neg,add_comm (T s y • z),add_assoc]
  rw [(hf τ hτ).2.1 y hy,hh,PR.vol_translate]

/-- Marking a boundary point leaves the exact variance coefficient unchanged. -/
theorem marked_laws {X Y : Set (Space (m+2))} {q : Space (m+2)}
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (hk : PR.Solid X) (hb : PR.Solid Y) (hp : q∈X) :
    ∃ f, Realizes s X Y q f ∧
      Tendsto (fun τ => V.errorV s (f τ)/τ^2) (𝓝[>] 0) (𝓝 (OQ.Q X X Y)) := by
  obtain ⟨f,hf⟩ := realizes (by omega) hs hk hb hp
  refine ⟨f,hf,OU.actual_variance hk hb hs f ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with τ hτ
  exact ⟨(hf τ hτ).1,fun y hy => level_volume hf hτ hy.le⟩

end Planar.BAV