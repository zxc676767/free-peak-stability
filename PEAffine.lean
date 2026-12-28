import PEVariation
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M R t : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ}
  {U V : Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

variable {α : ℕ → ℝ} {d : ℝ} {x : Space 2} {u : ℕ → Space 2}

def pre (δ α : ℕ → ℝ) (u : ℕ → Space 2) (j : ℕ) (y : Space 2) :=
  (1+δ j*α j)⁻¹ • (y-δ j • u j)

def adapted (G : ℕ → Profile₂) (δ α : ℕ → ℝ) (u : ℕ → Space 2)
    (b : ℕ → Dual 2 → Space 2 → ℝ) (j : ℕ) (p : Dual 2) (y : Space 2) :=
  α j*supVal (G j).body p+max 0 (1+δ j*α j)*b j p (pre δ α u j y)+p (u j)

theorem adapt (hg : closeTo K G) (ht : Tendsto δ atTop (𝓝 0))
    (ha : Sweep b U) (hd : Tendsto α atTop (𝓝 d)) (hx : Tendsto u atTop (𝓝 x)) :
    Sweep (adapted G δ α u b) (fun p y => d*supVal K.body p+U p y+p x) := by
  have hh := base_sweep hg
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    have h₁ := (hh.1 j).comp (continuous_fst (Y:=Space 2))
    have h₂ : Continuous (pre δ α u j) := by unfold pre; fun_prop
    have h₃ := (ha.cont j).comp (continuous_fst.prodMk (h₂.comp continuous_snd))
    exact ((continuous_const.mul h₁).add (continuous_const.mul h₃)).add
      (show Continuous (fun v : Dual 2 × Space 2 => v.1 (u j)) by fun_prop)
  · intro j p r hr y
    rw [adapted,adapted,OC.sup_smul (OD.solid _) p hr,ha.hom j p _ hr,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  · intro j p
    refine ⟨convex_univ,?_⟩
    intro y _ z _ r s hr hs he
    have he' : pre δ α u j (r • y+s • z)=r • pre δ α u j y+s • pre δ α u j z := by
      rw [show r=1-s by linarith only [he]]
      unfold pre
      module
    have hc := (ha.conc j p).2 (mem_univ (pre δ α u j y)) (mem_univ (pre δ α u j z)) hr hs he
    rw [← he',smul_eq_mul,smul_eq_mul] at hc
    simp only [adapted,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hc (le_max_left (0:ℝ) (1+δ j*α j)),
      congrArg (fun e => e*(α j*supVal (G j).body p+p (u j))) he]
  intro l hl q y p z hq hy
  have hv := hl.tendsto_atTop
  have h₁ := (hd.comp hv).mul (hh.2.2 l hl q p hq)
  have h₂ := ((ht.comp hv).mul (hd.comp hv)).const_add 1
  rw [zero_mul,add_zero] at h₂
  have h₃ := (h₂.inv₀ one_ne_zero).smul (hy.sub ((ht.comp hv).smul (hx.comp hv)))
  rw [inv_one,zero_smul,sub_zero,one_smul] at h₃
  have h₄ := (tendsto_const_nhds (x:=(0:ℝ))).max h₂
  rw [max_eq_right zero_le_one] at h₄
  have h₅ := h₄.mul (ha.moves l hl hq h₃)
  rw [one_mul] at h₅
  exact (h₁.add h₅).add (OA.apply_limit hq (hx.comp hv))

def imageLevel (G : ℕ → Profile₂) (δ α : ℕ → ℝ) (u : ℕ → Space 2)
    (b : ℕ → Dual 2 → Space 2 → ℝ) (j : ℕ) :=
  (fun y => (1+δ j*α j) • y+δ j • u j) '' (slice (G j) (δ j) (b j))

theorem image_eq (G : ℕ → Profile₂) (u : ℕ → Space 2)
    (b : ℕ → Dual 2 → Space 2 → ℝ) {j : ℕ} (hj : 0<1+δ j*α j) :
    imageLevel G δ α u b j = slice (G j) (δ j) (adapted G δ α u b j) := by
  let t := 1+δ j*α j
  have he (y : Space 2) (p : Dual 2) : p y≤supVal (G j).body p+δ j*b j p y ↔
      p (t • y+δ j • u j) ≤ supVal (G j).body p+δ j*adapted G δ α u b j p (t • y+δ j • u j) := by
    have hp : pre δ α u j (t • y+δ j • u j)=y := by
      rw [pre,add_sub_cancel_right,inv_smul_smul₀ hj.ne']
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,adapted,hp,max_eq_right hj.le]
    unfold t
    constructor
    · intro h
      linarith only [mul_le_mul_of_nonneg_left h hj.le]
    intro h
    apply le_of_mul_le_mul_left _ hj
    linarith only [h]
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩ p
    exact (he v p).mp (hv p)
  intro h
  let v := t⁻¹ • (y-δ j • u j)
  have hv : t • v+δ j • u j=y := by
    unfold v
    rw [smul_inv_smul₀ (show t≠0 from hj.ne'),sub_add_cancel]
  exact ⟨v,fun p => (he v p).mpr (by rw [hv];exact h p),hv⟩

end Planar.PE
