import YLShape
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YL
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s y t C : ℝ} {Y : Set (Space (m+2))}
  {G g : ℕ → Space (m+2) → ℝ} {d l : ℕ → ℝ} {E : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

variable {n : ℕ} {f q : Space (m+2) → ℝ} {W : Set (Space (m+2))} {w : Space (m+2)}
  {u a κ : ℝ}

def factor (s u y t κ : ℝ) := (ZU.rad s u y)⁻¹-κ*(ZU.rad s u t)⁻¹

theorem shift_pos (s : ℝ) (hy : 0<y) (ht : y<t) : 0<(T s y)⁻¹-(T s t)⁻¹ :=
  sub_pos.mpr ((inv_lt_inv₀ (T_pos s (hy.trans ht)) (T_pos s hy)).mpr (T_strict s ht))

theorem transfer (hh : Shape s f q W w a) (hu : 0<u) (hy : 0<y) (ht : 0<t)
    (hp : 0<volume.real (ZZ.adjusted s u f q y)) (hq : 0<volume.real (ZZ.adjusted s u f q t))
    (he : κ = if 0<scale s u a y / scale s u a t then scale s u a y / scale s u a t else 1) :
    ZZ.adjusted s u f q y = shell (ZZ.adjusted s u f q t) (factor s u y t κ • w) κ ∧
    IsCompact (ZZ.adjusted s u f q y) ∧ κ-1=(a-2*u)*factor s u y t κ := by
  obtain ⟨h₁,h₁'⟩ := hh.adjust hu hy hp
  obtain ⟨h₂,h₂'⟩ := hh.adjust hu ht hq
  rw [if_pos (div_pos h₁ h₂)] at he
  have hk : κ*scale s u a t=scale s u a y := by rw [he,div_mul_cancel₀ _ h₂.ne']
  rw [h₁',h₂',compose,hk,factor,smul_smul,sub_smul,sub_add_cancel]
  refine ⟨rfl,(QB.shell_body hh.body h₁ _).compact,?_⟩
  rw [scale_eq s hu ht,scale_eq s hu hy] at hk
  linarith only [hk]

variable {k b : ℕ → ℝ} {z : ℕ → Space n} {β : ℝ} {x : Space n}

theorem solve (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0)) (hy : 0<y) (ht : y<t)
    (he : ∀ᶠ j in atTop, k j-1=(b j-2*l j)*factor s (l j) y t (k j))
    (ha : Tendsto (fun j => (k j-1)/ZU.step s (l j) (d j) y t) atTop (𝓝 β))
    (hx : Tendsto (fun j => (ZU.step s (l j) (d j) y t)⁻¹ •
       (factor s (l j) y t (k j) • z j)) atTop (𝓝 x)) :
    Tendsto (fun j => (b j-2*l j)/(l j*d j)) atTop (𝓝 β) ∧
    Tendsto (fun j => (l j*d j)⁻¹ • z j) atTop (𝓝 x) := by
  have hp := shift_pos s hy ht
  have ht' := hy.trans ht
  have hu (j) := ZU.step_pos s (hl j) (hd j) hy ht
  have hρ := ZU.shift_limit s hl' hy ht'
  have hs : Tendsto (fun j => ZU.step s (l j) (d j) y t) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hl'.mul hd').mul hρ
  have hk : Tendsto k atTop (𝓝 1) := by
    have h := (hs.mul ha).const_add 1
    rw [zero_mul,add_zero] at h
    exact h.congr' (Eventually.of_forall fun j => QB.scale_identity (hu j) _)
  have hf : Tendsto (fun j => factor s (l j) y t (k j)) atTop
      (𝓝 ((T s y)⁻¹-(T s t)⁻¹)) := by
    simpa only [one_mul] using ((ZU.rad_limit s y hl').inv₀ (T_pos s hy).ne').sub
      (hk.mul ((ZU.rad_limit s t hl').inv₀ (T_pos s ht').ne'))
  have hr := hρ.div hf hp.ne'
  rw [div_self hp.ne'] at hr
  constructor
  · have h := hr.mul ha
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [he,hf.eventually_const_lt hp,hρ.eventually_const_lt hp] with j hj hj' hj''
    have hl₀ := hl j
    have hd₀ := hd j
    dsimp only [ZU.step]
    rw [hj]
    field_simp; ring
  have h := hr.smul hx
  rw [one_smul] at h
  refine h.congr' ?_
  filter_upwards [hf.eventually_const_lt hp,hρ.eventually_const_lt hp] with j hj' hj''
  have hl₀ := hl j
  have hd₀ := hd j
  dsimp only [ZU.step]
  rw [smul_smul,smul_smul]
  congr 1
  field_simp; ring

end Planar.YL
