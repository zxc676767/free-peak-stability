import QBScale

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r N k : ℕ}


theorem Rate.prefix_scale (h : Rate r β) (hn : 144 ≤ N) (hk : k ≤ N) :
    (k:ℝ)/D r β N ≤ Real.sqrt k := by
  have hN : 0 < N := by omega
  have hm : Real.sqrt k ≤ D r β N :=
    (Real.sqrt_le_sqrt (by exact_mod_cast hk : (k:ℝ) ≤ N)).trans (h.large hn)
  rw [div_le_iff₀ (D_pos _ _ hN)]
  exact (Real.mul_self_sqrt (Nat.cast_nonneg k)).symm.trans_le
    (mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _))

theorem Rate.prefix_square (h : Rate r β) (hn : 144 ≤ N) (hk : k ≤ N) :
    (k:ℝ)^2/(4*N) ≤ ((k:ℝ)/D r β N)^2 ∧
    ((k:ℝ)/D r β N)^2 ≤ (k:ℝ)^2/(4*N)+4*((k:ℝ)/D r β N)+18 := by
  have hN : 0 < N := by omega
  let a : ℝ := (k:ℝ)/N
  have ha : 0 ≤ a := by unfold a;positivity
  have hb : a ≤ 1 := (div_le_one (by positivity : (0:ℝ)<N)).mpr (by exact_mod_cast hk)
  have he : (k:ℝ)/D r β N = a*X r β N := by
    have hp := X_pos r β N
    unfold D a
    field_simp
  have he' : (k:ℝ)^2/(4*N) = a^2*((N:ℝ)/4) := by unfold a;field_simp;ring
  rw [he,he',mul_pow]
  obtain ⟨h₁,h₂⟩ := h.x_control hn
  refine ⟨mul_le_mul_of_nonneg_left h₁ (sq_nonneg a),?_⟩
  have hu := pow_le_of_le_one ha hb (by decide : 2 ≠ 0)
  linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg a),
    mul_le_mul_of_nonneg_right hu (X_pos r β N).le,hu,hb]

theorem Rate.prefix (h : Rate r β) (hn : 144 ≤ N) (h1 : 0 < k) (hk : k ≤ N) :
    |V ((k:ℝ)/D r β N)+E r β N k-(r:ℝ)*β*k| ≤ 5*Real.sqrt k := by
  have ha := h.floor_le hk
  have hb := floor_gt r β N k
  unfold target at ha hb
  obtain ⟨hc,hd⟩ := h.prefix_square hn hk
  have he : (k:ℝ)^2/(4*N)=18*((k:ℝ)^2/(72*N)) := by ring
  have hf : 1 ≤ Real.sqrt k := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast h1)
  have hg := h.prefix_scale hn hk
  rw [V,abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,he,hf,hg]

end Planar.QB
