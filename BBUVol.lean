import BBUGain
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBU
open Dimension Ref HG BAV NP
variable {n : ℕ} {s c d y r t a b z u v w ε η ρ δ : ℝ} {K P W A : Set (Space n)}
  {x p : Space n} {f g : Space n → ℝ}

open BBG

def deficit (n : ℕ) (ε u v ρ : ℝ) :=
  surplus n ε u v ρ + (base n ε u v-2*ρ^n/(n.factorial:ℝ))

theorem tent_volume (hn : 1<n) (hε : 0<ε) (hu : ε<u) (hu' : u<1)
    (hv : ε<v) (hv' : v<1)
    (hpr : ∀ ρ>ε, volume.real (capPyrOpen n ε u ρ)=capPrice n ε u ρ) :
    volume.real (tent n ε u v) = 2^n-base n ε u v := by
  let w := max u v
  have hw : ε<w := hu.trans_le (le_max_left _ _)
  have hw' : w<1 := max_lt hu' hv'
  have h := gain hn hε hu hu' hv hv' hw hw' (hpr w hw)
  rw [measureReal_diff (inner hε hu (le_max_left u v) (le_max_right u v))
    (cut_compact _ _).measurableSet (tent_compact _ _ _ _).measure_lt_top.ne,
    cut_volume hn (show w∈Ioo (0:ℝ) 1 from ⟨hε.trans hw,hw'⟩),surplus,capPrice,
    min_eq_left (show u≤w from le_max_left _ _),min_eq_left (show v≤w from le_max_right _ _)] at h
  have h₀ : (u-ε)^n*(u/(u-ε))^(n-1)=(u-ε)*u^(n-1) := by
    have hp := (sub_pos.mpr hu).ne'
    rw [div_pow,←mul_div_assoc,div_eq_iff (pow_ne_zero (n-1) hp)]
    conv => lhs; lhs; rw [show n=n-1+1 by omega,pow_succ]
    ring
  rw [h₀] at h
  unfold base
  rw [sub_eq_iff_eq_add] at h
  rw [h];ring

theorem swap (hk : IsCompact K) (hp : IsCompact P) :
    volume.real (K \ P) = volume.real (P \ K) + (volume.real K-volume.real P) := by
  have h₁ := measureReal_diff (show K∩P ⊆ K from inter_subset_left)
    (hk.inter hp).measurableSet hk.measure_lt_top.ne (μ:=volume)
  have h₂ := measureReal_diff (show P∩K ⊆ P from inter_subset_left)
    (hp.inter hk).measurableSet hp.measure_lt_top.ne (μ:=volume)
  rw [show K \ (K∩P) = K \ P by ext; simp only [mem_diff,mem_inter_iff];tauto] at h₁
  rw [show P \ (P∩K) = P \ K by ext; simp only [mem_diff,mem_inter_iff];tauto,inter_comm P] at h₂
  rw [h₁,h₂];ring

theorem loss (hn : 1<n) (hε : 0<ε) (hu : ε<u) (hu' : u<1)
    (hv : ε<v) (hv' : v<1) (he : ε<ρ) (he' : ρ<1)
    (hpr : ∀ ρ>ε, volume.real (capPyrOpen n ε u ρ)=capPrice n ε u ρ) :
    volume.real (cut n ρ \ tent n ε u v) = deficit n ε u v ρ := by
  rw [swap (cut_compact _ _) (tent_compact _ _ _ _),gain hn hε hu hu' hv hv' he he' (hpr ρ he),
    cut_volume hn (show ρ∈Ioo (0:ℝ) 1 from ⟨hε.trans he,he'⟩),
    tent_volume hn hε hu hu' hv hv' hpr,deficit]
  ring

end Planar.BBU
