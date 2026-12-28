import PCEnergy
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}
variable {X Y Z W : Set (Space (m+2))}
  {F : ℝ → Space (m+2) → ℝ} {P : ι → Dual (m+2)}
  {u₀ : Space (m+2)} {x : ℝ}

open NI ON OQ

theorem polytope_separation (hX : PR.Solid X) (hY : PR.Solid Y)
    (ha : Polytope X) (hb : Polytope Y) (hx : x∈Ioo (0:ℝ) 1)
    (hk : Z=ON.segment X Y x) (hd : W=(1-x)⁻¹ • Y) (hz : 0∈Z)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (hQ : 0<Q Z X Y)
    (hf : ∀ᶠ τ in 𝓝[>] (0:ℝ), Law s (F τ) ∧ ∀ y>0, level (F τ) y=T s y • Z + τ • W) :
    ∃ d>0, ∀ᶠ τ in 𝓝[>] (0:ℝ), d*τ≤FP.dist s (F τ) := by
  obtain ⟨G⟩ := data_exists hX hY ha hb
  have ht := Ioo_subset_Icc_self hx
  have hZ : PR.Solid Z := by rw [hk];exact OQ.stable hX hY ht
  have hW : PR.Solid W := by rw [hd];exact solid_scaled hY (inv_pos.mpr (sub_pos.mpr hx.2))
  obtain ⟨p,hp⟩ := G.H.strict ht
  exact free_separation hZ hW hz (hk.trans (G.H.path ht).symm) hp (G.H.face x hx)
    (energy_independent G hx hk hd hz hQ) hs hf

/-- Every positive-energy chord of polytopes has a realization by honest
densities which stay at linear TV distance from *all* free-peak gauges. -/
theorem polytope_realization (hX : PR.Solid X) (hY : PR.Solid Y)
    (ha : Polytope X) (hb : Polytope Y) (hx : x∈Ioo (0:ℝ) 1)
    (hk : Z=ON.segment X Y x) (hd : W=(1-x)⁻¹ • Y) (hz : 0∈Z)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (hQ : 0<Q Z X Y) :
    ∃ f : ℝ → Space (m+2) → ℝ,
      (∀ τ>0, Law s (f τ) ∧ (∀ y≥0, level (f τ) y=T s y • Z+τ • W) ∧
        M (f τ)=1/(∫ y in Ioi (0:ℝ), Real.exp (-y)*volume.real (T s y • Z+τ • W))) ∧
      Tendsto (fun τ => Planar.V.errorV s (f τ)/τ^2) (𝓝[>] 0) (𝓝 (Q Z X Y)) ∧
      ∃ d>0, ∃ c>0, ∀ᶠ τ in 𝓝[>] (0:ℝ),
        0<Planar.V.errorV s (f τ) ∧ d*τ≤FP.dist s (f τ) ∧
        c*Real.sqrt (Planar.V.errorV s (f τ))≤FP.dist s (f τ) := by
  obtain ⟨f,hf,hv⟩ := OU.density_realization hX hY hx hk hd hz hs
  have hh : ∀ᶠ τ in 𝓝[>] (0:ℝ), Law s (f τ) ∧ ∀ y>0, level (f τ) y=T s y • Z + τ • W := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact ⟨(hf τ hτ).1,fun y hy => (hf τ hτ).2.1 _ hy.le⟩
  obtain ⟨d,hd',h⟩ := polytope_separation hX hY ha hb hx hk hd hz hs hQ hh
  let C := Q Z X Y+1
  have hC : 0<C := add_pos hQ zero_lt_one
  refine ⟨f,hf,hv,d,hd',d/Real.sqrt C,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h,hv.eventually_const_lt hQ,
    hv.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)] with τ hτ h₀ h₁ h₂
  have ht : 0<τ := hτ
  have hp : 0<τ^2 := by positivity
  have h₃ := (div_lt_iff₀ hp).mp h₂
  have hv' := (lt_div_iff₀ hp).mp h₁
  rw [zero_mul] at hv'
  refine ⟨hv',h₀,le_trans ?_ h₀⟩
  calc
    _ ≤ d/Real.sqrt C * Real.sqrt (C*τ^2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₃.le) (by positivity)
    _ = _ := by rw [Real.sqrt_mul hC.le,Real.sqrt_sq ht.le,←mul_assoc,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr hC).ne']

end Planar.PC