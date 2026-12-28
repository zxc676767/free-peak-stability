import LHSelect
import LHRound

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}

/-- A geometric upper test on the actual levels of every sequence of
positive-deficit probability densities. No compactness, mixed-area limit,
smoothness or angular energy bound is assumed. One subsequence works for
all summand tests, including segment tests. -/
theorem extract (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    {F : ℕ → Space 2 → ℝ} (hF : Tendsto F atTop (near 2 s)) :
    ∃ (φ : ℕ → ℕ) (Z : ℕ → Space 2) (m : ℕ → Map₂) (K : Set (Space 2)),
      StrictMono φ ∧ (∀ i, MeasurePreserving (m i) volume volume) ∧
      PR.Solid K ∧ 0∈K ∧ volume.real K = 1 ∧
      Tendsto (fun i => Metric.hausdorffDist K (Dlevel s u v (F ∘ φ) Z m v i)) atTop (𝓝 0) ∧
      (∀ P R, Body P → 0≤R → Summand K P R →
        limsup (fun i => (Eval s u v (F ∘ φ) Z m (fun _ => P) i : EReal)) atTop ≤
          (length K P : EReal)) ∧
      (∀ P J p g k, Body P → Body J → mixed K P=p → 0≤p+g →
        P+J=(p+g) • K → mixed J P≤(p+k)*mixed J K →
        limsup (fun i => (Eval s u v (F ∘ φ) Z m (fun _ => P) i : EReal)) atTop ≤
          (min p (Real.sqrt (g*k)) : EReal)) := by
  obtain ⟨S,hS,hp⟩ := normalized_level hs h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hF.eventually hp)
  choose Z m hm hd using fun i => hN (i+N) (Nat.le_add_left N i)
  let D (i) := m i '' H s u v (F (i+N)) (Z i) v
  obtain ⟨K,hK,hKn,ψ,hψ,ht⟩ := selection (D:=D) hS
    (fun i => (hd i).1) (fun i => (hd i).2.2)
  obtain ⟨hk,h₀⟩ := closed_convex (D:=D ∘ ψ) hK hKn (fun i => (hd (ψ i)).1) ht
    (fun i => (hd (ψ i)).2.1)
  let φ := fun i => ψ i + N
  have hφ : StrictMono φ := fun _ _ h => Nat.add_lt_add_right (hψ h) _
  have hm' : ∀ᶠ i in atTop, MeasurePreserving ((m ∘ ψ) i) volume volume :=
    Eventually.of_forall fun i => hm (ψ i)
  have ht' : Tendsto (fun i => Metric.hausdorffDist K
      (Dlevel s u v (F ∘ φ) (Z ∘ ψ) (m ∘ ψ) v i)) atTop (𝓝 0) := ht
  have hv := limit_volume hs h (hF.comp hφ.tendsto_atTop) hm' hk ht'
  refine ⟨φ,Z ∘ ψ,m ∘ ψ,K,hφ,fun i => hm (ψ i),⟨hk.compact,hk.convex,by rw [hv];norm_num⟩,
    h₀,hv,ht',?_,?_⟩
  · intro P R hp hr hsum
    exact dual_limsup hs h (hF.comp hφ.tendsto_atTop) hm' hk ht' hp hr hsum
  intro P J p g k hp hj hm h₁ h₂ h₃
  exact surface_limsup hs h (hF.comp hφ.tendsto_atTop) hm' hk ht' hp hj hm h₁ h₂ h₃

end Planar.LH
