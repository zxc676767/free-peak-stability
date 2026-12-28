import OUAll
import ORFinal

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON Ref OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {s E : ℝ} {g : Dir (m+2) → ℝ} {η δ : ℕ → ℝ}
  {R : ℕ → Trial m}

theorem midpoint_energy (hR : Recovery K 0 2 g E η R) :
    Tendsto (fun j => Q (OQ.mid (R j).A (R j).B) (R j).A (R j).B/(η j)^2)
      atTop (𝓝 E) := by
  have ht : (1/2:ℝ)∈Ioo 0 1 := by constructor <;> norm_num
  refine (hR.energy_limit (fun _ => ht)).congr' (Eventually.of_forall fun j => ?_)
  have ha := (R j).G.H.left
  have hb := (R j).G.H.right
  have hh : Diff (R j).A (R j).B (R j).A (R j).B 1 := fun _ => (one_mul _).symm
  dsimp only
  rw [OQ.mid,identify ha hb ha hb hh zero_lt_one ht,OQ.energy,OQ.energy,one_pow,div_one]

/-- A single prescribed-step recovery sequence and its genuine density
families. For all large j the exact sections, probability normalization
and variance asymptotics hold for the same choice of family. -/
theorem realize (h : OP.Aligned K S T H δ g)
    (hη : ∀ j, η j∈Ioo (0:ℝ) 1) (h₀ : Tendsto η atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∃ (R : ℕ → Trial m) (F : ℕ → ℝ → Space (m+2) → ℝ),
      Recovery K 0 2 g (relaxed K g) η R ∧
      Tendsto (fun j => Q (OQ.mid (R j).A (R j).B) (R j).A (R j).B/(η j)^2)
        atTop (𝓝 (relaxed K g)) ∧
      ∀ᶠ j in atTop,
        let Z := OQ.mid (R j).A (R j).B
        let W := (2:ℝ) • (R j).B
        (∀ τ>0, Law s (F j τ) ∧ (∀ y≥0, level (F j τ) y=Ref.T s y • Z+τ • W) ∧
          M (F j τ)=1/(∫ y in Ioi (0:ℝ), Real.exp (-y)*volume.real (Ref.T s y • Z+τ • W))) ∧
        Tendsto (fun τ => V.errorV s (F j τ)/τ^2) (𝓝[>] 0)
          (𝓝 (Q Z (R j).A (R j).B)) := by
  obtain ⟨R,hR⟩ := recovery h.body (good_two h.square) (attain h).2 hη h₀
  have ha := fun j => (R j).G.H.left
  have hb := fun j => (R j).G.H.right
  have ht : (1/2:ℝ)∈Ioo 0 1 := by constructor <;> norm_num
  have hm := hR.nearA.same hR.nearB h.body ha hb (Ioo_subset_Icc_self ht)
  have hc := centers h.body h.center (fun j => middle (ha j) (hb j)) hm
  have hd (j) : (2:ℝ) • (R j).B = (1-(1/2:ℝ))⁻¹ • (R j).B := by norm_num
  obtain ⟨F,hF⟩ := choose_eventual _ (hc.mono fun j hj =>
    density_realization (ha j) (hb j) ht (show OQ.mid (R j).A (R j).B = _ from rfl)
      (hd j) (interior_subset hj) hs)
  exact ⟨R,F,hR,midpoint_energy hR,hF⟩

private theorem small_steps {P : ℕ → ℝ → ℝ} {V : ℕ → ℝ}
    (hη : ∀ j, 0<η j) (h₀ : Tendsto η atTop (𝓝 0))
    (hV : Tendsto (fun j => V j/(η j)^2) atTop (𝓝 E))
    (hP : ∀ᶠ j in atTop,
      Tendsto (fun τ => P j τ/τ^2) (𝓝[>] 0) (𝓝 (V j)))
    {L : ℕ → ℝ} (hL : ∀ j, 0<L j) :
    ∃ τ : ℕ → ℝ, (∀ j, τ j∈Ioo (0:ℝ) (L j)) ∧ Tendsto τ atTop (𝓝 0) ∧
      Tendsto (fun j => P j (τ j)/(τ j*η j)^2) atTop (𝓝 E) := by
  let H := fun j => Tendsto (fun τ => P j τ/τ^2) (𝓝[>] 0) (𝓝 (V j))
  have pick (j : ℕ) : ∃ u∈Ioo (0:ℝ) (min (L j) (η j)),
      H j → dist (P j u/(u*η j)^2) (V j/(η j)^2)<η j := by
    have hs := lt_min (hL j) (hη j)
    by_cases hj : H j
    · have hi := Metric.tendsto_nhds.mp (hj.div_const ((η j)^2)) (η j) (hη j)
      have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), u<min (L j) (η j) :=
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)
      obtain ⟨u,hu,hu',hu''⟩ :=
        ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0<u from self_mem_nhdsWithin).and (hp.and hi)).exists
      refine ⟨u,⟨hu,hu'⟩,fun _ => ?_⟩
      rw [mul_pow,←div_div]
      exact hu''
    obtain ⟨u,h₁,h₂⟩ := exists_between hs
    exact ⟨u,⟨h₁,h₂⟩,fun h => (hj h).elim⟩
  choose τ hτ he using pick
  refine ⟨τ,fun j => ⟨(hτ j).1,(lt_min_iff.mp (hτ j).2).1⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
      (fun j => (hτ j).1.le) (fun j => (lt_min_iff.mp (hτ j).2).2.le),?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hP,h₀.eventually_lt_const (half_pos hε),
    Metric.tendsto_nhds.mp hV (ε/2) (half_pos hε)] with j hj hj' hj''
  exact lt_of_le_of_lt (dist_triangle _ _ _)
    ((add_lt_add ((he j hj).trans hj') hj'').trans_eq (add_halves ε))

/-- A single diagonal of genuine densities realizes the relaxed
coefficient. The extra scale can be chosen below any positive ceilings. -/
theorem realize_diagonal (h : OP.Aligned K S T H δ g)
    (hη : ∀ j, η j∈Ioo (0:ℝ) 1) (h₀ : Tendsto η atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s) {L : ℕ → ℝ} (hL : ∀ j, 0<L j) :
    ∃ (R : ℕ → Trial m) (τ : ℕ → ℝ) (F : ℕ → Space (m+2) → ℝ),
      Recovery K 0 2 g (relaxed K g) η R ∧
      (∀ j, τ j∈Ioo (0:ℝ) (L j)) ∧ Tendsto τ atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, Law s (F j) ∧ ∀ y≥0,
        level (F j) y = Ref.T s y • OQ.mid (R j).A (R j).B +
          τ j • ((2:ℝ) • (R j).B)) ∧
      Tendsto (fun j => V.errorV s (F j)/(τ j*η j)^2) atTop (𝓝 (relaxed K g)) := by
  obtain ⟨R,G,hR,hV,hG⟩ := realize h hη h₀ hs
  obtain ⟨τ,hτ,hτ',he⟩ := small_steps (P:=fun j u => V.errorV s (G j u))
    (fun j => (hη j).1) h₀ hV (hG.mono fun _ hj => hj.2) hL
  refine ⟨R,τ,fun j => G j (τ j),hR,hτ,hτ',?_,he⟩
  filter_upwards [hG] with j hj
  exact ⟨(hj.1 _ (hτ j).1).1,(hj.1 _ (hτ j).1).2.1⟩

end Planar.OU