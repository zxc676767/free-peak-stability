import OQNear
import OQJet

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

theorem polynomial (ha : PR.Solid A) (hb : PR.Solid B) :
    ∃ P : Polynomial ℝ, P.natDegree≤n ∧ ∀ t∈Icc (0:ℝ) 1,
      P.eval t=volume.real (ON.segment A B t) := by
  obtain ⟨U,hu,hU⟩ := sequence ha
  obtain ⟨V,hv,hV⟩ := sequence hb
  choose P hp hP using fun j =>
    show ∃ P : Polynomial ℝ, P.natDegree≤n ∧ ∀ t∈Icc (0:ℝ) 1,
      P.eval t=volume.real (ON.segment (U j) (V j) t) from by
        obtain ⟨ι,hι,L,h,w,H⟩ := common (hu j).1 (hv j).1 (hu j).2.1 (hv j).2.1
        exact H.polynomial_path
  have hm (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : Tendsto (fun j => (P j).eval t) atTop
      (𝓝 (volume.real (ON.segment A B t))) := by
    simp_rw [fun j => hP j t ht]
    exact (hU.mix hV ha hb (fun j => (hu j).1) (fun j => (hv j).1) ht).mass (stable ha hb ht)
      (fun j => stable (hu j).1 (hv j).1 ht)
  obtain ⟨Q,hq,hQ⟩ := jet_exists (Icc_infinite zero_lt_one) hp hm
  exact ⟨Q,hq,fun t ht => tendsto_nhds_unique (hQ (fun _ => t) t tendsto_const_nhds).1 (hm t ht)⟩

def path (A B : Set (Space n)) : Polynomial ℝ :=
  if h : PR.Solid A ∧ PR.Solid B then (polynomial h.1 h.2).choose else 0

theorem degree (ha : PR.Solid A) (hb : PR.Solid B) : (path A B).natDegree≤n := by
  rw [path,dif_pos (And.intro ha hb)]
  exact (polynomial ha hb).choose_spec.1

theorem value (ha : PR.Solid A) (hb : PR.Solid B) (ht : t∈Icc (0:ℝ) 1) :
    (path A B).eval t=volume.real (ON.segment A B t) := by
  rw [path,dif_pos (And.intro ha hb)]
  exact (polynomial ha hb).choose_spec.2 t ht

theorem pos (ha : PR.Solid A) (hb : PR.Solid B) (ht : t∈Icc (0:ℝ) 1) :
    0<(path A B).eval t := (value ha hb ht).symm ▸ (stable ha hb ht).pos

theorem path_jet (ha : PR.Solid A) (hb : PR.Solid B)
    (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j)) (hU : Near A U) (hV : Near B V) :
    Jet (fun j => path (U j) (V j)) (path A B) := by
  refine jet (Icc_infinite zero_lt_one) (fun j => degree (hu j) (hv j)) ?_
  intro t ht
  simp_rw [value ha hb ht,fun j => value (hu j) (hv j) ht]
  exact (hU.mix hV ha hb hu hv ht).mass (stable ha hb ht) (fun j => stable (hu j) (hv j) ht)

variable {m : ℕ} {X Y : Set (Space (m+2))}

theorem data_path (G : Data X Y) : G.P=path X Y := by
  exact G.P.eq_of_infinite_eval_eq _ <| (Icc_infinite zero_lt_one).mono fun t ht =>
    (G.path t ht).trans (value G.H.left G.H.right ht).symm

def energy (X Y : Set (Space (m+2))) (δ t : ℝ) := ON.curvature m (path X Y) t/δ^2

theorem data_energy (G : Data X Y) (δ : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    G.energy δ t=energy X Y δ t := by
  rw [G.energy_eq _ ht,data_path,energy]

end Planar.OQ
