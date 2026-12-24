import Shepp.Small.Fast

/-!
# The certificate for six magnitudes

For six magnitudes `Fd b ≤ 1` is false in general. True is `Fd b + 2 * A ≤ 3`, where `A` is the mean
of `Fd` over the 20 choices of three of the six magnitudes. Multiplied by 1920 this follows from a
bound for the total weight of `big ++ small`: all triples of the six magnitudes, one of each pair of
reversed orders, with weight 2, and the triples of each choice of three magnitudes with weight 96.

The tree was found by a search outside Lean and is not trusted: the kernel evaluates `go`, and
`weight_le_of_go` proves what that means. The corners at the root are computed block by block, with
all 60 orders packed into one number from the start (`col`, `pkL_digs`).
-/

open Finset

namespace Shepp.Small.Fast

/-- The orders of `1, …, 5` up to the reversal `c ↦ 6 - c`. -/
def half5 : List (List ℤ) :=
  [[1, 2, 3, 4, 5], [1, 2, 3, 5, 4], [1, 2, 4, 3, 5], [1, 2, 4, 5, 3], [1, 2, 5, 3, 4],
   [1, 2, 5, 4, 3], [1, 3, 2, 4, 5], [1, 3, 2, 5, 4], [1, 3, 4, 2, 5], [1, 3, 4, 5, 2],
   [1, 3, 5, 2, 4], [1, 3, 5, 4, 2], [1, 4, 2, 3, 5], [1, 4, 2, 5, 3], [1, 4, 3, 2, 5],
   [1, 4, 3, 5, 2], [1, 4, 5, 2, 3], [1, 4, 5, 3, 2], [1, 5, 2, 3, 4], [1, 5, 2, 4, 3],
   [1, 5, 3, 2, 4], [1, 5, 3, 4, 2], [1, 5, 4, 2, 3], [1, 5, 4, 3, 2], [2, 1, 3, 4, 5],
   [2, 1, 3, 5, 4], [2, 1, 4, 3, 5], [2, 1, 4, 5, 3], [2, 1, 5, 3, 4], [2, 1, 5, 4, 3],
   [2, 3, 1, 4, 5], [2, 3, 1, 5, 4], [2, 3, 4, 1, 5], [2, 3, 4, 5, 1], [2, 3, 5, 1, 4],
   [2, 3, 5, 4, 1], [2, 4, 1, 3, 5], [2, 4, 1, 5, 3], [2, 4, 3, 1, 5], [2, 4, 3, 5, 1],
   [2, 4, 5, 1, 3], [2, 4, 5, 3, 1], [2, 5, 1, 3, 4], [2, 5, 1, 4, 3], [2, 5, 3, 1, 4],
   [2, 5, 3, 4, 1], [2, 5, 4, 1, 3], [2, 5, 4, 3, 1], [3, 1, 2, 4, 5], [3, 1, 2, 5, 4],
   [3, 1, 4, 2, 5], [3, 1, 4, 5, 2], [3, 1, 5, 2, 4], [3, 1, 5, 4, 2], [3, 2, 1, 4, 5],
   [3, 2, 1, 5, 4], [3, 2, 4, 1, 5], [3, 2, 4, 5, 1], [3, 2, 5, 1, 4], [3, 2, 5, 4, 1]]

/-- Three magnitudes to be removed one after the other, given by their places. -/
def removals : List (ℕ × ℕ × ℕ) :=
  [(2, 1, 0), (3, 1, 0), (3, 2, 0), (3, 2, 1), (4, 1, 0), (4, 2, 0), (4, 2, 1), (4, 3, 0),
   (4, 3, 1), (4, 3, 2), (5, 1, 0), (5, 2, 0), (5, 2, 1), (5, 3, 0), (5, 3, 1), (5, 3, 2),
   (5, 4, 0), (5, 4, 1), (5, 4, 2), (5, 4, 3)]

/-- Insert zeros at the places of three removed magnitudes, then take suffix sums. -/
def ins3 (t : ℕ × ℕ × ℕ) (l : List ℤ) : List ℤ := sfx (ins 0 t.1 (ins 0 t.2.1 (ins 0 t.2.2 l)))

/-- The four forms of a triple before taking suffix sums. -/
def pre (m i : ℕ) (s r : List ℤ) : List (List ℤ) :=
  [ins 0 i s, ins 1 i (s.map fun a => -a), ins 0 i (List.zipWith (· * ·) s r),
    ins 0 i (List.zipWith (fun a c => a * ((m : ℤ) + 1 - c)) s r)]

/-- The triples of six magnitudes. -/
def big : List Item :=
  (List.range 6).flatMap fun i => (signs 5).flatMap fun s => half5.map fun r => (2, forms 5 i s r)

/-- The triples of all choices of three out of six magnitudes. -/
def small : List Item :=
  removals.flatMap fun t => (List.range 3).flatMap fun i =>
    (signs 2).map fun s => (96, (pre 2 i s [1, 2]).map (ins3 t))

/-! ### Packing the orders -/

/-- `l + B * l'`, entry by entry. -/
def lc (B : ℤ) (l l' : List ℤ) : List ℤ := List.zipWith (fun a b => a + B * b) l l'

/-- `1` in every digit, one digit for each order. -/
def oneP (w : ℕ) : List (List ℤ) → ℤ
  | [] => 0
  | _ :: H => 1 + ((2 ^ w : ℕ) : ℤ) * oneP w H

/-- The five entries of all orders, packed. -/
def ranksP (w m : ℕ) : List (List ℤ) → List ℤ
  | [] => List.replicate m 0
  | r :: H => lc ((2 ^ w : ℕ) : ℤ) r (ranksP w m H)

/-- The coefficient at the corner `c` of the form `φ`, for packed orders `R` with unit `u`. -/
def coefP (m i c : ℕ) (u : ℤ) (s R : List ℤ) : ℕ → ℤ
  | 0 => (sfx (ins 0 i s)).getD c 0 * u
  | 1 => (sfx (ins 1 i (s.map fun a => -a))).getD c 0 * u
  | 2 => (sfx (ins 0 i (List.zipWith (· * ·) s R))).getD c 0
  | _ => (sfx (ins 0 i (List.zipWith (fun a c => a * (((m : ℤ) + 1) * u - c)) s R))).getD c 0

theorem length_lc {B : ℤ} {l l' : List ℤ} (h : l.length = l'.length) :
    (lc B l l').length = l.length := by simp [lc, h]

theorem getD_lc (B : ℤ) : ∀ {l l' : List ℤ} (c : ℕ), l.length = l'.length →
    (lc B l l').getD c 0 = l.getD c 0 + B * l'.getD c 0
  | [], [], c, _ => by simp [lc]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: l', 0, _ => by simp [lc]
  | a :: l, b :: l', c + 1, h => by
    have := getD_lc B c (l := l) (l' := l') (by simpa using h)
    simpa [lc] using this

theorem sfx_lc (B : ℤ) : ∀ {l l' : List ℤ}, l.length = l'.length →
    sfx (lc B l l') = lc B (sfx l) (sfx l')
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: l', h => by
    have h' : l.length = l'.length := by simpa using h
    have h1 := sfx_lc B h'
    have h2 := getD_lc B 0 (l := sfx l) (l' := sfx l') (by rw [length_sfx, length_sfx, h'])
    simp only [lc, List.zipWith_cons_cons, sfx] at h1 h2 ⊢
    rw [h1]
    simp only [List.headD_eq_getD, h2]
    congr 1
    ring

theorem ins_lc (B : ℤ) : ∀ (i : ℕ) {l l' : List ℤ}, l.length = l'.length →
    ins 0 i (lc B l l') = lc B (ins 0 i l) (ins 0 i l')
  | 0, _, _, _ => by simp [ins, lc]
  | _ + 1, [], [], _ => by simp [ins, lc]
  | _ + 1, [], _ :: _, h => by simp at h
  | _ + 1, _ :: _, [], h => by simp at h
  | i + 1, a :: l, b :: l', h => by
    have := ins_lc B i (l := l) (l' := l') (by simpa using h)
    simp only [lc, List.zipWith_cons_cons, ins] at this ⊢
    rw [this]

theorem zip_lc (B : ℤ) : ∀ s r r' : List ℤ, List.zipWith (· * ·) s (lc B r r')
    = lc B (List.zipWith (· * ·) s r) (List.zipWith (· * ·) s r')
  | [], _, _ => by simp [lc]
  | _ :: _, [], _ => by simp [lc]
  | _ :: _, _ :: _, [] => by simp [lc]
  | a :: s, b :: r, c :: r' => by
    have := zip_lc B s r r'
    simp only [lc, List.zipWith_cons_cons] at this ⊢
    rw [this]
    congr 1; ring

theorem zip_lc' (B M u u' : ℤ) : ∀ s r r' : List ℤ,
    List.zipWith (fun a c => a * (M * (u + B * u') - c)) s (lc B r r')
      = lc B (List.zipWith (fun a c => a * (M * u - c)) s r)
        (List.zipWith (fun a c => a * (M * u' - c)) s r')
  | [], _, _ => by simp [lc]
  | _ :: _, [], _ => by simp [lc]
  | _ :: _, _ :: _, [] => by simp [lc]
  | a :: s, b :: r, c :: r' => by
    have := zip_lc' B M u u' s r r'
    simp only [lc, List.zipWith_cons_cons] at this ⊢
    rw [this]
    congr 1; ring

theorem coefP_add (m i c : ℕ) (B u u' : ℤ) {s r r' : List ℤ} (h : r.length = r'.length) (φ : ℕ) :
    coefP m i c (u + B * u') s (lc B r r') φ
      = coefP m i c u s r φ + B * coefP m i c u' s r' φ := by
  match φ with
  | 0 => simp only [coefP]; ring
  | 1 => simp only [coefP]; ring
  | 2 =>
    simp only [coefP]
    rw [zip_lc, ins_lc _ _ (by simp [h]), sfx_lc _ (by simp [length_ins, h]),
      getD_lc _ _ (by simp [length_sfx, length_ins, h])]
  | _ + 3 =>
    simp only [coefP]
    rw [zip_lc', ins_lc _ _ (by simp [h]), sfx_lc _ (by simp [length_ins, h]),
      getD_lc _ _ (by simp [length_sfx, length_ins, h])]

theorem coefP_one (m i c : ℕ) (s r : List ℤ) {φ : ℕ} (hφ : φ < 4) :
    coefP m i c 1 s r φ = ((forms m i s r).getD φ []).getD c 0 := by
  interval_cases φ <;> simp [coefP, forms]

theorem length_ranksP {w m : ℕ} : ∀ {H : List (List ℤ)}, (∀ r ∈ H, r.length = m) →
    (ranksP w m H).length = m
  | [], _ => by simp [ranksP]
  | r :: H, h => by
    have h1 := h r List.mem_cons_self
    have h2 := length_ranksP (w := w) fun r hr => h r (List.mem_cons_of_mem _ hr)
    rw [ranksP, length_lc (by rw [h1, h2]), h1]

/-- Packing the orders first gives the packed digits. -/
theorem pkL_orders {w m o i c φ : ℕ} (hφ : φ < 4) (s : List ℤ) : ∀ H : List (List ℤ),
    (∀ r ∈ H, r.length = m) →
    (∀ r ∈ H, |((forms m i s r).getD φ []).getD c 0| ≤ (o : ℤ)) →
    ((pkL w (H.map fun r => (((forms m i s r).getD φ []).getD c 0 + (o : ℤ)).toNat) : ℕ) : ℤ)
      = coefP m i c (oneP w H) s (ranksP w m H) φ + o * oneP w H
  | [], _, _ => by
    have h := coefP_add m i c 1 0 0 (s := s) (r := List.replicate m 0) (r' := List.replicate m 0)
      rfl φ
    have h0 : lc 1 (List.replicate m 0) (List.replicate m 0) = List.replicate m 0 := by simp [lc]
    rw [h0] at h
    simp only [mul_zero, add_zero, one_mul] at h
    simp only [List.map_nil, pkL, oneP, ranksP, mul_zero, add_zero]
    push_cast
    linarith
  | r :: H, hlen, hb => by
    have ih := pkL_orders (w := w) hφ s H (fun r hr => hlen r (List.mem_cons_of_mem _ hr))
      fun r hr => hb r (List.mem_cons_of_mem _ hr)
    have h1 := abs_le.1 (hb r List.mem_cons_self)
    have h2 := length_ranksP (w := w) fun r hr => hlen r (List.mem_cons_of_mem _ hr)
    simp only [List.map_cons, pkL, oneP, ranksP]
    rw [coefP_add _ _ _ _ _ _ (by rw [hlen r List.mem_cons_self, h2]), coefP_one _ _ _ _ _ hφ]
    push_cast at ih ⊢
    rw [ih, Int.toNat_of_nonneg (by linarith)]
    ring

/-! ### Bounds for the coefficients -/

theorem mem_ins {a x : ℤ} : ∀ {i : ℕ} {l : List ℤ}, x ∈ ins a i l → x = a ∨ x ∈ l
  | 0, _, h => List.mem_cons.1 h
  | _ + 1, [], h => Or.inl (by simpa [ins] using h)
  | i + 1, c :: l, h => by
    rcases List.mem_cons.1 h with h | h
    · exact Or.inr (by simp [h])
    · rcases mem_ins h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem sfx_bound {b : ℤ} (hb : 0 ≤ b) : ∀ {l : List ℤ}, (∀ a ∈ l, |a| ≤ b) →
    ∀ a ∈ sfx l, |a| ≤ l.length * b
  | [], _, a, ha => by simp [sfx] at ha
  | c :: l, h, a, ha => by
    have ih := sfx_bound hb fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hc := h c List.mem_cons_self
    rw [List.length_cons]
    push_cast
    rcases List.mem_cons.1 ha with rfl | ha
    · have h1 : |(sfx l).headD 0| ≤ l.length * b := by
        cases hl : sfx l with
        | nil => simp; positivity
        | cons d t => exact ih d (by rw [hl]; exact List.mem_cons_self)
      have := abs_add_le c ((sfx l).headD 0)
      linarith
    · have := ih a ha
      linarith

theorem abs_signs {m : ℕ} : ∀ s ∈ signs m, ∀ a ∈ s, |a| = 1 := by
  induction m with
  | zero => intro s hs; simp [signs] at hs; simp [hs]
  | succ m ih =>
    intro s hs a ha
    simp only [signs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain ⟨l, hl, rfl | rfl⟩ := hs <;> rcases List.mem_cons.1 ha with rfl | ha
    · simp
    · exact ih l hl a ha
    · simp
    · exact ih l hl a ha

theorem abs_zipWith {F : ℤ → ℤ → ℤ} {b : ℤ} : ∀ {s r : List ℤ},
    (∀ a ∈ s, ∀ c ∈ r, |F a c| ≤ b) → ∀ x ∈ List.zipWith F s r, |x| ≤ b := by
  intro s r h x hx
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_zipWith]
  exact h _ (List.getElem_mem _) _ (List.getElem_mem _)

theorem forms_bound {m i : ℕ} {s r : List ℤ} (hs : s ∈ signs m) (hr : r.length = m)
    (hr' : ∀ a ∈ r, 0 ≤ a ∧ a ≤ m + 1) :
    ∀ f ∈ forms m i s r, f.length = m + 1 ∧ ∀ a ∈ f, |a| ≤ (((m + 1) * (m + 1) : ℕ) : ℤ) := by
  intro f hf
  refine ⟨length_forms (length_signs s hs) hr f hf, fun a ha => ?_⟩
  have hs1 := abs_signs s hs
  have aux : ∀ (e : ℤ) (l : List ℤ), |e| ≤ m + 1 → l.length = m → (∀ a ∈ l, |a| ≤ (m : ℤ) + 1) →
      a ∈ sfx (ins e i l) → |a| ≤ (((m + 1) * (m + 1) : ℕ) : ℤ) := by
    intro e l he hl h ha
    have := sfx_bound (b := (m : ℤ) + 1) (by positivity) (l := ins e i l) (fun x hx => by
      rcases mem_ins hx with rfl | hx
      · exact he
      · exact h x hx) a ha
    rw [length_ins, hl] at this
    push_cast at this ⊢
    exact this
  have hm : (1 : ℤ) ≤ m + 1 := by have := Int.natCast_nonneg m; omega
  have h0 : |(0 : ℤ)| ≤ m + 1 := by simp; positivity
  have h1 : |(1 : ℤ)| ≤ m + 1 := by simp
  simp only [forms, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact aux _ _ h0 (length_signs s hs) (fun x hx => by rw [hs1 x hx]; exact hm) ha
  · refine aux _ _ h1 (by rw [List.length_map, length_signs s hs]) (fun x hx => ?_) ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [abs_neg, hs1 y hy]; exact hm
  · refine aux _ _ h0 (by simp [length_signs s hs, hr]) (abs_zipWith fun x hx y hy => ?_) ha
    rw [abs_mul, hs1 x hx, one_mul, abs_le]
    have := hr' y hy; constructor <;> linarith
  · refine aux _ _ h0 (by simp [length_signs s hs, hr]) (abs_zipWith fun x hx y hy => ?_) ha
    rw [abs_mul, hs1 x hx, one_mul, abs_le]
    have := hr' y hy; constructor <;> linarith

theorem half5_spec : ∀ r ∈ half5, r.length = 5 ∧ ∀ a ∈ r, 0 ≤ a ∧ a ≤ ((5 : ℕ) : ℤ) + 1 := by
  decide +kernel

theorem mem_big {it : Item} (h : it ∈ big) :
    ∃ i, ∃ s ∈ signs 5, ∃ r ∈ half5, it = (2, forms 5 i s r) := by
  simp only [big, List.mem_flatMap, List.mem_map] at h
  obtain ⟨i, _, s, hs, r, hr, rfl⟩ := h
  exact ⟨i, s, hs, r, hr, rfl⟩

theorem shape_big : Shape 6 36 big := by
  intro it hit
  obtain ⟨i, s, hs, r, hr, rfl⟩ := mem_big hit
  exact ⟨rfl, forms_bound hs (half5_spec r hr).1 (half5_spec r hr).2⟩

theorem shape_small : Shape 6 36 small := by
  unfold Shape
  decide +kernel

theorem shape_all : Shape 6 36 (big ++ small) := fun it hit =>
  (List.mem_append.1 hit).elim (shape_big it) (shape_small it)

theorem length_half5 : half5.length = 60 := by decide +kernel

theorem length_signs5 : (signs 5).length = 32 := by decide +kernel

theorem length_big : big.length = 11520 := by
  simp [big, List.length_flatMap, length_half5, length_signs5]

theorem length_small : small.length = 240 := by decide +kernel

theorem weights_all : (big ++ small).map Prod.fst
    = List.replicate 11520 2 ++ List.replicate 240 96 := by
  have h1 : big.map Prod.fst = List.replicate 11520 2 := by
    refine List.eq_replicate_iff.2 ⟨by rw [List.length_map, length_big], fun a ha => ?_⟩
    obtain ⟨it, hit, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i, s, _, r, _, rfl⟩ := mem_big hit
    rfl
  have h2 : small.map Prod.fst = List.replicate 240 96 := by decide +kernel
  rw [List.map_append, h1, h2]

/-! ### The packed corners -/

/-- The digits of the form `φ` of all triples of six magnitudes at the corner `c`, packed. -/
def colBig (u : ℤ) (R : List ℤ) (c φ : ℕ) : ℕ :=
  pkL (16 * 60 * 32) ((List.range 6).map fun i =>
    pkL (16 * 60) ((signs 5).map fun s => (coefP 5 i c u s R φ + 36 * u).toNat))

/-- All digits at the corner `c`. -/
def col (u : ℤ) (R : List ℤ) (c : ℕ) : ℕ :=
  pkL (16 * 11760) ((List.range 4).map fun φ =>
    colBig u R c φ + 2 ^ (16 * 11520) * pkL 16 (small.map (dig 36 c φ)))

theorem pkL_big (c : ℕ) {φ : ℕ} (hφ : φ < 4) : pkL 16 (big.map (dig 36 c φ))
    = colBig (oneP 16 half5) (ranksP 16 5 half5) c φ := by
  have h1 : big.map (dig 36 c φ) = (List.range 6).flatMap fun i => (signs 5).flatMap fun s =>
      half5.map fun r => (((forms 5 i s r).getD φ []).getD c 0 + ((36 : ℕ) : ℤ)).toNat := by
    simp only [big, List.map_flatMap, List.map_map]
    rfl
  rw [h1, colBig, pkL_flatMap 16 (60 * 32), ← mul_assoc]
  · refine congrArg _ (List.map_congr_left fun i _ => ?_)
    rw [pkL_flatMap 16 60 _ _ fun s _ => by rw [List.length_map, length_half5]]
    refine congrArg _ (List.map_congr_left fun s hs => ?_)
    have h2 := pkL_orders (w := 16) (m := 5) (o := 36) (i := i) (c := c) hφ s half5
      (fun r hr => (half5_spec r hr).1) fun r hr => by
        have hb := forms_bound (i := i) hs (half5_spec r hr).1 (half5_spec r hr).2
        have hS : Shape 6 36 [(2, forms 5 i s r)] := by
          intro it hit
          obtain rfl := List.mem_singleton.1 hit
          exact ⟨rfl, hb⟩
        exact coeff_bound hS List.mem_cons_self φ c
    rw [← Int.toNat_natCast (pkL 16 _), h2]
    rfl
  · intro i _
    simp [List.length_flatMap, length_half5, length_signs5]

theorem pkL_digs (c : ℕ) : pkL 16 (digs 36 (big ++ small) c)
    = col (oneP 16 half5) (ranksP 16 5 half5) c := by
  rw [digs, pkL_flatMap 16 11760, col]
  · refine congrArg _ (List.map_congr_left fun φ hφ => ?_)
    rw [List.map_append, pkL_append, pkL_big c (List.mem_range.1 hφ), List.length_map, length_big]
  · intro φ _
    rw [List.length_map, List.length_append, length_big, length_small]

/-! ### The kernel check -/

def tree6 : Tree :=
  .node 0 5 1 1 (.node 1 5 1 1 (.node 0 3 1 1 (.node 3 5 1 1 (.node 2 5 1 2 (.node 0 5 1 2 (.node
  1 5 1 2 (.node 0 4 1 1 (.node 1 4 1 1 (.node 0 5 1 2 (.node 2 4 1 1 (.node 0 2 1 1 (.node 1 3 1
  1 (.node 1 4 1 1 (.node 0 4 1 2 .leaf .leaf) .leaf) .leaf) (.node 1 4 1 1 .leaf .leaf)) (.node
  1 3 1 1 .leaf .leaf)) (.node 2 4 1 1 (.node 1 3 1 1 (.node 0 2 1 1 (.node 2 5 1 1 .leaf (.node
  1 4 1 1 (.node 0 1 1 1 (.node 3 4 1 1 (.node 4 5 1 1 .leaf (.node 2 4 1 1 (.node 0 4 1 3 (.node
  4 5 3 1 .leaf (.node 1 4 1 4 (.node 3 4 1 1 (.node 2 4 1 1 (.node 0 4 1 9 (.node 4 5 6 1 .leaf
  (.node 2 4 1 1 (.node 1 4 1 1 (.node 4 5 3 1 .leaf (.node 0 4 1 4 (.node 1 4 1 3 (.node 2 4 1 1
  (.node 3 4 1 1 (.node 4 5 2 1 .leaf (.node 2 4 1 1 (.node 1 4 1 1 (.node 4 5 1 1 .leaf (.node 0
  4 1 1 .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf)
  .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf) (.node 0 2 1 1 (.node 2 5 1 1 .leaf
  (.node 1 4 1 1 (.node 3 4 1 1 .leaf .leaf) .leaf)) .leaf)) (.node 1 3 1 1 (.node 2 3 1 1 .leaf
  .leaf) .leaf))) (.node 0 5 1 2 (.node 1 3 1 1 (.node 3 4 1 1 .leaf .leaf) .leaf) (.node 1 3 1 1
  (.node 3 4 1 1 .leaf (.node 2 4 1 1 .leaf .leaf)) (.node 2 4 2 1 .leaf (.node 1 2 1 1 .leaf
  .leaf))))) (.node 1 3 1 1 (.node 0 2 1 1 (.node 2 4 1 1 .leaf (.node 2 3 1 1 (.node 1 4 1 1
  .leaf (.node 0 1 1 1 (.node 2 4 1 1 .leaf (.node 1 2 1 1 (.node 0 2 1 1 (.node 3 4 1 1 .leaf
  (.node 0 2 1 1 (.node 2 4 1 1 .leaf .leaf) .leaf)) .leaf) .leaf)) .leaf)) .leaf)) .leaf) (.node
  2 4 1 1 .leaf (.node 0 2 1 1 (.node 1 4 1 1 .leaf .leaf) .leaf)))) (.node 0 4 1 1 (.node 1 4 1
  1 (.node 4 5 1 1 (.node 0 2 1 1 (.node 3 5 1 1 .leaf (.node 1 2 1 1 (.node 2 4 1 1 .leaf .leaf)
  .leaf)) (.node 1 5 1 1 .leaf .leaf)) (.node 2 4 1 1 (.node 0 2 1 1 (.node 1 2 1 1 (.node 3 4 2
  1 (.node 4 5 1 1 (.node 3 4 1 1 (.node 2 3 1 1 .leaf .leaf) .leaf) (.node 1 4 1 1 (.node 0 4 1
  2 (.node 3 5 1 2 .leaf (.node 1 3 2 1 (.node 2 4 1 2 (.node 3 4 1 1 (.node 4 5 9 1 .leaf (.node
  0 4 1 6 (.node 1 4 1 9 (.node 2 4 1 2 (.node 3 4 1 2 (.node 4 5 6 1 .leaf (.node 0 4 1 3 (.node
  3 4 1 2 (.node 1 4 1 8 (.node 2 4 1 1 (.node 4 5 2 1 .leaf (.node 0 4 1 3 .leaf .leaf)) .leaf)
  .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf)) (.node 0 3 1 2 (.node
  1 5 1 1 .leaf .leaf) .leaf)) (.node 2 5 1 1 .leaf (.node 1 3 1 1 .leaf .leaf)))) .leaf) (.node
  1 3 1 1 (.node 4 5 1 1 .leaf (.node 3 4 1 1 (.node 1 4 1 4 (.node 0 4 1 4 (.node 2 4 1 6 (.node
  4 5 6 1 .leaf (.node 0 4 1 7 .leaf .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf)) (.node 1 3 1 1
  (.node 3 5 1 1 .leaf (.node 0 4 1 2 (.node 1 4 1 4 (.node 4 5 1 1 .leaf .leaf) .leaf) .leaf))
  .leaf)) (.node 1 3 1 1 (.node 3 5 1 1 .leaf (.node 0 2 1 1 .leaf .leaf)) (.node 1 2 1 1 .leaf
  .leaf)))) (.node 0 2 1 1 (.node 1 3 1 1 (.node 3 5 1 1 .leaf (.node 3 4 1 1 .leaf .leaf))
  .leaf) (.node 1 3 1 1 (.node 4 5 1 1 .leaf .leaf) .leaf))) (.node 1 2 1 1 (.node 3 5 1 1 (.node
  2 4 1 1 .leaf .leaf) (.node 1 3 1 1 (.node 2 3 1 1 .leaf .leaf) (.node 0 2 1 1 .leaf .leaf)))
  (.node 1 3 1 1 (.node 2 3 1 2 (.node 2 4 1 1 .leaf .leaf) .leaf) .leaf)))) (.node 0 2 1 1
  (.node 1 4 1 1 (.node 2 4 1 1 (.node 4 5 1 1 (.node 1 3 1 1 (.node 1 5 1 1 .leaf (.node 0 1 1 1
  (.node 2 3 1 1 (.node 1 3 1 1 .leaf .leaf) .leaf) .leaf)) (.node 1 2 1 1 (.node 2 5 1 1 .leaf
  (.node 2 4 1 1 .leaf .leaf)) .leaf)) (.node 0 4 1 2 (.node 1 3 1 1 (.node 2 5 1 1 (.node 3 4 1
  2 (.node 1 4 1 4 (.node 1 5 1 1 .leaf (.node 0 3 1 1 .leaf .leaf)) .leaf) .leaf) (.node 3 4 1 1
  (.node 1 4 1 1 (.node 1 5 1 1 .leaf (.node 0 4 1 5 (.node 2 4 1 2 (.node 4 5 5 1 .leaf (.node 1
  4 1 4 (.node 2 4 1 1 (.node 3 4 1 1 (.node 4 5 9 1 .leaf (.node 0 4 1 4 (.node 2 4 1 2 (.node 3
  4 1 1 (.node 1 2 1 1 (.node 4 5 4 1 .leaf (.node 1 4 1 1 (.node 0 1 1 1 (.node 3 4 1 1 (.node 1
  4 1 1 (.node 4 5 2 1 .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf))
  .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf)) (.node 2 5 1 1 (.node 1 4 1 1 .leaf .leaf)
  (.node 1 2 1 1 (.node 2 3 1 1 .leaf (.node 2 4 1 3 (.node 4 5 6 1 .leaf (.node 0 4 1 7 (.node 1
  4 1 3 (.node 3 4 1 1 .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf))) (.node 1 3 1 1 (.node 2 5 1 1
  .leaf (.node 0 1 1 1 .leaf .leaf)) (.node 2 5 1 1 .leaf .leaf)))) (.node 1 3 1 1 (.node 4 5 1 1
  (.node 2 5 1 1 .leaf .leaf) (.node 0 4 1 1 .leaf .leaf)) (.node 4 5 1 1 (.node 2 5 1 1 .leaf
  .leaf) (.node 1 2 1 1 .leaf .leaf)))) (.node 1 3 1 1 (.node 2 5 1 1 .leaf (.node 3 4 1 1 .leaf
  .leaf)) (.node 1 2 1 1 .leaf .leaf))) (.node 1 4 1 1 (.node 4 5 1 1 (.node 1 3 1 1 (.node 0 5 1
  1 .leaf .leaf) .leaf) (.node 0 4 1 2 (.node 2 4 1 2 (.node 1 3 1 1 (.node 3 4 1 1 (.node 4 5 4
  1 .leaf (.node 1 4 1 4 (.node 0 5 1 1 (.node 2 5 1 1 .leaf .leaf) (.node 0 1 1 1 .leaf .leaf))
  .leaf)) .leaf) (.node 0 5 1 1 (.node 1 4 1 1 .leaf .leaf) .leaf)) (.node 1 3 1 1 (.node 0 5 1 1
  .leaf .leaf) .leaf)) (.node 1 3 1 1 (.node 0 1 1 1 (.node 4 5 1 1 .leaf .leaf) .leaf) (.node 0
  4 1 1 .leaf .leaf)))) (.node 1 3 1 1 (.node 3 4 1 1 .leaf (.node 0 5 1 1 .leaf .leaf))
  .leaf)))) (.node 2 4 1 1 (.node 0 5 1 1 (.node 1 4 1 1 (.node 0 4 1 2 (.node 4 5 1 1 (.node 2 5
  1 1 (.node 1 3 1 1 .leaf .leaf) (.node 1 3 1 1 (.node 2 3 1 1 .leaf .leaf) (.node 2 4 1 1 .leaf
  .leaf))) (.node 1 3 1 1 (.node 2 4 1 2 (.node 2 5 1 1 (.node 1 4 1 1 (.node 0 4 1 4 (.node 3 4
  1 1 (.node 4 5 2 1 .leaf (.node 1 4 1 4 (.node 4 5 1 1 .leaf (.node 3 4 1 1 (.node 0 4 1 5
  (.node 4 5 2 1 .leaf (.node 3 4 1 1 (.node 1 4 1 2 (.node 0 4 1 2 .leaf .leaf) .leaf) .leaf))
  .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) (.node 2 3 1 1 (.node 1 4 1 1 (.node 0 4 1 4 (.node
  3 4 1 1 (.node 1 4 1 4 (.node 2 4 1 2 (.node 3 4 1 2 (.node 0 4 1 5 (.node 1 4 1 2 (.node 2 4 1
  1 (.node 0 4 1 2 .leaf .leaf) .leaf) .leaf) .leaf) (.node 3 4 1 1 .leaf .leaf)) .leaf) .leaf)
  .leaf) .leaf) .leaf) (.node 1 4 1 4 (.node 0 4 1 9 (.node 2 4 1 1 (.node 3 4 1 1 .leaf .leaf)
  .leaf) .leaf) .leaf))) (.node 2 3 1 1 (.node 3 4 1 1 (.node 4 5 1 1 .leaf .leaf) (.node 3 4 1 1
  (.node 3 5 1 1 .leaf .leaf) .leaf)) (.node 2 5 1 1 (.node 4 5 1 1 .leaf .leaf) .leaf))) (.node
  2 5 1 1 (.node 1 4 1 3 (.node 4 5 3 1 .leaf (.node 3 4 1 4 (.node 0 4 1 1 .leaf .leaf) .leaf))
  .leaf) (.node 2 4 1 1 (.node 1 4 1 1 (.node 2 4 1 2 (.node 3 4 1 3 (.node 0 4 1 6 (.node 1 4 1
  4 (.node 2 3 1 1 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))) (.node 2 5 1 1
  (.node 1 3 1 1 (.node 0 1 1 1 (.node 1 5 1 1 .leaf .leaf) .leaf) .leaf) (.node 1 3 1 1 (.node 0
  1 1 1 (.node 2 3 1 1 .leaf .leaf) .leaf) (.node 0 2 1 1 .leaf .leaf)))) (.node 1 3 1 1 (.node 2
  5 1 1 (.node 3 4 1 1 (.node 4 5 1 1 .leaf .leaf) (.node 0 2 1 1 (.node 4 5 1 1 .leaf .leaf)
  (.node 4 5 1 1 .leaf .leaf))) (.node 3 4 1 1 (.node 0 2 1 1 .leaf .leaf) (.node 2 3 1 1 (.node
  3 5 2 1 .leaf (.node 1 2 1 1 .leaf .leaf)) (.node 2 4 1 1 .leaf .leaf)))) (.node 2 5 1 1 (.node
  1 5 1 1 .leaf .leaf) (.node 1 2 1 1 .leaf (.node 4 5 1 1 .leaf .leaf))))) (.node 1 4 1 1 (.node
  0 4 1 1 (.node 4 5 2 1 (.node 0 2 1 1 (.node 1 3 1 1 (.node 1 5 1 1 .leaf (.node 2 3 1 1 (.node
  0 3 1 1 .leaf .leaf) .leaf)) (.node 2 5 1 1 .leaf .leaf)) (.node 1 3 1 1 .leaf .leaf)) (.node 0
  2 1 1 (.node 1 3 1 1 (.node 2 4 1 1 (.node 3 4 1 1 (.node 0 1 1 1 (.node 2 3 1 1 (.node 1 4 1 3
  (.node 4 5 4 1 (.node 2 5 1 1 .leaf .leaf) (.node 0 4 1 8 (.node 2 4 1 2 (.node 3 4 1 2 (.node
  1 2 1 1 (.node 4 5 6 1 .leaf (.node 0 4 1 5 (.node 1 4 1 4 (.node 2 4 1 1 (.node 0 3 1 1 (.node
  3 5 1 1 .leaf (.node 1 4 1 1 (.node 0 4 1 2 .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf))
  .leaf) (.node 1 2 1 1 (.node 3 4 1 1 .leaf .leaf) .leaf)) .leaf) .leaf)) (.node 2 4 1 1 .leaf
  (.node 1 3 1 1 .leaf .leaf))) (.node 1 4 1 3 (.node 4 5 6 1 .leaf (.node 0 4 1 10 (.node 2 4 1
  2 (.node 1 2 1 1 (.node 3 4 1 1 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf)) (.node 2 4 1 2
  (.node 0 4 1 5 (.node 1 4 1 7 (.node 3 4 1 1 .leaf .leaf) .leaf) .leaf) .leaf)) (.node 0 1 1 1
  (.node 2 3 1 1 .leaf (.node 2 4 1 1 .leaf .leaf)) .leaf)) (.node 3 4 1 1 .leaf (.node 2 3 1 1
  .leaf .leaf))) (.node 1 4 1 1 (.node 2 4 1 2 (.node 0 4 1 6 (.node 3 4 1 1 (.node 4 5 5 1 .leaf
  (.node 2 4 1 1 (.node 3 4 1 3 (.node 1 4 1 4 (.node 0 4 1 4 (.node 4 5 1 1 .leaf .leaf) .leaf)
  .leaf) .leaf) .leaf)) .leaf) (.node 2 3 1 1 .leaf (.node 0 5 1 1 .leaf .leaf))) (.node 3 4 1 1
  (.node 1 2 1 1 .leaf .leaf) .leaf)) .leaf)) (.node 1 3 1 1 (.node 3 4 1 1 (.node 1 2 1 1 .leaf
  (.node 0 4 1 4 (.node 1 4 1 4 (.node 4 5 5 1 .leaf (.node 3 4 1 1 .leaf .leaf)) .leaf) .leaf))
  .leaf) (.node 0 4 1 2 (.node 1 4 1 3 (.node 2 4 1 5 (.node 3 4 1 1 .leaf .leaf) .leaf) .leaf)
  .leaf)))) (.node 1 3 1 1 (.node 0 2 1 1 (.node 2 4 1 1 .leaf (.node 1 5 1 1 .leaf (.node 2 3 1
  1 (.node 2 5 1 1 .leaf .leaf) .leaf))) .leaf) (.node 0 2 1 1 (.node 2 4 1 1 .leaf (.node 2 5 1
  1 .leaf .leaf)) .leaf))) (.node 1 3 1 1 (.node 0 2 1 1 (.node 3 4 1 1 (.node 2 5 1 1 .leaf
  (.node 2 4 1 1 .leaf .leaf)) (.node 2 3 1 1 (.node 0 3 1 1 (.node 2 5 1 1 .leaf .leaf) (.node 1
  2 1 1 .leaf .leaf)) (.node 2 5 4 3 (.node 1 3 1 1 .leaf .leaf) .leaf))) (.node 3 4 1 1 .leaf
  .leaf)) (.node 0 2 1 1 (.node 1 2 1 1 (.node 2 4 1 1 .leaf .leaf) .leaf) .leaf)))) (.node 0 5 1
  1 (.node 1 3 1 1 (.node 2 5 1 1 (.node 4 5 1 1 (.node 0 4 1 1 .leaf .leaf) (.node 3 4 1 1 .leaf
  (.node 0 3 1 2 (.node 1 4 1 1 .leaf .leaf) .leaf))) (.node 2 3 1 1 (.node 3 4 1 1 .leaf .leaf)
  (.node 0 4 1 1 (.node 1 2 1 1 .leaf .leaf) .leaf))) (.node 2 5 1 1 (.node 4 5 1 1 .leaf (.node
  1 4 1 1 .leaf .leaf)) (.node 1 4 1 1 (.node 2 3 2 1 .leaf (.node 0 2 1 1 .leaf .leaf)) (.node 1
  2 1 2 (.node 0 4 1 1 .leaf .leaf) .leaf)))) (.node 1 3 1 1 (.node 2 3 1 1 (.node 0 4 1 1 (.node
  4 5 1 1 .leaf (.node 1 4 1 1 .leaf .leaf)) (.node 0 2 1 1 .leaf .leaf)) (.node 0 2 1 1 (.node 1
  2 1 2 (.node 2 5 1 1 .leaf .leaf) (.node 0 5 1 1 .leaf .leaf)) (.node 0 4 1 1 (.node 2 5 1 1
  .leaf .leaf) .leaf))) (.node 0 2 1 1 (.node 1 4 1 1 (.node 2 3 1 1 .leaf (.node 2 5 1 1 .leaf
  .leaf)) (.node 1 2 1 1 (.node 2 3 2 1 .leaf (.node 2 5 1 1 .leaf .leaf)) .leaf)) (.node 0 4 1 1
  (.node 1 4 1 1 .leaf .leaf) .leaf)))))) (.node 2 4 1 1 (.node 1 3 1 2 (.node 0 4 1 1 (.node 1 4
  1 1 (.node 0 2 1 1 (.node 0 3 1 2 (.node 4 5 1 2 .leaf (.node 1 4 1 1 (.node 0 4 1 2 (.node 2 4
  1 3 (.node 4 5 3 1 (.node 2 5 3 4 (.node 0 4 1 1 .leaf .leaf) (.node 2 4 1 1 (.node 0 2 1 1
  .leaf .leaf) (.node 1 4 1 1 .leaf .leaf))) (.node 1 4 1 4 (.node 0 4 1 9 (.node 4 5 2 1 (.node
  2 5 2 3 (.node 0 4 1 1 .leaf .leaf) .leaf) (.node 1 4 1 2 (.node 3 4 1 1 (.node 3 4 1 1 (.node
  3 4 1 1 (.node 3 4 1 1 (.node 2 4 1 1 (.node 2 4 1 1 (.node 1 2 1 1 (.node 0 4 1 1 (.node 0 4 1
  1 (.node 1 4 1 1 (.node 0 4 1 1 (.node 0 1 1 1 (.node 0 5 1 1 (.node 1 5 2 1 (.node 2 5 2 1
  .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)
  .leaf) .leaf) .leaf) .leaf)) (.node 2 5 2 3 (.node 0 1 1 1 .leaf .leaf) .leaf)) (.node 2 5 2 3
  (.node 0 5 1 1 .leaf .leaf) (.node 1 2 1 1 .leaf .leaf)))) (.node 2 5 2 1 (.node 4 5 1 1 .leaf
  .leaf) (.node 1 2 1 1 .leaf .leaf))) .leaf) .leaf)) (.node 4 5 1 1 (.node 2 4 1 1 (.node 0 5 1
  2 .leaf .leaf) (.node 2 5 1 1 .leaf .leaf)) (.node 2 4 1 3 (.node 0 1 1 1 (.node 0 4 1 2 (.node
  1 4 1 3 (.node 1 3 1 1 (.node 4 5 2 1 .leaf .leaf) (.node 4 5 2 1 (.node 2 5 1 2 (.node 0 4 1 3
  (.node 2 3 1 1 .leaf .leaf) .leaf) (.node 0 4 1 4 (.node 3 4 1 5 (.node 2 4 1 1 .leaf .leaf)
  .leaf) .leaf)) (.node 0 2 1 1 (.node 2 3 1 1 .leaf (.node 1 2 1 1 (.node 0 4 1 3 (.node 3 4 1
  10 (.node 0 4 1 8 (.node 1 4 1 3 (.node 3 4 1 4 (.node 0 4 1 2 (.node 1 4 1 1 (.node 0 4 1 2
  (.node 2 4 1 1 (.node 2 4 1 1 (.node 1 4 1 1 (.node 1 5 1 1 (.node 2 5 1 1 (.node 2 4 1 1
  (.node 1 4 1 1 (.node 1 4 1 1 (.node 1 4 1 1 (.node 1 4 1 1 (.node 3 4 1 1 (.node 3 5 1 1
  (.node 0 4 1 1 (.node 0 5 1 1 (.node 0 5 1 1 (.node 3 5 1 1 .leaf .leaf) .leaf) .leaf) .leaf)
  .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)
  .leaf) .leaf) .leaf) .leaf) (.node 0 5 1 4 .leaf .leaf)) (.node 3 5 1 6 (.node 0 5 1 3 .leaf
  .leaf) .leaf)) (.node 0 5 1 2 (.node 3 5 1 6 (.node 4 5 1 2 (.node 2 5 1 3 .leaf .leaf) .leaf)
  .leaf) .leaf)) .leaf)) .leaf))) (.node 2 5 1 1 (.node 2 5 1 1 (.node 1 2 1 1 (.node 0 3 1 1
  .leaf .leaf) .leaf) (.node 3 5 1 1 .leaf .leaf)) .leaf)) (.node 2 5 1 1 (.node 2 5 1 2 (.node 2
  5 1 3 .leaf (.node 3 4 1 1 .leaf .leaf)) (.node 1 2 1 1 (.node 3 5 1 1 .leaf .leaf) .leaf))
  .leaf)) (.node 4 5 2 1 (.node 4 5 1 1 .leaf .leaf) (.node 0 4 1 2 (.node 1 4 1 1 .leaf .leaf)
  .leaf))) (.node 0 1 1 1 (.node 2 5 1 1 (.node 4 5 1 2 (.node 0 5 1 3 (.node 1 4 1 1 .leaf
  .leaf) .leaf) (.node 4 5 1 1 (.node 1 4 1 1 (.node 0 2 1 1 .leaf .leaf) .leaf) (.node 1 2 1 1
  .leaf .leaf))) (.node 2 4 1 2 (.node 0 5 1 1 .leaf .leaf) .leaf)) .leaf)))) (.node 3 4 1 1
  (.node 0 1 1 1 (.node 4 5 1 1 .leaf (.node 2 4 1 1 (.node 0 4 1 3 (.node 1 4 1 3 (.node 2 4 1 3
  (.node 4 5 2 1 (.node 2 4 1 3 (.node 4 5 1 1 .leaf .leaf) .leaf) (.node 3 4 1 2 (.node 2 5 1 1
  (.node 0 3 1 1 .leaf .leaf) (.node 0 3 1 2 (.node 1 4 1 1 .leaf .leaf) .leaf)) (.node 2 3 1 1
  .leaf .leaf))) .leaf) .leaf) .leaf) .leaf)) (.node 0 4 1 1 .leaf .leaf)) .leaf)) (.node 0 2 1 1
  (.node 0 3 1 2 .leaf (.node 2 5 1 1 .leaf .leaf)) .leaf)) (.node 0 2 1 1 (.node 2 4 1 1 (.node
  1 5 1 1 .leaf .leaf) (.node 1 2 1 1 (.node 2 5 1 1 (.node 0 3 1 2 (.node 3 4 1 1 .leaf .leaf)
  .leaf) .leaf) .leaf)) (.node 0 3 1 1 .leaf .leaf))) (.node 1 4 1 1 (.node 0 4 1 1 (.node 3 4 1
  1 (.node 0 2 1 1 (.node 1 4 1 1 (.node 4 5 1 1 (.node 1 2 1 1 (.node 1 5 1 3 (.node 2 4 1 1
  (.node 0 5 1 1 .leaf .leaf) (.node 2 5 1 1 .leaf .leaf)) (.node 1 4 1 1 (.node 2 4 3 2 (.node 0
  4 1 2 .leaf .leaf) .leaf) (.node 1 5 2 1 .leaf (.node 3 4 1 1 .leaf .leaf)))) (.node 0 4 1 2
  (.node 2 4 1 1 .leaf .leaf) (.node 1 5 1 1 .leaf .leaf))) (.node 2 4 1 2 (.node 0 4 1 3 (.node
  3 4 1 4 (.node 1 2 1 1 (.node 1 5 1 1 (.node 4 5 2 1 (.node 2 5 2 3 (.node 0 4 2 3 (.node 4 5 1
  1 .leaf .leaf) (.node 1 5 1 1 .leaf .leaf)) (.node 2 4 1 1 (.node 0 4 1 1 .leaf .leaf) .leaf))
  (.node 2 3 1 1 .leaf (.node 2 5 1 1 (.node 0 5 1 1 (.node 3 5 1 1 (.node 1 4 1 4 (.node 0 4 1 5
  (.node 3 4 1 2 (.node 1 4 1 2 .leaf .leaf) .leaf) .leaf) .leaf) (.node 1 4 1 4 (.node 0 4 1 5
  (.node 3 4 1 3 (.node 4 5 2 1 .leaf (.node 1 5 1 1 (.node 3 4 1 1 .leaf .leaf) .leaf)) .leaf)
  .leaf) .leaf)) .leaf) .leaf))) (.node 1 3 1 1 (.node 2 3 1 1 .leaf .leaf) .leaf)) (.node 4 5 2
  1 (.node 1 4 1 1 (.node 2 4 1 1 .leaf .leaf) .leaf) (.node 1 4 1 3 (.node 0 4 1 5 (.node 2 4 1
  4 (.node 3 4 1 3 (.node 0 5 1 1 (.node 2 5 1 1 .leaf .leaf) .leaf) .leaf) (.node 2 5 1 1 .leaf
  .leaf)) (.node 0 5 1 3 (.node 2 5 1 1 .leaf .leaf) .leaf)) (.node 1 5 1 2 (.node 0 5 1 3 (.node
  2 5 1 1 .leaf .leaf) .leaf) .leaf)))) (.node 1 5 1 1 (.node 2 3 1 1 .leaf (.node 1 2 1 1 (.node
  2 5 1 3 .leaf .leaf) .leaf)) (.node 2 5 1 1 .leaf (.node 1 2 1 1 (.node 1 3 1 1 .leaf (.node 2
  4 1 1 .leaf .leaf)) .leaf)))) (.node 1 5 1 1 (.node 1 2 1 1 (.node 0 5 1 1 (.node 2 5 1 1
  (.node 4 5 1 1 .leaf .leaf) .leaf) .leaf) .leaf) (.node 2 3 1 1 .leaf (.node 0 2 1 1 .leaf
  .leaf)))) (.node 1 5 1 1 (.node 2 5 1 1 (.node 0 5 1 3 (.node 4 5 1 2 .leaf (.node 1 4 1 1
  (.node 3 4 1 1 .leaf .leaf) .leaf)) (.node 0 4 1 1 (.node 1 4 1 1 (.node 2 3 1 1 .leaf .leaf)
  .leaf) .leaf)) (.node 1 2 1 2 .leaf (.node 3 4 1 1 .leaf .leaf))) (.node 1 3 1 1 (.node 3 4 1 1
  (.node 2 4 1 1 .leaf .leaf) (.node 2 5 1 1 .leaf .leaf)) (.node 2 4 1 1 .leaf .leaf))))) (.node
  2 5 1 1 (.node 2 4 1 1 (.node 4 5 1 1 .leaf .leaf) (.node 1 2 1 1 .leaf .leaf)) (.node 3 4 1 1
  .leaf (.node 1 3 1 1 .leaf .leaf)))) (.node 1 4 1 1 (.node 4 5 1 1 (.node 1 5 1 1 .leaf (.node
  1 4 1 1 .leaf .leaf)) (.node 0 4 1 2 (.node 2 4 1 4 (.node 3 4 1 6 (.node 2 5 1 1 (.node 4 5 2
  1 (.node 4 5 1 1 .leaf .leaf) (.node 1 4 1 3 (.node 0 4 1 3 .leaf .leaf) .leaf)) (.node 1 3 1 1
  .leaf .leaf)) (.node 1 5 1 1 .leaf .leaf)) (.node 1 5 1 1 .leaf .leaf)) (.node 1 5 1 1 .leaf
  .leaf))) (.node 4 5 1 1 .leaf .leaf))) (.node 0 2 1 1 (.node 1 5 1 1 (.node 2 3 1 1 .leaf
  (.node 2 5 1 1 .leaf .leaf)) (.node 2 3 1 1 .leaf (.node 1 4 1 1 .leaf .leaf))) (.node 1 5 1 1
  .leaf .leaf))) (.node 0 2 1 1 (.node 2 4 1 1 (.node 1 5 1 1 .leaf .leaf) (.node 1 5 1 1 (.node
  2 3 1 1 .leaf (.node 2 5 2 3 .leaf (.node 2 5 1 1 .leaf .leaf))) (.node 2 3 1 1 .leaf .leaf)))
  (.node 0 1 1 1 (.node 1 5 1 1 .leaf .leaf) .leaf))) (.node 0 2 1 1 (.node 1 2 1 1 (.node 2 3 1
  1 (.node 4 5 1 1 .leaf .leaf) (.node 2 5 1 1 (.node 2 4 1 1 (.node 4 5 1 1 .leaf .leaf) (.node
  1 5 1 1 .leaf .leaf)) .leaf)) (.node 1 5 1 1 (.node 0 4 1 1 (.node 3 4 1 1 .leaf .leaf) .leaf)
  (.node 1 3 1 1 .leaf .leaf))) (.node 1 5 1 1 (.node 0 4 1 1 (.node 2 5 1 1 .leaf .leaf) (.node
  3 5 1 1 .leaf .leaf)) (.node 1 3 1 1 (.node 0 4 1 1 .leaf .leaf) .leaf))))) (.node 1 3 1 2
  (.node 2 5 1 1 (.node 0 4 1 1 (.node 0 3 1 2 .leaf (.node 4 5 1 1 .leaf .leaf)) (.node 0 2 1 1
  (.node 4 5 1 1 .leaf .leaf) (.node 1 5 1 1 .leaf .leaf))) (.node 0 3 1 2 (.node 0 4 1 1 (.node
  1 2 1 1 .leaf .leaf) .leaf) (.node 0 1 1 1 (.node 0 4 1 1 (.node 3 4 1 1 (.node 2 4 2 1 .leaf
  (.node 1 4 1 1 (.node 2 3 1 1 .leaf .leaf) .leaf)) (.node 2 3 1 1 .leaf .leaf)) (.node 0 2 1 3
  (.node 2 3 1 1 .leaf .leaf) .leaf)) (.node 0 4 1 1 (.node 1 4 1 2 (.node 2 3 1 1 .leaf .leaf)
  .leaf) .leaf)))) (.node 2 5 1 1 (.node 0 4 1 1 (.node 1 4 1 1 (.node 1 5 1 1 (.node 4 5 1 1
  .leaf .leaf) (.node 0 3 1 1 .leaf .leaf)) (.node 1 2 1 1 (.node 4 5 1 1 .leaf .leaf) (.node 1 5
  1 1 .leaf (.node 1 3 1 1 .leaf .leaf)))) (.node 1 2 1 1 (.node 0 2 1 1 .leaf .leaf) (.node 1 5
  1 1 .leaf (.node 1 3 1 1 .leaf .leaf)))) (.node 1 3 1 1 (.node 0 4 1 1 (.node 2 3 1 1 .leaf
  .leaf) (.node 2 3 1 1 .leaf (.node 0 2 1 1 .leaf .leaf))) (.node 0 4 1 1 (.node 1 4 1 1 .leaf
  (.node 1 2 1 1 .leaf .leaf)) (.node 0 2 1 1 (.node 1 2 1 1 .leaf .leaf) (.node 1 5 1 1 .leaf
  .leaf)))))))) (.node 2 5 1 1 (.node 0 2 1 1 (.node 3 5 1 2 (.node 0 4 1 1 (.node 1 4 1 1 (.node
  2 5 1 1 (.node 0 5 1 2 (.node 1 5 1 2 (.node 3 4 1 1 (.node 2 3 1 1 (.node 1 2 1 1 (.node 4 5 1
  1 (.node 0 4 1 1 (.node 2 4 1 1 (.node 1 4 1 1 .leaf .leaf) .leaf) .leaf) .leaf) (.node 0 4 1 1
  (.node 2 4 1 1 (.node 1 4 1 1 .leaf .leaf) .leaf) .leaf)) (.node 2 4 1 1 (.node 0 4 1 1 (.node
  3 4 1 1 (.node 1 4 1 1 (.node 3 5 1 1 (.node 0 5 1 1 (.node 0 5 1 1 (.node 3 5 1 1 .leaf .leaf)
  .leaf) .leaf) .leaf) (.node 1 2 1 1 (.node 2 4 1 1 .leaf (.node 3 4 1 1 (.node 0 2 1 3 (.node 2
  4 1 1 (.node 0 1 1 1 .leaf .leaf) (.node 2 3 2 1 .leaf .leaf)) (.node 0 4 1 1 (.node 1 4 1 1
  .leaf .leaf) (.node 0 1 1 1 .leaf .leaf))) .leaf)) .leaf)) (.node 1 2 1 1 .leaf .leaf)) .leaf)
  (.node 0 1 1 1 .leaf .leaf))) (.node 2 4 1 1 .leaf (.node 2 3 1 1 .leaf (.node 1 2 1 1 .leaf
  .leaf)))) (.node 3 4 1 1 (.node 2 3 1 1 (.node 1 2 1 1 (.node 2 5 1 1 .leaf .leaf) .leaf)
  (.node 2 4 1 1 (.node 1 4 1 1 (.node 4 5 1 1 .leaf (.node 0 4 1 1 (.node 3 4 1 2 (.node 1 2 1 1
  (.node 0 4 1 2 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) (.node 2 4 1 1 .leaf .leaf)))
  (.node 3 4 1 1 (.node 2 3 1 1 (.node 1 2 1 1 .leaf (.node 1 4 1 1 .leaf .leaf)) (.node 2 4 1 1
  (.node 0 4 1 1 (.node 4 5 1 1 .leaf (.node 3 4 1 2 (.node 1 4 1 3 (.node 0 4 1 5 (.node 2 4 1 3
  (.node 4 5 2 1 .leaf (.node 1 2 1 1 (.node 3 4 1 1 .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)
  .leaf)) .leaf) .leaf)) (.node 2 4 1 1 .leaf .leaf))) (.node 3 4 1 1 (.node 2 3 2 1 (.node 4 5 1
  1 (.node 1 5 1 1 .leaf .leaf) (.node 0 4 1 1 (.node 2 4 1 2 (.node 1 4 1 1 (.node 0 4 1 1
  (.node 3 4 1 2 (.node 4 5 1 1 .leaf (.node 2 4 1 3 (.node 0 4 1 4 (.node 1 4 1 3 (.node 1 3 1 1
  .leaf (.node 3 5 1 1 .leaf (.node 1 2 1 1 .leaf .leaf))) (.node 1 5 1 1 .leaf .leaf)) .leaf)
  .leaf)) .leaf) .leaf) (.node 4 5 1 1 .leaf .leaf)) .leaf) .leaf)) (.node 0 4 1 1 (.node 4 5 1 1
  .leaf (.node 2 4 1 1 (.node 3 4 1 2 (.node 1 4 1 3 (.node 4 5 3 1 .leaf (.node 0 4 1 5 (.node 1
  3 1 1 .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf)) (.node 1 3 1 1 .leaf (.node 2 4 2 1
  (.node 1 5 1 1 .leaf .leaf) (.node 1 5 1 1 .leaf .leaf))))) (.node 2 5 1 1 (.node 0 5 1 2
  (.node 1 5 1 1 (.node 4 5 1 1 (.node 2 3 1 1 (.node 2 4 1 1 .leaf (.node 1 2 1 1 .leaf .leaf))
  (.node 2 4 1 1 (.node 3 4 1 1 .leaf (.node 2 3 1 1 (.node 0 1 1 1 .leaf .leaf) (.node 0 1 1 1
  .leaf .leaf))) (.node 1 5 1 1 (.node 4 5 1 1 (.node 0 2 1 1 .leaf .leaf) .leaf) .leaf))) .leaf)
  (.node 1 2 1 1 .leaf .leaf)) (.node 1 2 1 1 .leaf .leaf)) (.node 2 3 2 1 (.node 1 5 1 1 .leaf
  (.node 2 3 1 1 .leaf .leaf)) .leaf))) (.node 2 5 1 1 (.node 1 5 1 1 (.node 0 5 1 1 (.node 4 5 1
  2 (.node 0 5 1 1 (.node 1 5 1 1 (.node 2 3 1 1 .leaf .leaf) .leaf) .leaf) .leaf) (.node 2 3 1 1
  .leaf .leaf)) (.node 2 3 1 1 .leaf .leaf)) (.node 2 3 1 1 (.node 1 5 1 1 .leaf .leaf) .leaf)))
  (.node 0 4 1 1 (.node 1 4 1 1 (.node 2 4 1 1 (.node 4 5 1 1 (.node 2 3 1 1 (.node 3 5 1 1 .leaf
  .leaf) (.node 2 5 1 1 (.node 2 3 1 1 .leaf .leaf) (.node 2 4 1 1 .leaf (.node 2 3 1 1 (.node 3
  4 1 1 .leaf .leaf) .leaf)))) (.node 3 4 1 1 (.node 0 4 1 1 (.node 2 3 1 1 (.node 1 2 1 1 (.node
  3 5 1 1 .leaf .leaf) (.node 2 5 2 1 .leaf .leaf)) (.node 2 5 1 1 (.node 2 3 1 1 (.node 3 5 2 1
  (.node 3 5 1 1 (.node 1 4 1 1 .leaf .leaf) .leaf) .leaf) .leaf) (.node 3 5 1 1 (.node 1 4 1 1
  (.node 2 5 1 1 (.node 1 2 1 1 .leaf .leaf) (.node 0 4 1 4 (.node 3 4 1 8 (.node 4 5 2 1 .leaf
  .leaf) .leaf) .leaf)) .leaf) (.node 1 4 1 1 (.node 2 3 1 1 (.node 1 2 1 1 .leaf .leaf) (.node 0
  4 1 1 (.node 4 5 8 1 .leaf (.node 3 4 1 1 .leaf .leaf)) .leaf)) .leaf)))) (.node 2 3 2 1 (.node
  2 5 1 1 .leaf .leaf) (.node 1 5 1 1 .leaf (.node 3 5 1 1 .leaf .leaf)))) (.node 2 3 1 1 .leaf
  (.node 2 5 1 1 .leaf (.node 2 4 1 1 .leaf (.node 2 5 1 1 (.node 1 2 1 1 .leaf .leaf)
  .leaf)))))) (.node 3 5 1 1 (.node 3 4 1 2 (.node 1 5 1 1 .leaf (.node 1 2 1 1 .leaf .leaf))
  (.node 2 3 2 1 .leaf (.node 2 5 1 1 .leaf .leaf))) (.node 1 3 1 1 (.node 2 5 2 1 .leaf .leaf)
  (.node 1 5 2 1 (.node 4 5 1 1 .leaf .leaf) (.node 4 5 2 1 (.node 2 5 2 1 .leaf .leaf) (.node 2
  3 1 1 .leaf .leaf)))))) (.node 2 3 2 1 (.node 2 5 1 1 .leaf (.node 3 4 1 1 .leaf .leaf)) (.node
  3 5 1 1 (.node 2 5 1 1 .leaf .leaf) .leaf))) (.node 2 3 2 1 (.node 2 5 1 1 .leaf .leaf) (.node
  3 5 1 1 (.node 2 5 1 1 .leaf .leaf) .leaf)))) (.node 0 5 1 1 (.node 3 5 1 2 (.node 0 4 1 1
  (.node 2 5 1 2 (.node 1 5 1 2 (.node 2 4 1 2 (.node 1 4 1 1 (.node 3 4 1 1 (.node 0 5 1 1
  (.node 1 4 1 1 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node 2 4 1 2 (.node 3 4 1 2 (.node 1
  4 1 1 (.node 4 5 1 1 .leaf .leaf) .leaf) .leaf) .leaf)) (.node 1 4 1 1 (.node 2 4 1 2 (.node 4
  5 2 1 .leaf (.node 3 4 1 1 .leaf .leaf)) .leaf) .leaf)) (.node 2 5 1 2 (.node 1 5 1 1 .leaf
  .leaf) .leaf)) (.node 0 4 1 1 (.node 2 4 1 2 (.node 1 4 1 1 (.node 3 4 1 2 (.node 4 5 1 1 .leaf
  .leaf) .leaf) .leaf) .leaf) .leaf)) (.node 0 4 1 1 (.node 4 5 1 1 .leaf (.node 2 4 1 2 (.node 1
  4 1 1 (.node 3 4 1 2 (.node 1 4 1 1 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf))) (.node 0 4 1 1
  (.node 2 4 1 1 (.node 1 4 1 1 (.node 3 4 1 1 (.node 0 5 1 1 (.node 3 5 1 2 (.node 4 5 1 1 .leaf
  (.node 2 4 1 1 (.node 1 4 1 1 (.node 0 4 1 2 (.node 3 4 1 4 (.node 2 4 1 2 .leaf .leaf) .leaf)
  (.node 0 2 1 1 .leaf .leaf)) (.node 1 2 1 2 (.node 0 2 1 1 .leaf .leaf) .leaf)) (.node 1 4 1 1
  .leaf .leaf))) (.node 0 4 2 1 (.node 4 5 2 1 .leaf (.node 0 4 1 1 (.node 1 4 1 1 (.node 3 4 1 2
  (.node 2 4 1 3 (.node 0 1 1 2 (.node 1 5 1 1 .leaf (.node 2 3 1 1 .leaf (.node 0 4 1 6 (.node 4
  5 5 1 .leaf (.node 1 4 1 1 .leaf .leaf)) .leaf))) .leaf) (.node 3 4 1 1 (.node 1 2 1 1 .leaf
  .leaf) (.node 2 3 1 1 .leaf .leaf))) (.node 1 2 1 2 (.node 3 4 1 1 .leaf .leaf) .leaf)) (.node
  2 3 1 1 .leaf .leaf)) .leaf)) .leaf)) (.node 0 2 1 1 (.node 4 5 1 1 (.node 1 2 1 1 .leaf .leaf)
  (.node 2 3 1 1 (.node 1 2 1 1 .leaf .leaf) (.node 1 4 1 1 (.node 2 4 1 1 (.node 4 5 4 1 .leaf
  (.node 3 4 1 3 (.node 0 4 1 2 (.node 2 4 1 2 (.node 1 2 1 1 .leaf .leaf) .leaf) .leaf) .leaf))
  .leaf) .leaf))) (.node 4 5 4 1 .leaf (.node 1 4 1 1 .leaf .leaf)))) (.node 0 5 1 1 (.node 1 3 1
  1 (.node 4 5 1 1 .leaf .leaf) (.node 4 5 1 2 (.node 3 5 1 1 .leaf .leaf) (.node 2 3 2 1 .leaf
  .leaf))) (.node 0 2 1 1 (.node 2 3 1 1 .leaf (.node 1 2 1 1 .leaf .leaf)) .leaf))) (.node 0 5 1
  1 (.node 3 5 1 2 (.node 1 2 1 1 .leaf .leaf) (.node 1 2 1 1 (.node 2 3 1 1 .leaf .leaf) (.node
  3 4 1 1 .leaf .leaf))) (.node 0 2 1 1 (.node 2 3 1 1 .leaf (.node 1 2 1 1 .leaf .leaf))
  .leaf))) (.node 0 2 1 1 (.node 0 5 1 1 (.node 3 5 1 2 (.node 1 2 1 1 .leaf .leaf) (.node 2 3 1
  1 (.node 1 4 1 1 .leaf .leaf) (.node 1 4 1 1 .leaf (.node 1 2 1 1 .leaf .leaf)))) (.node 2 3 1
  1 (.node 1 4 1 1 .leaf .leaf) (.node 1 2 1 1 .leaf .leaf))) (.node 0 5 1 1 (.node 2 5 1 1
  (.node 3 5 1 2 (.node 1 4 1 1 .leaf .leaf) (.node 1 4 1 1 (.node 3 5 1 1 .leaf .leaf) .leaf))
  (.node 1 4 1 1 (.node 0 3 1 1 .leaf .leaf) .leaf)) (.node 0 4 1 1 (.node 1 4 1 1 (.node 3 5 1 1
  .leaf .leaf) .leaf) .leaf)))) (.node 0 5 1 1 (.node 2 4 1 1 (.node 4 5 1 1 (.node 3 5 1 1
  (.node 2 5 1 1 .leaf .leaf) .leaf) .leaf) (.node 2 3 1 1 (.node 4 5 1 1 (.node 3 5 1 1 .leaf
  .leaf) .leaf) (.node 4 5 1 1 (.node 1 2 1 1 .leaf .leaf) .leaf))) (.node 0 2 1 1 (.node 2 4 1 1
  .leaf (.node 2 3 1 1 .leaf (.node 1 2 1 1 .leaf .leaf))) .leaf))))) (.node 0 3 1 1 (.node 1 4 1
  1 (.node 1 3 1 1 (.node 2 4 1 1 (.node 3 5 1 1 (.node 4 5 1 1 (.node 0 2 1 1 (.node 2 5 1 1
  .leaf .leaf) .leaf) (.node 0 4 1 2 (.node 3 4 1 1 (.node 0 2 1 1 (.node 4 5 1 1 .leaf (.node 1
  4 1 4 (.node 2 4 1 2 (.node 3 4 1 2 (.node 0 4 1 7 (.node 2 4 1 1 .leaf .leaf) .leaf) .leaf)
  .leaf) .leaf)) (.node 2 5 1 1 .leaf (.node 1 4 1 1 .leaf .leaf))) (.node 0 2 1 1 .leaf .leaf))
  (.node 0 2 1 1 (.node 2 4 1 1 .leaf (.node 2 5 1 1 .leaf .leaf)) .leaf))) (.node 0 4 1 1 (.node
  4 5 1 1 (.node 0 2 1 1 (.node 2 5 1 1 .leaf (.node 2 3 1 1 (.node 0 3 1 1 .leaf .leaf) .leaf))
  (.node 3 5 1 1 .leaf .leaf)) (.node 0 2 1 1 (.node 3 5 1 1 (.node 2 3 1 1 (.node 1 4 1 4 (.node
  0 4 1 6 .leaf .leaf) .leaf) (.node 1 4 1 4 (.node 2 4 1 2 (.node 0 4 1 6 (.node 2 5 1 1 .leaf
  (.node 3 4 1 1 .leaf .leaf)) .leaf) .leaf) .leaf)) (.node 0 3 1 2 (.node 1 4 1 2 (.node 2 4 1 2
  (.node 4 5 4 1 .leaf (.node 0 4 1 9 (.node 2 4 1 1 (.node 1 4 1 4 (.node 4 5 3 1 .leaf (.node 0
  4 1 2 .leaf .leaf)) .leaf) .leaf) .leaf)) .leaf) .leaf) (.node 1 4 1 2 (.node 2 4 1 1 (.node 0
  4 1 4 (.node 4 5 4 1 .leaf (.node 3 4 1 6 (.node 2 4 1 2 (.node 1 4 1 4 (.node 0 4 1 4 (.node 4
  5 2 1 .leaf (.node 3 4 1 5 (.node 0 4 1 2 (.node 4 5 1 1 .leaf .leaf) .leaf) .leaf)) .leaf)
  .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf))) (.node 3 5 1 1 (.node 1 4 1 4 (.node 0 4 1 4
  (.node 2 4 1 4 .leaf .leaf) .leaf) .leaf) (.node 0 4 1 2 (.node 1 4 1 2 (.node 2 4 1 5 (.node 4
  5 3 1 .leaf (.node 3 4 1 2 (.node 0 3 1 2 (.node 2 3 1 2 .leaf .leaf) .leaf) .leaf)) .leaf)
  .leaf) .leaf)))) (.node 3 5 1 1 (.node 0 2 1 1 (.node 2 3 1 1 .leaf .leaf) .leaf) (.node 0 2 1
  1 (.node 2 4 1 1 .leaf (.node 2 5 1 1 .leaf .leaf)) .leaf)))) (.node 3 5 1 1 (.node 1 5 1 1
  (.node 0 2 1 1 (.node 4 5 1 1 (.node 2 5 1 1 .leaf .leaf) (.node 2 3 1 1 .leaf .leaf)) (.node 4
  5 1 1 .leaf (.node 3 4 1 1 .leaf .leaf))) (.node 0 2 1 1 (.node 1 2 1 2 (.node 2 3 1 1 .leaf
  .leaf) .leaf) (.node 0 4 1 1 .leaf .leaf))) (.node 3 5 1 1 (.node 0 2 1 1 (.node 2 3 1 1 (.node
  0 3 1 1 .leaf .leaf) (.node 1 2 1 1 .leaf .leaf)) (.node 0 4 1 1 (.node 4 5 1 1 .leaf .leaf)
  .leaf)) (.node 0 3 1 2 (.node 0 2 1 1 (.node 0 4 1 1 (.node 4 5 1 1 .leaf .leaf) .leaf) .leaf)
  (.node 0 2 1 1 (.node 2 3 1 1 (.node 3 4 1 1 (.node 0 5 1 1 .leaf .leaf) .leaf) (.node 1 2 1 1
  (.node 0 4 1 1 (.node 3 4 1 1 (.node 2 5 1 1 .leaf .leaf) .leaf) (.node 0 1 1 1 .leaf .leaf))
  (.node 0 1 1 1 .leaf .leaf))) (.node 0 4 1 1 (.node 3 4 1 2 (.node 2 5 1 1 .leaf .leaf) .leaf)
  .leaf)))))) (.node 2 4 1 1 (.node 4 5 1 1 (.node 0 2 1 1 (.node 2 5 1 1 (.node 3 5 1 1 .leaf
  .leaf) (.node 2 4 1 1 .leaf .leaf)) (.node 2 5 1 1 (.node 0 4 1 1 .leaf .leaf) .leaf)) (.node 0
  4 1 1 (.node 0 2 1 1 (.node 0 1 1 2 (.node 2 5 1 1 .leaf (.node 2 4 1 1 (.node 3 4 1 3 (.node 1
  4 1 1 (.node 0 4 1 6 (.node 4 5 5 1 .leaf (.node 2 4 1 1 .leaf .leaf)) .leaf) .leaf) .leaf)
  .leaf)) (.node 4 5 1 1 .leaf (.node 3 4 1 2 (.node 2 4 1 1 (.node 1 4 1 5 (.node 0 4 1 4 (.node
  4 5 4 1 .leaf (.node 2 4 1 2 .leaf .leaf)) .leaf) .leaf) .leaf) .leaf))) (.node 1 2 1 1 (.node
  4 5 3 1 .leaf (.node 3 4 1 4 (.node 0 4 1 1 .leaf .leaf) .leaf)) (.node 0 4 1 5 (.node 4 5 4 1
  .leaf (.node 1 4 1 1 .leaf .leaf)) .leaf))) (.node 0 2 1 1 (.node 2 4 1 1 .leaf (.node 2 5 1 1
  .leaf .leaf)) (.node 0 5 1 1 .leaf .leaf)))) (.node 0 1 1 2 (.node 3 5 1 1 (.node 4 5 1 1
  (.node 2 5 1 1 .leaf .leaf) (.node 0 2 1 1 .leaf .leaf)) (.node 0 2 1 1 (.node 2 3 1 1 .leaf
  .leaf) .leaf)) (.node 3 5 1 1 (.node 4 5 1 1 (.node 2 5 1 1 .leaf (.node 0 2 1 2 (.node 0 1 1 1
  .leaf .leaf) .leaf)) (.node 0 4 1 1 (.node 1 2 1 1 .leaf .leaf) (.node 0 2 1 3 (.node 1 2 1 1
  .leaf .leaf) .leaf))) (.node 2 3 1 1 (.node 0 4 1 1 .leaf .leaf) (.node 0 4 1 1 (.node 1 2 1 1
  .leaf .leaf) (.node 0 2 1 3 (.node 2 5 1 1 .leaf .leaf) .leaf))))))) (.node 1 3 1 1 (.node 3 4
  1 1 (.node 0 2 1 1 (.node 2 3 1 1 (.node 0 4 1 2 .leaf .leaf) (.node 2 5 1 1 .leaf (.node 0 4 1
  2 .leaf .leaf))) (.node 3 5 1 1 .leaf .leaf)) (.node 3 5 1 1 (.node 0 2 1 1 (.node 2 4 1 1
  .leaf (.node 2 5 1 1 .leaf .leaf)) .leaf) (.node 0 2 1 1 (.node 3 5 1 1 (.node 2 3 3 1 .leaf
  (.node 2 5 1 1 .leaf .leaf)) (.node 0 3 1 2 (.node 2 4 1 1 .leaf .leaf) (.node 2 4 2 1 .leaf
  (.node 0 2 1 3 (.node 0 1 1 2 (.node 2 5 1 1 .leaf .leaf) .leaf) .leaf)))) (.node 3 5 1 1 .leaf
  (.node 0 4 1 1 .leaf .leaf))))) (.node 0 2 1 1 (.node 1 4 1 1 (.node 2 5 1 1 .leaf (.node 0 1 1
  1 .leaf (.node 2 4 1 1 .leaf .leaf))) (.node 0 1 1 2 .leaf (.node 0 4 1 1 (.node 2 5 1 1 .leaf
  .leaf) (.node 2 5 1 1 .leaf .leaf)))) (.node 1 2 1 1 (.node 1 4 1 1 .leaf .leaf) (.node 0 1 1 1
  .leaf .leaf))))) (.node 1 4 1 1 (.node 0 4 1 1 (.node 0 2 1 1 (.node 2 4 1 1 (.node 4 5 1 1
  (.node 2 3 1 1 (.node 1 2 1 1 .leaf .leaf) (.node 2 5 1 1 (.node 0 1 1 1 .leaf .leaf) (.node 0
  1 1 1 .leaf .leaf))) (.node 3 4 1 1 (.node 0 4 1 1 (.node 2 3 1 1 (.node 0 1 1 1 (.node 1 2 1 1
  (.node 2 5 1 1 .leaf .leaf) (.node 1 3 2 1 .leaf (.node 1 2 1 1 .leaf .leaf))) (.node 2 5 1 1
  .leaf .leaf)) (.node 0 1 1 1 (.node 1 3 2 1 (.node 4 5 1 1 .leaf (.node 2 4 1 1 (.node 3 4 1 3
  (.node 2 5 1 1 .leaf (.node 2 4 1 2 (.node 1 4 1 6 (.node 0 4 1 3 .leaf .leaf) .leaf) .leaf))
  .leaf) .leaf)) (.node 2 5 1 1 .leaf (.node 1 4 1 1 (.node 2 4 1 2 (.node 4 5 4 1 .leaf (.node 0
  2 1 1 (.node 2 3 2 1 .leaf (.node 0 4 1 2 .leaf .leaf)) .leaf)) .leaf) .leaf))) (.node 4 5 1 1
  .leaf (.node 2 4 1 1 (.node 1 4 1 5 (.node 3 4 1 3 (.node 0 4 1 2 (.node 2 4 1 2 (.node 2 5 1 1
  .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))) (.node 2 3 1 1 (.node 0 1 1 1 .leaf .leaf)
  (.node 2 5 1 1 .leaf (.node 1 2 1 1 (.node 0 1 1 1 .leaf .leaf) .leaf)))) (.node 2 3 1 1 (.node
  0 1 1 1 .leaf .leaf) (.node 2 4 1 1 .leaf (.node 0 1 1 1 (.node 2 5 1 1 .leaf .leaf) .leaf)))))
  (.node 0 1 1 1 (.node 1 3 2 1 (.node 4 5 1 1 (.node 2 5 1 1 .leaf (.node 2 3 3 1 .leaf (.node 1
  2 1 1 .leaf .leaf))) (.node 3 4 1 1 (.node 1 2 1 1 .leaf .leaf) (.node 2 3 4 1 .leaf (.node 2 5
  1 1 .leaf .leaf)))) (.node 2 3 1 1 (.node 4 5 1 1 .leaf .leaf) (.node 2 5 1 1 .leaf .leaf)))
  (.node 2 3 1 1 (.node 4 5 1 1 .leaf .leaf) (.node 2 5 1 1 .leaf .leaf)))) (.node 4 5 1 1 (.node
  0 1 1 1 .leaf .leaf) (.node 3 4 1 1 (.node 2 4 1 1 (.node 0 1 1 1 (.node 1 2 1 1 .leaf (.node 1
  3 2 1 .leaf .leaf)) (.node 0 2 1 1 .leaf .leaf)) (.node 0 1 1 1 .leaf .leaf)) (.node 0 1 1 1
  .leaf .leaf)))) (.node 0 2 1 1 (.node 2 4 1 1 (.node 0 1 1 1 (.node 1 4 1 1 .leaf (.node 1 2 1
  1 .leaf .leaf)) .leaf) (.node 2 3 1 1 (.node 0 1 1 1 (.node 1 4 1 1 .leaf .leaf) .leaf) (.node
  0 1 1 1 (.node 1 4 1 1 .leaf (.node 1 3 2 1 .leaf .leaf)) (.node 2 5 1 1 .leaf .leaf)))) (.node
  0 1 1 1 (.node 2 4 1 1 (.node 1 4 1 1 .leaf .leaf) .leaf) .leaf))) (.node 0 2 1 1 (.node 2 3 1
  1 (.node 1 2 1 1 (.node 0 4 1 1 (.node 1 4 1 1 .leaf .leaf) .leaf) (.node 1 3 1 1 .leaf (.node
  0 1 1 1 .leaf .leaf))) (.node 0 4 1 1 (.node 1 3 2 1 (.node 2 5 1 1 .leaf (.node 3 4 1 2 (.node
  1 3 1 1 .leaf .leaf) .leaf)) (.node 2 5 1 1 .leaf (.node 1 4 1 1 .leaf .leaf))) (.node 0 1 1 1
  (.node 1 3 2 1 .leaf (.node 2 5 1 1 .leaf .leaf)) .leaf))) (.node 0 4 1 1 (.node 1 3 1 1 .leaf
  (.node 1 2 1 1 .leaf .leaf)) (.node 1 3 2 1 .leaf (.node 0 1 1 1 .leaf .leaf))))))) (.node 0 4
  1 1 (.node 1 4 1 1 (.node 3 5 1 1 (.node 4 5 1 1 (.node 1 5 1 1 (.node 2 4 1 1 .leaf (.node 2 5
  1 1 .leaf (.node 2 3 1 1 .leaf .leaf))) (.node 2 4 1 1 (.node 1 4 1 1 .leaf .leaf) (.node 2 3 1
  1 (.node 1 4 1 1 .leaf .leaf) (.node 1 4 1 1 .leaf (.node 1 3 2 1 (.node 0 1 1 1 (.node 2 5 1 1
  .leaf .leaf) .leaf) (.node 0 2 1 3 (.node 1 2 1 1 .leaf .leaf) .leaf)))))) (.node 2 4 1 1
  (.node 3 4 1 1 (.node 1 5 1 1 (.node 2 5 1 1 .leaf (.node 0 2 1 1 (.node 1 2 1 1 (.node 2 3 1 1
  .leaf (.node 2 4 1 1 .leaf .leaf)) .leaf) .leaf)) (.node 0 2 1 1 (.node 2 5 1 1 (.node 1 3 2 1
  .leaf .leaf) (.node 2 3 1 1 (.node 1 2 1 1 .leaf (.node 3 4 1 5 (.node 1 4 1 1 .leaf .leaf)
  .leaf)) (.node 1 3 2 1 (.node 2 4 1 2 (.node 0 4 1 4 (.node 1 3 1 1 .leaf (.node 2 5 1 1 .leaf
  (.node 1 4 1 4 (.node 3 4 1 8 (.node 4 5 1 1 .leaf .leaf) .leaf) .leaf))) .leaf) .leaf) (.node
  1 4 1 1 (.node 2 4 1 2 (.node 0 4 1 4 (.node 2 5 1 1 .leaf (.node 2 3 2 1 .leaf (.node 4 5 2 1
  .leaf .leaf))) .leaf) .leaf) .leaf)))) (.node 1 3 2 1 (.node 3 4 1 1 .leaf .leaf) .leaf)))
  (.node 1 5 1 1 (.node 2 5 1 1 .leaf (.node 2 3 1 1 .leaf .leaf)) (.node 2 3 1 1 (.node 1 3 1 1
  .leaf .leaf) (.node 0 2 1 1 (.node 2 5 1 1 .leaf (.node 2 4 1 1 .leaf .leaf)) .leaf)))) (.node
  1 5 1 1 (.node 2 5 1 1 (.node 4 5 1 1 .leaf .leaf) (.node 1 2 1 1 (.node 0 2 1 1 .leaf .leaf)
  .leaf)) (.node 1 3 1 1 (.node 2 5 1 1 (.node 0 4 1 1 .leaf .leaf) (.node 0 2 1 1 .leaf .leaf))
  (.node 2 5 1 1 (.node 1 3 1 1 (.node 0 4 1 1 .leaf .leaf) (.node 0 4 1 2 (.node 2 4 1 1 .leaf
  .leaf) .leaf)) (.node 0 2 1 1 (.node 2 3 2 1 (.node 3 4 1 1 .leaf .leaf) .leaf) (.node 0 4 1 1
  (.node 1 3 1 1 .leaf .leaf) .leaf))))))) (.node 2 4 1 1 (.node 4 5 1 1 (.node 1 3 1 1 (.node 0
  3 1 1 (.node 2 5 1 1 (.node 0 3 1 1 .leaf .leaf) (.node 0 3 1 1 (.node 1 4 1 1 .leaf (.node 1 5
  1 1 .leaf (.node 2 3 2 1 .leaf (.node 3 4 1 1 .leaf .leaf)))) (.node 1 4 1 1 .leaf .leaf)))
  (.node 2 5 1 1 .leaf (.node 0 1 1 1 .leaf .leaf))) (.node 0 2 1 1 (.node 2 5 1 1 (.node 1 5 1 1
  .leaf .leaf) (.node 2 4 1 1 .leaf (.node 1 5 1 1 .leaf .leaf))) .leaf)) (.node 1 3 1 1 (.node 0
  3 1 1 (.node 0 3 1 1 (.node 3 5 2 1 (.node 4 5 1 1 (.node 1 4 1 1 .leaf .leaf) (.node 0 4 1 2
  (.node 1 4 1 1 (.node 3 4 1 2 (.node 2 4 1 2 (.node 2 5 1 1 (.node 4 5 1 1 .leaf .leaf) (.node
  1 4 1 3 (.node 0 2 1 1 (.node 2 3 1 1 .leaf (.node 4 5 5 1 .leaf (.node 2 4 1 1 (.node 0 4 1 4
  (.node 3 4 1 5 (.node 1 4 1 2 (.node 0 4 1 1 (.node 4 5 2 1 .leaf (.node 0 4 1 2 (.node 3 4 1 2
  .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf))) .leaf) (.node 1 2 1 1 (.node 2 4 1 1
  .leaf (.node 2 4 3 1 .leaf .leaf)) .leaf))) (.node 1 5 1 1 .leaf (.node 2 4 1 1 (.node 1 4 1 3
  (.node 0 2 1 1 .leaf .leaf) .leaf) (.node 1 4 1 1 (.node 0 2 1 1 .leaf .leaf) .leaf)))) .leaf)
  (.node 1 5 1 1 .leaf .leaf)) (.node 1 5 1 1 .leaf .leaf))) (.node 1 4 1 1 (.node 0 4 1 2 (.node
  4 5 3 1 .leaf (.node 2 4 1 3 (.node 1 4 1 5 (.node 0 1 1 1 (.node 1 5 1 1 .leaf (.node 0 4 1 4
  (.node 4 5 4 1 .leaf (.node 0 4 1 2 (.node 4 5 5 1 .leaf (.node 3 4 1 1 (.node 3 4 1 1 (.node 0
  2 1 1 (.node 2 5 1 1 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf)) .leaf)) .leaf) (.node 1 2 1 1
  (.node 2 4 2 3 .leaf (.node 2 5 1 1 .leaf (.node 0 2 1 1 .leaf .leaf))) .leaf)) (.node 2 4 2 1
  (.node 1 4 1 2 (.node 2 4 1 3 (.node 4 5 1 1 .leaf (.node 0 4 1 1 .leaf .leaf)) .leaf) .leaf)
  (.node 2 5 1 1 .leaf .leaf)))) .leaf) .leaf)) (.node 2 3 1 1 (.node 4 5 4 1 .leaf (.node 1 4 1
  4 (.node 0 4 1 1 (.node 1 3 1 1 .leaf (.node 1 2 1 1 .leaf .leaf)) .leaf) .leaf)) (.node 4 5 1
  1 .leaf (.node 1 4 1 1 (.node 0 4 1 1 (.node 3 4 1 3 (.node 2 4 1 1 (.node 2 5 1 1 .leaf (.node
  0 2 1 1 (.node 1 4 1 4 (.node 2 4 1 2 (.node 4 5 1 1 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf)
  .leaf) .leaf) .leaf)))) (.node 0 2 1 1 (.node 3 4 1 1 (.node 4 5 1 1 (.node 1 4 1 1 .leaf
  .leaf) (.node 0 1 1 1 (.node 1 4 1 1 (.node 0 4 1 4 (.node 2 4 1 1 (.node 2 5 1 1 .leaf (.node
  2 3 1 1 .leaf (.node 2 4 1 2 (.node 1 4 1 3 (.node 4 5 1 1 .leaf .leaf) .leaf) .leaf))) .leaf)
  .leaf) .leaf) (.node 2 4 1 3 (.node 0 4 1 4 (.node 1 2 1 1 .leaf .leaf) .leaf) .leaf))) .leaf)
  (.node 0 1 1 1 (.node 1 2 1 1 .leaf .leaf) .leaf))) (.node 0 2 1 1 (.node 2 5 1 1 (.node 1 2 1
  1 (.node 0 3 1 1 (.node 4 5 4 1 .leaf (.node 3 4 1 4 (.node 0 4 1 1 .leaf .leaf) .leaf)) .leaf)
  (.node 4 5 4 1 .leaf (.node 1 4 1 2 (.node 0 3 1 1 .leaf .leaf) .leaf))) (.node 1 5 2 1 (.node
  0 4 1 2 (.node 3 4 1 2 (.node 2 4 1 1 (.node 1 4 1 5 (.node 4 5 5 1 .leaf (.node 0 3 1 1 (.node
  2 4 1 2 .leaf .leaf) (.node 2 4 1 2 .leaf .leaf))) .leaf) .leaf) .leaf) .leaf) (.node 0 4 1 2
  (.node 1 4 1 1 (.node 3 4 1 2 (.node 4 5 8 1 .leaf (.node 2 4 1 3 (.node 0 3 1 1 .leaf .leaf)
  .leaf)) .leaf) .leaf) .leaf))) (.node 1 5 2 1 (.node 0 3 1 1 (.node 2 3 1 1 .leaf .leaf) (.node
  4 5 1 1 .leaf .leaf)) (.node 0 3 1 1 (.node 1 4 1 1 .leaf .leaf) .leaf))))) (.node 1 3 1 1
  (.node 0 3 1 1 (.node 0 3 1 1 (.node 3 5 2 1 (.node 1 5 1 1 (.node 4 5 1 1 .leaf (.node 3 4 1 2
  (.node 0 2 1 1 .leaf .leaf) .leaf)) (.node 1 3 1 1 (.node 3 4 1 2 .leaf .leaf) (.node 1 2 1 1
  (.node 2 5 2 1 .leaf (.node 0 2 1 2 (.node 2 3 2 1 .leaf .leaf) .leaf)) .leaf))) (.node 4 5 1 1
  (.node 1 5 1 1 .leaf (.node 1 2 1 4 (.node 0 2 1 1 .leaf .leaf) .leaf)) (.node 0 2 1 1 .leaf
  .leaf))) (.node 1 5 1 1 (.node 2 3 2 1 .leaf (.node 4 5 1 1 .leaf .leaf)) (.node 2 3 1 1 (.node
  0 4 1 1 .leaf .leaf) (.node 0 2 1 1 (.node 2 5 1 1 .leaf .leaf) .leaf)))) (.node 0 1 1 1 (.node
  1 5 1 1 (.node 4 5 1 1 .leaf .leaf) (.node 4 5 1 1 (.node 1 3 1 1 .leaf (.node 1 2 1 1 .leaf
  .leaf)) (.node 1 3 1 1 .leaf (.node 0 2 1 4 (.node 2 3 1 1 .leaf .leaf) .leaf)))) (.node 0 2 1
  1 (.node 4 5 1 1 .leaf .leaf) (.node 0 4 1 1 .leaf .leaf)))) (.node 1 5 2 1 (.node 0 2 1 1
  (.node 2 3 1 1 (.node 4 5 1 1 .leaf (.node 0 3 1 1 .leaf .leaf)) (.node 4 5 1 1 (.node 2 5 2 1
  .leaf (.node 0 3 1 1 .leaf .leaf)) (.node 1 2 1 1 .leaf .leaf))) (.node 0 4 1 1 (.node 4 5 1 1
  .leaf (.node 2 3 1 1 .leaf .leaf)) .leaf)) (.node 0 2 1 1 (.node 2 5 2 1 (.node 0 3 1 1 .leaf
  .leaf) (.node 2 3 1 1 .leaf .leaf)) (.node 0 4 1 1 (.node 2 3 1 1 .leaf .leaf) .leaf))))))
  (.node 3 5 1 1 (.node 2 5 1 1 (.node 4 5 1 1 (.node 1 3 2 1 .leaf .leaf) (.node 1 3 1 1 .leaf
  (.node 1 2 1 1 .leaf .leaf))) (.node 0 2 1 1 (.node 2 3 1 1 (.node 1 3 1 1 (.node 4 5 1 1 .leaf
  .leaf) (.node 1 2 1 1 (.node 4 5 1 1 .leaf .leaf) (.node 1 5 1 1 .leaf .leaf))) (.node 4 5 1 1
  (.node 1 5 1 1 .leaf (.node 1 3 2 1 .leaf .leaf)) (.node 1 3 2 1 (.node 3 4 1 2 (.node 1 3 1 1
  .leaf .leaf) .leaf) (.node 1 4 1 1 .leaf (.node 2 4 1 1 .leaf .leaf))))) (.node 1 3 1 1 (.node
  4 5 1 1 .leaf .leaf) (.node 4 5 1 1 .leaf .leaf)))) (.node 1 3 1 1 (.node 3 4 1 1 (.node 0 2 1
  1 (.node 2 5 1 1 (.node 0 3 1 1 .leaf .leaf) (.node 2 3 1 1 .leaf (.node 4 5 2 1 .leaf .leaf)))
  (.node 0 1 1 1 .leaf .leaf)) (.node 0 3 1 1 (.node 0 3 1 1 (.node 3 5 2 1 (.node 2 5 1 1 .leaf
  (.node 2 4 1 1 .leaf (.node 0 2 1 1 (.node 2 3 2 1 .leaf .leaf) .leaf))) (.node 2 4 1 1 .leaf
  (.node 0 2 1 2 (.node 2 5 1 1 .leaf .leaf) .leaf))) (.node 2 3 1 1 .leaf (.node 2 5 1 1 .leaf
  (.node 0 2 1 2 (.node 2 4 1 1 .leaf .leaf) .leaf)))) (.node 0 2 1 1 (.node 2 5 1 1 .leaf (.node
  2 3 1 1 .leaf (.node 2 4 1 1 .leaf .leaf))) .leaf))) (.node 1 5 2 1 (.node 0 2 1 1 (.node 2 5 1
  1 (.node 2 4 1 1 (.node 4 5 1 1 .leaf .leaf) .leaf) (.node 1 2 1 1 (.node 4 5 2 1 (.node 1 4 1
  1 .leaf .leaf) (.node 1 4 1 2 .leaf (.node 1 5 1 1 .leaf .leaf))) (.node 1 4 1 1 .leaf .leaf)))
  (.node 4 5 2 1 .leaf .leaf)) (.node 0 2 1 1 (.node 2 5 2 1 .leaf (.node 1 4 1 1 (.node 0 3 1 1
  .leaf .leaf) (.node 0 3 1 1 .leaf .leaf))) .leaf))))) (.node 0 3 1 1 (.node 3 5 1 1 (.node 2 5
  1 1 (.node 1 3 2 1 .leaf (.node 1 5 1 1 .leaf .leaf)) (.node 1 3 1 1 (.node 2 4 1 1 .leaf
  (.node 0 5 1 1 .leaf .leaf)) (.node 0 1 1 1 (.node 2 4 1 1 .leaf (.node 1 5 1 1 .leaf (.node 1
  3 1 1 .leaf (.node 1 4 1 1 .leaf .leaf)))) (.node 2 4 2 1 .leaf (.node 0 5 1 1 .leaf .leaf)))))
  (.node 1 3 1 1 (.node 3 4 1 1 (.node 2 4 1 1 .leaf (.node 2 3 1 1 .leaf (.node 2 5 1 1 .leaf
  (.node 0 2 1 1 .leaf .leaf)))) (.node 0 3 1 1 (.node 3 4 1 1 (.node 2 5 1 1 .leaf (.node 0 2 1
  1 (.node 2 3 2 1 .leaf (.node 2 4 1 1 .leaf .leaf)) .leaf)) (.node 3 5 2 1 (.node 2 5 1 1 .leaf
  (.node 0 2 1 1 (.node 2 4 3 1 .leaf (.node 2 3 2 1 .leaf .leaf)) .leaf)) (.node 0 2 1 1 (.node
  2 4 4 1 .leaf (.node 2 5 1 1 .leaf .leaf)) .leaf))) (.node 2 3 1 1 .leaf (.node 2 4 1 1 .leaf
  (.node 2 5 4 3 .leaf (.node 0 2 1 1 .leaf .leaf)))))) (.node 1 5 1 1 (.node 2 4 1 1 .leaf
  (.node 2 5 1 1 .leaf (.node 3 4 1 1 .leaf (.node 0 1 1 1 .leaf .leaf)))) (.node 2 4 1 1 (.node
  0 1 1 1 .leaf .leaf) (.node 0 1 1 1 (.node 1 5 1 1 (.node 0 2 1 1 .leaf .leaf) (.node 1 4 2 1
  .leaf .leaf)) (.node 3 4 1 1 .leaf (.node 0 5 1 1 .leaf .leaf))))))) (.node 0 2 1 1 (.node 2 5
  1 1 (.node 1 5 1 1 .leaf .leaf) (.node 2 4 1 1 (.node 1 5 1 1 .leaf .leaf) (.node 1 3 1 1
  (.node 3 5 1 1 .leaf .leaf) (.node 1 5 1 1 .leaf (.node 2 3 1 1 .leaf .leaf))))) (.node 1 5 1 1
  .leaf .leaf))))

theorem corners_six : tree6.cornersLt 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_six : go 15 11760 (2 * ones 16 11520 + 2 ^ (16 * 11520) * (96 * ones 16 240)) 5760 tree6
    ((List.range 6).map fun c => (col (oneP 16 half5) (ranksP 16 5 half5) c, 36)) = true := by
  decide +kernel

/-- The inequality for six magnitudes, in terms of weights. -/
theorem weight_six_le {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) : weight x (big ++ small) ≤ 5760 := by
  have h := weight_le_of_go (v := 15) (w := 16) (bound := 5760) rfl shape_all
    (by norm_num) (fun it hit => ?_) ?_ tree6 corners_six ?_ hx
  · exact_mod_cast h
  · have : it.1 ∈ (big ++ small).map Prod.fst := List.mem_map_of_mem hit
    rw [weights_all, List.mem_append, List.mem_replicate, List.mem_replicate] at this
    omega
  · rw [weights_all, List.sum_append, List.sum_replicate, List.sum_replicate]; norm_num
  · rw [weights_all, pkL_append, pkL_replicate (by norm_num), pkL_replicate (by norm_num),
      List.length_replicate, List.length_append, length_big, length_small]
    simp only [pkL_digs]
    exact go_six

end Shepp.Small.Fast
