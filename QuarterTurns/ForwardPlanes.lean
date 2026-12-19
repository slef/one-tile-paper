import QuarterTurns.ForwardBody

/-! A common refinement of the vertex records and all background
outputs. Inside selected triples one keeps the perpendicular position
index. Outside, the plain recipe hides this index completely. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Read Address.Network Grid
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape)

def visibleSame (v : Book.Vertex N l) (z t : XY N) :=
  ∀ j, (net N l).incident v j → (signal N l z j ↔ signal N l t j)

def modeSame (v : Book.Vertex N l) (z t : XY N) (s : Bool) :=
  chooseMode N l s v z = chooseMode N l s v t ∧
  (chooseMode N l s v z ≠ .plain → side N s z = side N s t)

structure SameAt (v : Book.Vertex N l) (z t : XY N) : Prop where
  wires : visibleSame N l v z t
  coords : coordinates N l v z = coordinates N l v t
  first : modeSame N l v z t false
  second : modeSame N l v z t true

def Tiled (v : Book.Vertex N l) :=
  ∃ U, Bijective (Lift.points 1 U) ∧ ∀ u ∈ U, ∀ j,
    SameAt N l v (cell N (Lift.barPoint 1 u j)) (cell N u.2)

theorem refine_plane {Y : Type} (v : Book.Vertex N l) (f : Cell → Y)
    (plane : ∃ U, Respects f U)
    (h : ∀ z t, f z = f t → SameAt N l v (cell N z) (cell N t)) :
    Tiled N l v := by
  obtain ⟨U,bij,e⟩ := plane
  exact ⟨U,bij,fun u hu j => h _ _ (e u hu j)⟩

theorem plain_coords {v : Book.Vertex N l} {z t : XY N}
    (hx : v ≠ .x) (hy : v ≠ .y) : coordinates N l v z = coordinates N l v t := by
  funext j
  rcases j with ⟨_|_,_|_⟩ <;> simp [coordinates,hx,hy]

theorem x_plane : Tiled N l .x := by
  apply refine_plane N l _ (fun z => z.1) (Coordinates.along id)
  rintro ⟨x,y⟩ ⟨_,t⟩ (rfl : x = _)
  refine ⟨?_,?_,by simp [modeSame,chooseMode],by simp [modeSame,chooseMode]⟩
  · intro j h
    cases j <;> first | exact Iff.rfl | simp [net,incident,network] at h
  · funext j
    rcases j with ⟨_|_,_|_⟩ <;> simp [coordinates,cell,reduce] <;> rfl

theorem y_plane : Tiled N l .y := by
  apply refine_plane N l _ (fun z => z.2) (Coordinates.across id)
  rintro ⟨x,y⟩ ⟨t,_⟩ (rfl : y = _)
  refine ⟨?_,?_,by simp [modeSame,chooseMode],by simp [modeSame,chooseMode]⟩
  · intro j h
    cases j <;> first | exact Iff.rfl | simp [net,incident,network] at h
  · funext j
    rcases j with ⟨_|_,_|_⟩ <;> simp [coordinates,cell,reduce] <;> rfl

theorem h_wires (t : Ask N (P N)) (z w : XY N)
    (h : signal N l z (.horizontal t) ↔ signal N l w (.horizontal t)) :
    visibleSame N l (.horizontal t) z w := by
  intro j hj
  cases j <;> simp [net,incident,network] at hj
  subst_vars
  exact h

theorem v_wires (t : Ask N (Q N)) (z w : XY N)
    (h : signal N l z (.vertical t) ↔ signal N l w (.vertical t)) :
    visibleSame N l (.vertical t) z w := by
  intro j hj
  cases j <;> simp [net,incident,network] at hj
  subst_vars
  exact h

theorem h_select (h : ZMod (P N)) : Tiled N l (.horizontal (.inl h)) := by
  apply refine_plane N l _ (fun z => z.1) (Coordinates.along id)
  rintro ⟨x,y⟩ ⟨_,t⟩ (rfl : x = _)
  exact ⟨h_wires N l _ _ _ Iff.rfl,plain_coords N l (by simp) (by simp),
    ⟨rfl,fun _ => rfl⟩,by simp [modeSame,chooseMode]⟩

theorem v_select (h : ZMod (Q N)) : Tiled N l (.vertical (.inl h)) := by
  apply refine_plane N l _ (fun z => z.2) (Coordinates.across id)
  rintro ⟨x,y⟩ ⟨t,_⟩ (rfl : y = _)
  exact ⟨v_wires N l _ _ _ Iff.rfl,plain_coords N l (by simp) (by simp),
    by simp [modeSame,chooseMode],⟨rfl,fun _ => rfl⟩⟩

def mark (S : ℤ → Prop) (z : Cell) := (S z.1,if S z.1 then z.2 else 0)

theorem marked_plane {S T : ℤ → Prop} (d : Triples.Layout S T) :
    ∃ U, Respects (mark S) U := by
  refine ⟨_,d.respects _ ?_ ?_⟩
  · intro x u y hx hu
    simp [mark,hx,hu]
  · intro x y w hx
    simp [mark,hx]

variable [NeZero N]
theorem h_run (t : ZMod (P N) ⊕ ZMod N) : Tiled N l (.horizontal (.inr t)) := by
  let S := fun x => signal N l (cell N (x,0)) (.horizontal (.inr t))
  have layout : ∃ T, Triples.Layout S T := by
    have big := (Grid.sizes N 0 7 (NeZero.pos _)).hp.le
    cases t with
    | inl h => exact ⟨_,Triples.interval big h⟩
    | inr h => exact ⟨_,Triples.marked_interval big h⟩
  obtain ⟨T,ht⟩ := layout
  apply refine_plane N l _ (mark S) (marked_plane ht)
  rintro ⟨x,y⟩ ⟨u,v⟩ eq
  have e : S x = S u := (Prod.mk.inj eq).1
  refine ⟨h_wires N l _ _ _ (Iff.of_eq e),plain_coords N l (by simp) (by simp),
    by simp [modeSame,chooseMode],?_⟩
  unfold modeSame
  rw [chooseMode, chooseMode]
  rw [show signal N l (cell N (x,y)) (.horizontal (.inr t)) = S x from rfl,
    show signal N l (cell N (u,v)) (.horizontal (.inr t)) = S u from rfl]
  by_cases hx : S x
  · have hu := e ▸ hx
    have same : y = v := by simpa [mark,hx,hu] using (Prod.mk.inj eq).2
    rw [ite_eq_left hx,ite_eq_left hu,same]
    exact ⟨rfl,fun _ => rfl⟩
  · have hu := mt e.mpr hx
    rw [ite_eq_right hx,ite_eq_right hu]
    simp

theorem v_run (t : ZMod (Q N) ⊕ ZMod N) : Tiled N l (.vertical (.inr t)) := by
  let S := fun y => signal N l (cell N (0,y)) (.vertical (.inr t))
  have layout : ∃ T, Triples.Layout S T := by
    have big := (Grid.sizes N 0 7 (NeZero.pos _)).hq.le
    cases t with
    | inl h => exact ⟨_,Triples.interval big h⟩
    | inr h => exact ⟨_,Triples.marked_interval big h⟩
  obtain ⟨T,ht⟩ := layout
  obtain ⟨U,hu⟩ := marked_plane ht
  apply refine_plane N l _ (fun z => mark S z.swap) ⟨_,Move.swap.respects hu (fun _ _ h => h)⟩
  rintro ⟨y,x⟩ ⟨v,u⟩ eq
  have e : S x = S u := (Prod.mk.inj eq).1
  refine ⟨v_wires N l _ _ _ (Iff.of_eq e),plain_coords N l (by simp) (by simp),
    ?_,by simp [modeSame,chooseMode]⟩
  unfold modeSame
  rw [chooseMode,chooseMode]
  rw [show signal N l (cell N (y,x)) (.vertical (.inr t)) = S x from rfl,
    show signal N l (cell N (v,u)) (.vertical (.inr t)) = S u from rfl]
  by_cases hx : S x
  · have he := e ▸ hx
    have same : y = v := by simpa [mark,hx,he] using (Prod.mk.inj eq).2
    rw [ite_eq_left hx,ite_eq_left he,same]
    exact ⟨rfl,fun _ => rfl⟩
  · have he := mt e.mpr hx
    rw [ite_eq_right hx,ite_eq_right he]
    simp

theorem tiled (h : Problem (N,l)) (v : Book.Vertex N l) : Tiled N l v := by
  obtain ⟨hb,hc⟩ := (Circuit.characterize (Grid.sizes N 0 7 (NeZero.pos _))).mp h.2.2
  rw [← Grid.identity_label] at hc
  have every := Circuit.planes (P N) (Q N) hb hc
  have ordinary (j : Book.Vertex N l) (hx : j ≠ .x) (hy : j ≠ .y)
      (no : ∀ s z, chooseMode N l s j z = .plain) : Tiled N l j := by
    refine refine_plane N l j _ (every j) ?_
    intro z t e
    refine ⟨?_,plain_coords N l hx hy,by simp [modeSame,no],by simp [modeSame,no]⟩
    intro w inc
    rw [signal_cell,signal_cell]
    change network.incident j w at inc
    simpa only [visible,inc,true_and] using Iff.of_eq (congrFun e w)
  cases v with
  | x => exact x_plane N l
  | y => exact y_plane N l
  | bar t => exact ordinary _ (by simp) (by simp) (by rintro (_|_) _ <;> rfl)
  | common => exact ordinary _ (by simp) (by simp) (by rintro (_|_) _ <;> rfl)
  | horizontal t =>
    cases t with
    | inl h => exact h_select N l h
    | inr t => exact h_run N l t
  | vertical t =>
    cases t with
    | inl h => exact v_select N l h
    | inr t => exact v_run N l t

end
end QuarterTurns.Circuit.Layout.Forward
