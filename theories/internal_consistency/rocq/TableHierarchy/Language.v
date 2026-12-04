(** The literal Hw syntax is compiled uniformly on its H signature. Variables
    denote bounded scalar names. A function occurrence opens its graph row. *)
From Hw Require Syntax Theories.
From TableHierarchy Require Import Check.
Module H := Hw.Syntax.
Definition push x (v:nat->nat) i := match i with O=>x | S j=>v j end.
Fixpoint read_term (t:H.term) (fresh:nat) (v:nat->nat) (k:nat->nat->query) : query :=
 match t with H.Var i=>k fresh (v i)
 | H.Fn1 0 u=>read_term u fresh v (fun j x=>some_ j (both (vh x j) (k (S j) j)))
 | _=>bottom end.
Fixpoint interpret (p:H.formula) (fresh:nat) (v:nat->nat) : query :=
 match p with
 | H.Eq u w=>read_term u fresh v(fun j x=>read_term w j v(fun _ y=>same x y))
 | H.Rel2 0 u w=>read_term u fresh v(fun j x=>read_term w j v(fun _ y=>mem x y))
 | H.Imp a b=>arr(interpret a fresh v)(interpret b fresh v)
 | H.Not a=>no(interpret a fresh v)
 | H.All a=>every fresh (interpret a (S fresh)(push fresh v))
 | _=>bottom end.
Definition sentence p := expand (interpret p 80 (fun _=>0)).
Definition law := Theories.hierarchy_formula (H.Var 0) (H.Var 1).
Definition claim := H.All (H.All law).
Definition conjH a b := no(arr a(no b)).
Definition lhs := some_ 82 (both (vh 81 82)(mem 80 82)).
Definition subset_body := some_ 84 (both (vh 82 84)(mem 83 84)).
Definition subset := every 83 (arr(mem 83 80)subset_body).
Definition member_body := conjH (mem 82 81) subset.
Definition rhs := no(every 82 (no member_body)).
Definition open_law := conjH (arr lhs rhs)(arr rhs lhs).
Lemma literal : sentence claim = expand (every 80 (every 81 open_law)).
Proof. reflexivity. Qed.
Print Assumptions literal.
