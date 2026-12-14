From Stdlib Require Import Lists.List Vectors.Fin.
Import ListNotations.
Set Implicit Arguments.
(** A computational enumeration, its coverage certificate and a decision
    procedure for equality, all independent of a particular graph. *)
Class alphabet (A:Set):=catalog {
 labels:list A;
 listed:forall x,In x labels;
 compare:forall x y:A,{x=y}+{x<>y}
}.
#[global] Hint Mode alphabet + : typeclass_instances.
Definition apply_rows {A B:Set}(fs:list(A->B))(xs:list A):=flat_map(fun f=>map f xs)fs.
Lemma apply_in {A B:Set}(fs:list(A->B))(xs:list A)f a:In f fs->In a xs->In(f a)(apply_rows fs xs).
Proof. intros F A0;apply in_flat_map;exists f;split;[exact F|now apply in_map]. Qed.
Fixpoint positions n:list(Fin.t n):=match n with 0=>[]|S k=>Fin.F1::map (@Fin.FS k)(positions k)end.
#[export] Instance fin_alpha n:alphabet(Fin.t n).
Proof. refine(@catalog _ (positions n)_ (@Fin.eq_dec n));intros x;induction x as[k|k x IH];[now left|right;now apply in_map]. Defined.
Ltac one_position :=
 lazymatch goal with
 | |- In _ (@cons _ _ nil) => left;reflexivity
 | |- In _ (apply_rows _ _) => apply apply_in;[one_position|apply listed]
 end.
(** A branch of [destruct] displays a fully applied constructor. Reading
    its fields from the right constructs its Cartesian product of rows.
    Fixed inductive parameters stay in the constructor head. *)
Ltac constructor_rows value :=
 let ty:=type of value in
 constr:((ltac:(
  first[lazymatch value with ?f ?arg =>
    let ta:=type of arg in
    let es:=constr:(@labels ta ltac:(typeclasses eauto)) in
    let fs:=constructor_rows f in
    exact (@apply_rows _ _ fs es)
  end|exact [value]])) : list ty).
Ltac enter_rows :=
 lazymatch goal with |- In ?v ?xs =>
 tryif is_evar xs then
   let row:=constructor_rows v in let t:=type of v in
   let rest:=open_constr:(_ : list t) in
   unify xs (row++rest);apply in_or_app;left;one_position
 else (apply in_or_app;right;enter_rows)
 end.
Ltac end_rows xs :=
 tryif is_evar xs then let ty:=type of xs in let empty:=constr:(nil : ty) in unify xs empty
 else lazymatch xs with _ ++ ?tail => end_rows tail end.
Ltac finite_catalog :=
 lazymatch goal with |-alphabet ?t =>
 let xs:=open_constr:(_ : list t) in
 refine (@catalog t xs _ _);
 [let x:=fresh "symbol" in intro x;destruct x;enter_rows
 |end_rows xs;decide equality;apply compare]
 end.
#[export] Instance bool_alpha:alphabet bool. Proof. finite_catalog. Defined.
#[export] Instance order_alpha:alphabet comparison. Proof. finite_catalog. Defined.
#[export] Instance optional_alpha {A:Set} `{alphabet A}:alphabet(option A). Proof. finite_catalog. Defined.
#[export] Instance product_alpha {A B:Set} `{alphabet A} `{alphabet B}:alphabet(A*B). Proof. finite_catalog. Defined.
