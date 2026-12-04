(** Inclusive table top and seven table parameters. Source-object variable i
    is register 20+i. Register 10 is local to the divisibility lookup. *)
From Stdlib Require Import Lists.List.
From Uniform Require Import Language Certificates.
Import ListNotations.
Inductive cell := member | image | included | winner | counter.
Inductive query :=
| bit (c:cell) (i j k:nat) | same (i j:nat) | bottom
| both (p q:query) | arr (p q:query) | every (i:nat) (p:query) | some_ (i:nat) (p:query).
Definition mem x y := bit member x y 0.
Definition vh x y := bit image x y 0.
Definition sub x y := bit included x y 0.
Definition win a b z := bit winner a b z.
Definition bad b h u := bit counter b h u.
Definition no p := arr p bottom.
Definition each xs p := fold_right every p xs.
Definition given xs p := fold_right arr p xs.
Definition top := V 0.
Definition field c i j k := match c with
 | member => row (V 1)(V 2) i j | image => row (V 1)(V 3) i j
 | included => row (V 1)(V 4) i j
 | winner => row (V 5)(V 6) (index i j) k
 | counter => row (V 5)(V 7) (index i j) k end.
Definition obj i := V (20+i).
Fixpoint expand p := match p with
 | bit c i j k => field c (obj i)(obj j)(obj k) | same i j => Eq (obj i)(obj j)
 | bottom => Bot | both p q => Both (expand p)(expand q) | arr p q => Arr (expand p)(expand q)
 | every i p => within (20+i) top (expand p) | some_ i p => witness (20+i) top (expand p) end.

Definition v_total := every 0 (some_ 1 (vh 0 1)).
Definition v_function := each [0;1;2] (given [vh 0 1;vh 0 2] (same 1 2)).
Definition win_total := each [0;1] (some_ 2 (win 0 1 2)).
Definition bad_total := each [0;1] (some_ 2 (bad 0 1 2)).
Definition sub_yes := each [0;1;2] (given [sub 0 1;mem 2 0] (mem 2 1)).
Definition sub_no := each [0;1;2] (given [no (sub 0 1);bad 0 1 2] (both (mem 2 0) (no (mem 2 1)))).
(** Registers 0=a, 1=b, 2=V(a), 3=z, 4=V(z). *)
Definition high_yes := each [0;1;2;3;4] (given [vh 0 2;mem 1 2;win 0 1 3;vh 3 4]
  (both (mem 3 0) (sub 1 4))).
Definition high_back := each [0;1;2;3;4] (given [vh 0 2;mem 3 0;vh 3 4;sub 1 4] (mem 1 2)).
Definition clauses := [v_total;v_function;win_total;bad_total;sub_yes;sub_no;high_yes;high_back].
Definition packet := fold_right both (same 0 0) clauses.
(** The final neutral conjunct is closed in the object variables. *)
Definition validator := fold_right Both (Eq (N 0)(N 0)) (map expand clauses).
